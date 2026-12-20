# lamb-daemon

A local, untrusted Lean frontend for editing trusted projects. Lean elaboration
can run arbitrary project code and initializers with the server user's rights.
Keep the Unix socket in a private directory. The daemon and its cache are
outside the verified kernel's trusted computing base.

The Rust binary embeds its Lean worker. The separate Cargo workspace has only
local path dependencies. Use an installed elan toolchain for Lean 4.32.2,
4.34.0 or 4.35.0. Build from the repository root with

```sh
CARGO_TARGET_DIR=/dev/shm/lamb-kernel-target CARGO_BUILD_JOBS=2 OMP_NUM_THREADS=1 \
  ionice -c 3 nice -n 15 timeout 600 cargo build --release --offline --locked \
  --manifest-path crates/lamb-daemon/Cargo.toml
```

## Use

In a shell inside a trusted project, choose a socket and start the foreground
server. The first JSONL stdout line is the ready response. It is emitted once a
Lean worker has loaded and verified the requested version. The first `warm`
or `check-edit` then loads the file's imports and elaborates its commands.

```sh
export LAMB_DAEMON_SOCKET="$PWD/.lamb-daemon.sock"
lamb-daemon serve --root "$PWD" --lake
```

Use the same socket in another shell. Either export the variable again or
supply `--socket PATH` on every command.

```sh
export LAMB_DAEMON_SOCKET="$PWD/.lamb-daemon.sock"
lamb-daemon status
lamb-daemon warm MyProject/Example.lean
lamb-daemon check-edit MyProject/Example.lean
printf 'theorem example_ok : True := by trivial\n' | \
  lamb-daemon check-edit MyProject/Example.lean --stdin --kernel
lamb-daemon stop
```

- `serve` resolves the version from `--lean-version`, the root's `lean-toolchain`,
  or 4.34.0, in that order. A leading `v` is accepted. Select one root, search
  path and toolchain per server. `--lake` starts workers via `lake env lean`
  and can cause Lake's normal project setup writes. Use a project copy for
  read-only benchmarking. Without it, workers use `lean` and inherit
  `LEAN_PATH`. `--lean-path PATHS` sets the colon-separated path for workers.
- `warm` and `check-edit` both elaborate the complete current file, seeding or
  updating the same cache. CLI paths are relative to the client's directory.
  `--stdin` supplies the full replacement source for an existing or virtual
  file without saving it. A later call without `--stdin` reads the file from
  disk again. The worker starts in the canonical project root. Existing files
  and the longest existing parent of virtual files are resolved before
  deriving the module name from the root-relative path. Absolute paths are
  allowed. For external files the default is the file stem. `--module Pkg.Name`
  overrides it. Use normal Lean file names with a `.lean` extension.
- `--kernel` on an edit serializes that accepted environment as a fresh private
  temporary `.olean` and runs `lamb-kernel olean --mode slice --check` using
  the worker's search path. Set `serve --kernel-bin PATH` to choose another
  binary. The nested `kernel` object contains the full adapter report, including
  `check.accepted`, `check.has_sorry_ax` and `ir_sha256`. It is null for
  omitted checks and Lean rejections. A kernel rejection changes `accepted` to
  false. Adapter failures, malformed responses and resource errors are service
  errors. A reply must match the module, Lean version, slice mode, process
  exit, and IR digest in both reports. Acceptance also requires the checked
  count to equal the exported count. The cross-check has a 600-second
  timeout. It covers the adapter's declaration slice.
- `stop` closes the worker pipes, waits for normal exits and removes the
  socket and temporary files. Startup refuses to overwrite any existing path.
  Use a new socket path if a prior server crashed.

## Wire format

Send one UTF-8 JSON object per line over a local mode-0600 Unix stream socket.
A connection can issue many requests. Requests execute serially. A string
or integer `id` is echoed for parsed requests. Raw relative file names resolve
under the server root. The request and source limits are 64 MiB each, including
escaping for the wire limit. The server rejects duplicate keys and unknown
fields.

```jsonl
{"op":"status"}
{"op":"warm","file":"Example.lean"}
{"op":"check-edit","file":"Example.lean","source":"def n := 2\n","module":"Example","kernel":true}
{"op":"stop"}
```

Successful requests have `ok: true`, `schema: "lamb_daemon_v1"`, `op`,
`lean_version` and `elapsed_us` (server processing time after queueing and
JSON decoding, including any worker launch or kernel check for this request).
A checked file can be rejected with `ok: true`. Its other fields are

| Field | Meaning |
| --- | --- |
| `accepted`, `lean_accepted` | Overall and Lean-only outcomes |
| `diagnostics` | Lean messages with severity, message, file, one-based line, zero-based column and optional end position |
| `imports_reused` | Whether Lean reused the previous imported environment |
| `commands`, `reused_commands` | Top-level command count and prefix with identical elaboration result tasks, excluding the terminal command |
| `worker_pid`, `module` | PID reported by the Lean interpreter and active module |
| `kernel` | Optional kernel report |

`status` drops expired workers and entries with changed or missing imports
before listing `files`. It also reports `worker_starts`, `checks`, `cache_hits`,
`root` and `server_pid`. Service and input errors have `ok: false` and an `error`
string. CLI exit status is 0 for success, 1 for a checked rejection and 2
for service or input errors.

## Reuse and invalidation

Each worker retains Lean's initial imported command state and, when reusable,
the most recent `IncrementalState`. It calls `IO.processCommandsIncrementally`
with the new parser context and the previous snapshot. Lean determines which
syntax, command state and diagnostics remain valid. A minimized snapshot or
one with missing syntax or parser errors loses its command prefix. The worker
keeps the imported environment and parses the next edit from the start.
Ordinary type errors still allow prefix reuse. The task identity
comparison only measures what Lean reused. The daemon keeps two document
workers by default, evicting the least recently used one. Set `--max-files N`
to change this memory bound. GNU `timeout` limits each Lean process to 24 hours.
The server replaces an expired worker on the next check. An expiry during a
check returns a service error, and the next request starts a fresh worker.

A changed canonical file path, module, parsed header or project artifact
forces a fresh environment. The daemon checks the mapped transitive import files'
device, inode, size, mtime and ctime and checks earlier package roots on
the search path, including newly shadowing package directories and root
`.olean` files. Detection of an import change during elaboration produces a
service error. Retry after the build finishes. The pinned toolchain library,
Lake configuration, native plugins and environment variables are assumed
stable until a restart. Avoid concurrent builds or in-place changes to mapped
artifacts. Commands that read external state or perform side effects can
behave differently when their snapshots are reused. Like stock Lean, warnings
(including `sorry`) do not by themselves reject a file.

## Tests

Run the protocol, socket and invalidation tests, then compare edits against
stock Lean from the repository root with the two release binaries already
built. The differential checks use fresh temporary projects under `/tmp`.

```sh
CARGO_TARGET_DIR=/dev/shm/lamb-kernel-target CARGO_BUILD_JOBS=2 OMP_NUM_THREADS=1 \
  ionice -c 3 nice -n 15 timeout 600 cargo test --offline --locked \
  --manifest-path crates/lamb-daemon/Cargo.toml
OMP_NUM_THREADS=1 ionice -c 3 nice -n 15 timeout 600 python3 crates/lamb-daemon/tests/smoke.py \
  --bin /dev/shm/lamb-kernel-target/release/lamb-daemon \
  --kernel-bin /dev/shm/lamb-kernel-target/release/lamb-kernel --full
```

Omit `--full` for the short smoke run, use `--version 4.34.0` for one
toolchain, or add `--lake` to use Lake's environment for the reference and
the daemon. Full checks include a 129-command prefix, split module artifacts,
alternate files, and an imported dependency rebuilt with its original mtime.
The evidence digest covers outcomes, module names, reuse counts, diagnostics
and optional kernel IR hashes. It excludes wall time, process IDs and the
random project directory.
