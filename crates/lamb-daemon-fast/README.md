# Local Lean edit service

Run these commands at the repository root. The projects and local Lean
installation must be trusted. Elaborating Lean code can run initializers,
commands and tactics. The daemon and module adapter are outside the verified
kernel boundary.

```sh
export CARGO_TARGET_DIR=/dev/shm/lamb-kernel-target CARGO_BUILD_JOBS=4 OMP_NUM_THREADS=1
ionice -c 3 nice -n 15 cargo build --locked --release --manifest-path crates/lamb-daemon-fast/Cargo.toml --bin lamb-daemon-v2
ionice -c 3 nice -n 15 scripts/build_worker.sh
export PATH="$CARGO_TARGET_DIR/release:$PATH"
export LAMB_DAEMON_SOCKET="$XDG_RUNTIME_DIR/lamb-v2.sock"
lamb-daemon-v2 serve --root /path/to/project --lake
```

In a second terminal with the same environment, run the client from your
Lean project. Use `--stdin` for unsaved contents. Exit codes are 0 for
acceptance, 1 for rejection and 2 for an input or service error.

```sh
lamb-daemon-v2 warm MyProject/Main.lean --kernel
lamb-daemon-v2 check-edit MyProject/Main.lean --kernel
lamb-daemon-v2 status
lamb-daemon-v2 stop
```

The server uses the project's toolchain pin or `--lean-version`. Native
workers for 4.32.2, 4.34.0 and 4.35.0 go next to the daemon. To build a
single worker, pass `--version 4.34.0` to the script. Set
`LAMB_DAEMON_WORKER_DIR` to require binaries from a specific directory.
Without that variable, a detached daemon can run its embedded Lean source
when a matching binary is absent. It checks the worker's source SHA-256
and Lean version on startup to detect stale builds. Responses report
`native_worker`.

## What a check covers

* A document worker owns its import environment, original source and Lean
  snapshots. Workers retire on a header or import change, including rebuilt
  transitive modules, split files and earlier search path shadows. A fresh
  whole check sets a new baseline. A replay never changes the baseline.
* A clean ordinary definition or theorem may have an editable single-line
  term with an expected type, including a closing `exact`. The worker uses
  Lean's parser, original local context and elaborator. It checks a new
  declaration plus its affected suffix. A terminal theorem can use a
  kernel-checked function of the edited subproof. Each new application is
  kernel-checked, with structural verification of the beta substitution.
  A two-branch `constructor` can expose the first closing `exact` when
  the second goal and its local context are already fixed. The worker
  replays the second branch and compares its proof before reuse. An
  exact undo of the entire source can reuse the original elaborated term.
  The worker rebuilds and checks the affected declarations on every undo.
* A `--kernel` warmup checks a private module's complete slice. For each
  eligible site, the Rust checker separately checks the complement without
  that declaration or any transitive dependent. On edits it restores a
  private copy, validates the new expression graph and checks new support
  definitions, the complete changed declaration and all dependents. There
  is no module write for this path. Both Lean and Rust must accept.
* Unsupported syntax and commands, changed dependencies outside the
  restricted graph, uncertain diagnostics, resource limits and failed
  kernel replay use ordinary incremental elaboration and, for successful
  Lean elaboration with `--kernel`, a fresh whole slice. Use `warm` to request
  a whole check explicitly. Passing `serve --kernel-bin PATH` forces that
  external checker on every accepted Lean input requested with `--kernel`.
* Whole reports have the `lamb_kernel_olean_v1` schema. Only a whole report
  has `ir_sha256`. A `lamb_kernel_delta_v2` report identifies the checked
  base, the changed declaration alone, and the changed declaration plus
  any new support definitions in three distinct SHA-256 fields. Its
  counters cover the current replay. `rechecked` lists previously present
  declarations, and `new_imports` lists new support definitions.

## Official Lean 4.35.0 prelude

The frozen v1 prelude rejects some official 4.35.0 String and Char slices
with `invalid_induct`. The default service and direct CLI preserve that
verdict. The explicit server option `--lean-4.35-compat` requires the
official release commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` in
the worker and every loaded module and split companion. It admits an
additional 19 structural rules using the same matcher before kernel
checking. Reports identify uses of this policy and the v1 rejection. It
cannot be combined with an external checker.

## Reproduction

Set `FROZEN` to the unmodified v1 kernel executable. The differential suite
and benchmark use temporary projects. The benchmark runs the frozen S4
fresh-client measurements plus separate, untimed fresh Lean, whole-kernel
and canonical projection comparisons. The 4.35.0 option is necessary for
accepted kernel measurements on the affected slices. Rejected warmups
abort the run.

```sh
bin="$CARGO_TARGET_DIR/release/lamb-daemon-v2"
ionice -c 3 nice -n 15 python3 crates/lamb-daemon-fast/tests/differential.py --bin "$bin" --kernel-bin "$FROZEN"
ionice -c 3 nice -n 15 python3 crates/lamb-olean-fast/tests/prelude435.py --frozen-kernel "$FROZEN"
Use `lamb-daemon-v2 serve` and `check-edit` with `--kernel` to compare incremental edits against cold Lean runs.
```
