#!/usr/bin/env python3
"""Detached install and incremental frontend differential tests, in temporary projects only."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile

VERSIONS = ("4.32.2", "4.34.0", "4.35.0")


def verify(args, version, root):
    # Copy just the executable. A checkout-relative Worker.lean would fail here.
    daemon = root / "lamb-daemon"
    shutil.copy2(args.bin, daemon)
    address = root / "socket"
    source = root / "Probe.lean"
    (root / "lean-toolchain").write_text(f"leanprover/lean4:v{version}\n")
    (root / "lakefile.toml").write_text('name = "probe"\nversion = "0.1.0"\n')
    early = root / "early"
    early.mkdir()
    env = {**os.environ, "TMPDIR": str(root), "LEAN_PATH": os.pathsep.join(map(str, (early, root))),
           "ELAN_TOOLCHAIN": "leanprover/lean4:v" + version}

    def lean(*options, valid=True):
        cmd = (["lake", "env"] if args.lake else []) + ["lean", "-j2", *options]
        p = subprocess.run(["timeout", "600", *cmd], cwd=root, env=env,
                           text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        assert p.returncode == (0 if valid else 1), (cmd, p.returncode, p.stdout)

    def cli(*options, code=0, text=None):
        p = subprocess.run([daemon, *options, "--socket", address], cwd=root, env=env,
                           text=True, input=text, capture_output=True, timeout=600)
        assert p.returncode == code, (p.args, p.returncode, p.stdout, p.stderr)
        j = json.loads(p.stdout)
        assert j["ok"] == (code != 2), j
        return j

    checks = comparisons = kernel_checks = longest_prefix = 0
    evidence = hashlib.sha256()

    def record(result):
        nonlocal checks, kernel_checks, longest_prefix
        stable = {k: result[k] for k in ("accepted", "lean_accepted", "module", "imports_reused",
                                         "commands", "reused_commands", "diagnostics")}
        if result["kernel"] is not None:
            stable["kernel_hash"] = result["kernel"]["ir_sha256"]
            kernel_checks += 1
        longest_prefix = max(longest_prefix, result["reused_commands"])
        # Exclude process ids, wall times, and temporary directory names.
        evidence.update(json.dumps(stable, sort_keys=True).replace(str(root), "$PROJECT").encode())
        evidence.update(b"\n")
        checks += 1

    def check(contents, valid=True, *, disk=False, warm=False, kernel=False, compare=False):
        nonlocal comparisons
        if compare:
            source.write_text(contents)
            lean(source.name, valid=valid)
            comparisons += 1
        if disk:
            source.write_text(contents)
        before = source.read_bytes()
        opts = [] if disk else ["--stdin"]
        if kernel:
            opts += ["--kernel"]
        result = cli("warm" if warm else "check-edit", source.name, *opts,
                     code=0 if valid else 1, text=None if disk else contents)
        assert source.read_bytes() == before
        assert result["lean_version"] == version, result
        assert result["accepted"] == result["lean_accepted"] == valid, result
        errors = [d for d in result["diagnostics"] if d["severity"] == "error"]
        assert bool(errors) != valid and all(d["message"] and d["line"] >= 1 for d in errors), result
        assert (result["kernel"] is not None) == (valid and kernel), result
        assert 0 <= result["reused_commands"] <= result["commands"], result
        record(result)
        return result

    def build(name, body):
        (root / f"{name}.lean").write_text(body)
        lean("-o", "fresh.olean", f"{name}.lean")
        # Replace the file atomically as in a build. Keep its old mtime to
        # ensure that the dependency check also sees inode changes.
        old = root / f"{name}.olean"
        if old.exists():
            mtime = old.stat().st_mtime_ns
            os.utime(root / "fresh.olean", ns=(mtime, mtime))
        (root / "fresh.olean").replace(old)

    cmd = [daemon, "serve", "--socket", address, "--root", root, "--max-files", "2"]
    if args.lake:
        cmd += ["--lake"]
    if args.kernel_bin:
        cmd += ["--kernel-bin", args.kernel_bin]
    server = subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True, cwd=root, env=env)
    try:
        ready = json.loads(server.stdout.readline())
        assert ready["ok"] and ready["lean_version"] == version and ready["op"] == "ready", ready
        assert address.stat().st_mode & 0o777 == 0o600
        cli("serve", code=2)
        assert cli("status")["files"] == []
        cli("check-edit", "Missing.lean", code=2)
        with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as raw:
            raw.settimeout(600)
            raw.connect(str(address))
            with raw.makefile("rwb", buffering=0) as stream:
                def call(data):
                    if isinstance(data, dict):
                        data = json.dumps(data, ensure_ascii=False)
                    stream.write(data.encode() + b"\n")
                    return json.loads(stream.readline())

                for malformed in ["{", "null", '{"op":"stop","op":"status"}',
                                  {"op": "stop", "source": "oops"}, {"op": "bogus"},
                                  {"op": "warm", "file": "Probe.lean", "source": 42}]:
                    assert not call(malformed)["ok"]
                assert call({"op": "status", "id": 7})["id"] == 7
                assert call({"op": "invalid", "id": 8})["id"] == 8
                # A persistent stream must not starve one-shot CLI clients.
                assert cli("status")["checks"] == 0
                base = "import Init\ndef αβ : Nat := 1\ndef other := αβ\n"
                valid = base + "theorem result : other = 1 := by rfl\n"
                invalid = base + "theorem result : other = 2 := by rfl\n"
                first = check(valid, warm=True, disk=True, compare=True)
                assert not first["imports_reused"] and first["reused_commands"] == 0, first
                assert first["commands"] == 3, first
                second = check(invalid, False, disk=True, compare=True)
                assert second["imports_reused"] and second["reused_commands"] == 2, second
                assert second["worker_pid"] == first["worker_pid"]
                assert any(d["line"] == 4 for d in second["diagnostics"]), second
                fixed = check(valid)
                assert fixed["reused_commands"] == 2, fixed
                exact = check(valid)
                assert exact["reused_commands"] == 3, exact
                # The suffix is unchanged. An early edit changes its meaning.
                changed = check(valid.replace("Nat := 1", "Nat := 2"), False, compare=args.full)
                assert changed["imports_reused"] and not changed["reused_commands"], changed
                # Commands with diagnostics may be reused. Errors must neither
                # disappear on a suffix edit nor survive after being fixed.
                broken = 'import Init\ndef x : Nat := "oops"\ndef tailValue := 1\n'
                check(broken, False)
                assert check(broken + "#check x\n", False)["reused_commands"] >= 1
                assert check(valid)["accepted"]
                check(base + "theorem bad : True := by\n", False)
                check(valid.replace("\n", "\r\n"))
                check(base + 'def bird := "🦉"\n')
                check(base + "#eval IO.println \"LAMB/1 fake reply\"\n")
                # Text sent over a persistent raw JSONL session is also UTF-8.
                raw_result = call({"op": "check-edit", "id": "ϕ", "file": "Probe.lean",
                                   "source": base + "#check αβ\n"})
                assert raw_result["id"] == "ϕ" and raw_result["accepted"], raw_result
                assert raw_result["diagnostics"][0]["severity"] == "information", raw_result
                record(raw_result)

                if args.full:
                    # A late proof edit must retain a nontrivial open namespace
                    # and many live declarations, then re-elaborate the suffix.
                    prefix = "import Init\nnamespace Branch\n" + "".join(
                        f"def entry{i} : Nat := {i}\n" for i in range(128)
                    )
                    long_case = prefix + "theorem last : entry127 = 127 := rfl\nend Branch\n"
                    check(long_case, compare=True)
                    changed = check(long_case.replace("= 127 := rfl", "= 128 := rfl"),
                                    False, compare=True)
                    assert changed["reused_commands"] == 129, changed
                    assert check(long_case)["reused_commands"] == 129
                    # Lean's incremental parser must revisit preceding commands
                    # when a token near their boundary changes.
                    check("import Init\ndef p := 1\nprivate def q := p\n", compare=True)
                    check("import Init\ndef p := 1\nprivatedef q := p\n", False, compare=True)
                    # One worker per document, with capacity for alternating files.
                    other = call({"op": "check-edit", "file": "Other.lean",
                                  "source": "def fresh : Nat := 9\n"})
                    assert other["accepted"] and not other["imports_reused"], other
                    record(other)
                    assert len(cli("status")["files"]) == 2
                    assert check(valid)["worker_pid"] == first["worker_pid"]
                    # Explicit module changes also invalidate the cached snapshot.
                    opts = ["--kernel"] if args.kernel_bin else []
                    rename = cli("check-edit", source.name, "--stdin", "--module",
                                 "Pkg.Probe", *opts, text=valid)
                    assert not rename["imports_reused"] and rename["module"] == "Pkg.Probe"
                    if args.kernel_bin:
                        assert rename["kernel"]["module"] == "Pkg.Probe"
                        assert not (root / "Pkg").exists()
                    record(rename)
                    assert {f["module"] for f in cli("status")["files"]} == {"Probe", "Pkg.Probe"}
                    check("#lang lean4\n" + valid, compare=True)

                if args.kernel_bin:
                    a = check("import Init\ndef answer : Nat := 42\n", kernel=True)
                    b = check("import Init\ndef answer : Nat := 43\n", kernel=True)
                    assert a["kernel"]["check"]["accepted"] and b["kernel"]["check"]["accepted"]
                    assert a["kernel"]["ir_sha256"] != b["kernel"]["ir_sha256"]
                    assert not (root / "Probe.olean").exists()
                    check(invalid, False, kernel=True)

                # A minimized snapshot has lost the parser state. After a
                # definition disappears it must also disappear from the proof.
                minimized = ("set_option internal.cmdlineSnapshots true\n"
                             "def x := 1\ndef b := 2\ntheorem t : x = 1 := rfl\n")
                check(minimized, compare=True)
                deleted = check(minimized.replace("def x := 1\n", ""), False,
                                compare=True, kernel=bool(args.kernel_bin))
                assert deleted["imports_reused"] and deleted["reused_commands"] == 0, deleted
                assert check(minimized)["reused_commands"] == 0
                # Recovery syntax can be the same for different offending tokens.
                for token in (")", "]"):
                    bad = check("def a := 1\n" + token + "\n", False, compare=args.full)
                    assert token in bad["diagnostics"][0]["message"], bad
                (root / "Folder").mkdir()
                virtual = cli("check-edit", "Folder/../Draft.lean", "--stdin", text="def tmp := 1\n")
                assert virtual["module"] == "Draft" and not (root / "Draft.lean").exists()
                record(virtual)

                if args.full:
                    # The module system uses split .olean output and visibility
                    # rules in all three supported toolchains.
                    header = "module\npublic import Init\n"
                    body = "def exported : Nat := 7\ntheorem holds : exported = 7 := rfl\n"
                    # An exported proof may not unfold an unexposed definition.
                    check(header + "public section\n" + body, False, compare=True)
                    modern = header + "@[expose] public section\n" + body
                    check(modern, compare=True, kernel=bool(args.kernel_bin))
                    modern_error = check(modern.replace("= 7 := rfl", "= 8 := rfl"),
                                         False, compare=True)
                    assert modern_error["reused_commands"] == 2, modern_error
                    build("Dep", "def depValue : Nat := 1\n")
                    build("Middle", "import Dep\n")
                    dependent = "import Middle\ntheorem consistency : depValue = 1 := by rfl\n"
                    imported = check(dependent, compare=True)
                    assert not imported["imports_reused"] and imported["reused_commands"] == 0, imported
                    assert check(dependent)["imports_reused"]
                    build("Dep", "def depValue : Nat := 2\n")
                    stale = check(dependent, False, compare=True)
                    assert not stale["imports_reused"] and stale["worker_pid"] != imported["worker_pid"]
                    assert check(dependent.replace("= 1", "= 2"))["accepted"]
                    # A deleted transitive dependency must also invalidate the
                    # entry seen by status, even before another edit request.
                    before = cli("status")["files"]
                    assert any(f["worker_pid"] == stale["worker_pid"] for f in before)
                    (root / "Dep.olean").rename(root / "retired.olean")
                    assert cli("status")["files"] == [
                        f for f in before if f["worker_pid"] != stale["worker_pid"]
                    ]
                    missing = check("import MissingDependency\n", False, compare=True)
                    assert not missing["imports_reused"]
                    build("MissingDependency", "def nowAvailable := true\n")
                    assert not check("import MissingDependency\n", compare=True)["imports_reused"]
                    # Lean searches by whole package name, including quoted
                    # dots, and ignores a bare file shadowing a directory.
                    for pkg in ("Pkg", "Lib.V1"):
                        late = root / pkg
                        late.mkdir()
                        name = "«Lib.V1»" if "." in pkg else pkg
                        dep = f"import {name}.Dep\ntheorem ok : imported = 1 := rfl\n"
                        build(pkg + "/Dep", "def imported : Nat := 1\n")
                        if pkg == "Pkg":
                            (early / pkg).write_text("placeholder")
                        original = check(dep, compare=True)
                        assert check(dep)["imports_reused"]
                        (early / pkg).unlink(missing_ok=True)
                        (early / pkg).mkdir()
                        (late / "Dep.lean").write_text("def imported : Nat := 2\n")
                        lean("-o", f"early/{pkg}/Dep.olean", f"{pkg}/Dep.lean")
                        shadowed = check(dep, False, compare=True)
                        assert not shadowed["imports_reused"]
                        assert shadowed["worker_pid"] != original["worker_pid"]
                        check(dep.replace("= 1", "= 2"), compare=True)
                    assert not check(valid)["imports_reused"]
                status = cli("status")
                assert status["checks"] == checks and status["cache_hits"] > 0, status
                cli("stop")
    finally:
        # Close the server through its own protocol, including on a failed test.
        if address.exists():
            subprocess.run([daemon, "stop", "--socket", address], cwd=root, env=env,
                           capture_output=True, timeout=600)
        server.wait(timeout=600)
    assert server.returncode == 0, server.returncode
    assert not address.exists()
    assert not list(root.glob(".lk-*")), list(root.glob(".lk-*"))
    return {"version": version, "checks": checks, "evidence_sha256": evidence.hexdigest(),
            "stock_comparisons": comparisons, "kernel_checks": kernel_checks,
            "longest_reused_prefix": longest_prefix,
            "full": args.full, "lake": args.lake,
            "kernel": bool(args.kernel_bin)}


def main():
    if not __debug__:
        raise RuntimeError("run the smoke suite without Python optimization so assertions execute")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", required=True, type=lambda s: Path(s).resolve(strict=True))
    parser.add_argument("--kernel-bin", type=lambda s: Path(s).resolve(strict=True))
    parser.add_argument("--version", action="append", choices=VERSIONS)
    parser.add_argument("--full", action="store_true", help="include changed transitive imports and module names")
    parser.add_argument("--lake", action="store_true", help="use lake env for worker and reference checks")
    args = parser.parse_args()
    for version in args.version or VERSIONS:
        with tempfile.TemporaryDirectory(prefix="ld-", dir=os.environ.get("LAMB_DAEMON_TEST_TMP", "/tmp")) as tmp:
            print(json.dumps(verify(args, version, Path(tmp)), sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
