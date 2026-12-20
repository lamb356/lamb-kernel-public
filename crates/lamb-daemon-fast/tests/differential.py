#!/usr/bin/env python3
"""Fresh Lean diagnostics and real daemon state transitions in isolated projects."""
from __future__ import annotations

import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

VERSIONS = ("4.32.2", "4.34.0", "4.35.0")
PRELUDE = Path(__file__).resolve().parents[2] / "lamb-olean-fast/tests/Prelude435.lean"


def require(condition, detail):
    if not condition:
        raise RuntimeError(str(detail))


def digest(data):
    return hashlib.sha256(json.dumps(data, separators=(",", ":"), sort_keys=True).encode()).hexdigest()


def suite(args, version, root):
    pin = "leanprover/lean4:v" + version
    env = dict(os.environ, TMPDIR=str(root), LEAN_PATH=str(root), ELAN_TOOLCHAIN=pin,
               OMP_NUM_THREADS="1", LEAN_NUM_THREADS="2")
    env.pop("LEAN_SYSROOT", None)
    (root / "lean-toolchain").write_text(pin + "\n")
    source = root / "Probe.lean"
    address = root / "probe.sock"
    records = []

    def run(*cmd, code=0, text=None):
        proc = subprocess.run(cmd, cwd=root, env=env, input=text, capture_output=True,
                              text=True, timeout=300)
        require(proc.returncode == code, (cmd, proc.returncode, proc.stdout, proc.stderr))
        return proc.stdout

    def cli(*flags, **kwargs):
        data = json.loads(run(args.bin, *flags, "--socket", address, **kwargs))
        require(data["ok"], data)
        return data

    @contextmanager
    def serve(*flags):
        server = subprocess.Popen([args.bin, "serve", "--root", root, "--socket", address, *flags],
                                  cwd=root, env=env, stdin=subprocess.DEVNULL,
                                  stdout=subprocess.PIPE, text=True)
        try:
            ready = json.loads(server.stdout.readline())
            require(ready["ok"] and ready["lean_version"] == version, ready)
            yield
        finally:
            if address.exists():
                cli("stop")
            require(server.wait(timeout=60) == 0, "unclean daemon stop")
            require(not address.exists() and not list(root.glob(".lk-*")), "temporary file leak")

    def normalize(d):
        if "pos" in d:
            d = dict(file=d["fileName"], severity=d["severity"], line=d["pos"]["line"],
                     column=d["pos"]["column"], end=d.get("endPos"), message=d["data"])
        return {**d, "file": str((root / d["file"]).relative_to(root)),
                "message": d["message"].replace(str(root), "$PROJECT")}

    def check(name, contents, *, ok=True, kernel=False, warm=False, reject=False, path=None):
        # A separately launched, stateless Lean invocation checks every edit.
        source.write_bytes(contents.encode())
        stock = run("lean", "-j2", "--json", source.name, code=int(not ok))
        expected = [normalize(d) for d in map(json.loads, stock.splitlines())
                    if not d.get("isSilent", False)]
        flags = ("--kernel",) if kernel else ()
        reply = cli("warm" if warm else "check-edit", source.name, *flags, code=int(not ok or reject))
        require(reply["native_worker"] and reply["lean_accepted"] == ok
                and reply["accepted"] == (ok and not reject), (name, reply))
        require([normalize(d) for d in reply["diagnostics"]] == expected,
                (name, expected, reply["diagnostics"]))
        require(source.read_bytes() == contents.encode() and not source.with_suffix(".olean").exists(),
                "daemon changed source or leaked a compiled module")
        report = reply["kernel"]
        require((report is not None) == (ok and kernel), (name, reply))
        if report is not None:
            require(report["check"]["accepted"] == (not reject), (name, report))
        if path:
            require(("delta" in reply) == (path == "delta"), (name, path, reply))
        stable = dict(case=name, diagnostics=expected, accepted=reply["accepted"],
                      lean_accepted=reply["lean_accepted"], reused=reply["imports_reused"],
                      rechecked=reply.get("delta"), composed=reply.get("checked_context"),
                      source=hashlib.sha256(contents.encode()).hexdigest())
        if report:
            stable["kernel"] = {key: report.get(key) for key in (
                "mode", "ir_sha256", "changed_ir_sha256", "delta_ir_sha256", "rechecked",
                "new_imports", "prelude", "v1_prelude_error")}
            stable["kernel"]["error"] = report["check"]["error_kind"]
        records.append(stable)
        return reply

    base = ("import Init\nnamespace Probe\ndef seed : Nat := 17\ndef value : Nat := seed + 2\n"
            "end Probe\n")
    change = lambda term: base.replace("seed + 2", term)
    valid = change("id (seed + 2)")
    with serve():
        first = check("seed", base, kernel=True, warm=True, path="full")
        delta = check("edited", valid, kernel=True, path="delta")
        require(delta["kernel"]["base_ir_sha256"] == first["kernel"]["ir_sha256"], delta)
        check("invalid", change("false"), ok=False, kernel=True, path="delta")
        check("different-error", change("true"), ok=False, kernel=True, path="delta")
        repair = check("repair", base, kernel=True, path="delta")
        require(repair["kernel"]["changed_ir_sha256"] != delta["kernel"]["changed_ir_sha256"], repair)
        if args.pilot:
            return records

        # An earlier error invalidates the old replay site. Reusing an error
        # snapshot must keep all prior errors, including on a different RHS.
        broken = base.replace("Nat := 17", "Nat := false")
        check("earlier-error", broken, ok=False, kernel=True)
        check("earlier-with-valid-tail", broken.replace("seed + 2", "id (seed + 2)"),
              ok=False, kernel=True, path="full")
        check("two-errors", broken.replace("seed + 2", "false"), ok=False, path="full")
        check("fixed-both", base, path="full")
        check("switch-to-kernel", valid, kernel=True, path="full")
        check("new-term-error", change("id true"), ok=False, kernel=True, path="full")
        check("syntax-error", change(")"), ok=False, path="full")
        check("new-syntax-error", change("]"), ok=False, path="full")
        check("unknown-identifier", change("notInScope"), ok=False, path="full")
        check("syntax-repair", base, path="full")
        check("other-term", change("seed + 7"))
        check("new-command", change("seed + 2\n#check seed"), path="full")
        check("warning", change("by sorry"), path="full")
        check("warning-removed", base, path="full")
        check("run-tactic", change("by exact 1"), path="full")
        check("bad-tactic", change("by exact false"), ok=False)
        check("custom-notation", base.replace("def value", 'local notation "seventeen" => seed\ndef value')
              .replace("seed + 2", "seventeen + 2"), path="full")
        check("parser-reset", change("seventeen + 2"), ok=False, path="full")
        check("parser-repair", base, path="full")

        # The command being edited is the last line and has no newline.
        # Include multibyte identifiers before and inside the changed term.
        end = "import Init\ndef α : Nat := 7\ndef β : Nat := α + 1"
        check("unicode-base", end, warm=True)
        check("unicode-valid", end.replace("α + 1", "id (α + 1)"), path="delta")
        check("unicode-error", end.replace("α + 1", "false"), ok=False, path="delta")
        check("unicode-repair", end, path="delta")
        check("unicode-crlf", end.replace("\n", "\r\n"), path="full")
        check("unicode-crlf-error", end.replace("\n", "\r\n").replace("α + 1", "false"),
              ok=False, path="full")

        polymorphic = "import Init\nnamespace Probe\ndef x : List Nat := List.nil\nend Probe\n"
        check("polymorphic", polymorphic, warm=True)
        check("metavariable-number", polymorphic.replace("List.nil", "none"),
              ok=False, path="full")
        inferred = "import Init\nnamespace Probe\ndef x := 17\nend Probe\n"
        check("inferred-signature", inferred, warm=True)
        check("inferred-bool", inferred.replace("17", "false"), path="full")
        instance = ("import Init\nnamespace Probe\n"
                    "def x (α : Type) [Inhabited α] : α := id default\nend Probe\n")
        check("local-instance", instance, warm=True)
        check("local-instance-edit", instance.replace("id default", "id (id default)"), path="full")

        unfolding = base.replace("def value : Nat := seed + 2",
                                 "def agree : Fin (seed + 1) := Fin.mk 17 (Nat.lt_succ_self 17)")
        clean = check("unfolding", unfolding, warm=True)
        require(not clean["diagnostics"], clean)
        failed = check("cascading", unfolding.replace("Nat := 17", "Nat := false"),
                       ok=False, path="full")
        require(len(failed["diagnostics"]) > 1, failed)
        check("cascading-repair", unfolding, path="full")

        proof = ("import Init\nnamespace Probe\ntheorem keep (P : Prop) (h : P) : P := by\n"
                 "  exact id h\nend Probe\n")
        check("proof", proof, kernel=True, warm=True)
        changed = check("proof-edit", proof.replace("id h", "id (id h)"), kernel=True, path="delta")
        require(changed["checked_context"], changed)
        check("proof-error", proof.replace("id h", "false"), ok=False, kernel=True)
        check("proof-repair", proof, kernel=True, path="delta")

        # Moving an existing reference from an erased proof into the
        # computation changes compiler acceptance without adding imports.
        for label, decl in [("axiom", "axiom x : Nat"),
                            ("noncomputable", "noncomputable def x : Nat := 5")]:
            for style, prefix in [("term", ""), ("exact", "by\n  exact ")]:
                clean = (f"import Init\nnamespace Probe\n{decl}\n"
                         "def forget (_ : x = x) : Nat := 2\n"
                         f"def test : Nat := {prefix}forget (Eq.refl x) + 0\nend Probe\n")
                key = f"{label}-{style}"
                check(key + "-base", clean, warm=True)
                check(key, clean.replace(" + 0", " + x + 0"), ok=False, path="full")

        # A larger proof can cause Lean to introduce an auxiliary whose
        # name collides with a later, otherwise independent declaration.
        helper = ("import Init\nnamespace Probe\n"
                  "def first (n : Nat) (_ : True) : Nat := n\n"
                  "def test : Nat := first 0 (id True.intro)\n"
                  "def test._proof_1 : Nat := 0\nend Probe\n")
        check("helper-base", helper, warm=True, kernel=True, path="full")
        check("proof-helper", helper.replace("first 0 (id True.intro)",
              "first (first 0 (id True.intro)) (id (id True.intro))"),
              ok=False, kernel=True, path="full")

        # Closing a local goal can still change later tactic execution.
        # The old theorem remains type-correct in all of these examples.
        choose = ("import Init\nnamespace Probe\ndef OK (_n : Nat) : Prop := True\n"
                  "theorem choose : ∃ n : Nat, OK n := by\n"
                  "  refine ⟨?_, ?_⟩\n  · change Nat\n    exact 1\n"
                  "  · guard_target =ₛ OK 1\n    exact True.intro\nend Probe\n")
        proof_arg = ("import Init\nnamespace Probe\ndef OK (_h : True) : Prop := True\n"
                     "theorem p : True := True.intro\n"
                     "theorem choose : ∃ h : True, OK h := by\n"
                     "  refine ⟨?_, ?_⟩\n  · change True\n    exact p\n"
                     "  · guard_target =ₛ OK p\n    exact True.intro\nend Probe\n")
        following = ("import Init\nnamespace Probe\ndef x : Nat := 1\n"
                     "theorem agree : x = 1 := by\n  unfold x\n"
                     "  guard_target =ₛ 1 = 1\n  rfl\nend Probe\n")
        for label, clean, broken in [
            ("sibling", choose, choose.replace("exact 1", "exact 2")),
            ("sibling-defeq", choose, choose.replace("exact 1", "exact id 1")),
            ("sibling-proof", proof_arg, proof_arg.replace("exact p", "exact id p")),
            ("following-tactic", following, following.replace(":= 1\n", ":= id 1\n")),
        ]:
            for mode in (False, True):
                case = label + ("-kernel" if mode else "-plain")
                check(case + "-base", clean, warm=True, kernel=mode, path="full")
                bad = check(case, broken, ok=False, kernel=mode, path="full")
                require(any("main goal" in d["message"] for d in bad["diagnostics"]), bad)
                check(case + "-repair", clean, kernel=mode, path="full")

        # A subsequent branch is replayed only when its goal and local
        # context are already closed under the earlier metavariable state.
        pair = ("import Init\nnamespace Probe\ntheorem split (P Q : Prop) (h : P) (g : Q) : P ∧ Q := by\n"
                "  constructor\n  · exact id h\n  · exact g\nend Probe\n")
        check("pair-base", pair, warm=True, kernel=True, path="full")
        check("pair-edit", pair.replace("id h", "id (id h)"), kernel=True, path="delta")
        check("pair-error", pair.replace("id h", "false"), ok=False, kernel=True)
        check("pair-repair", pair, kernel=True, path="delta")
        # Both branches instantiate the same pattern in this variant.
        # A unique path is required even when a rewrite would be type-safe.
        ambiguous = pair.replace("exact g", "exact id g")
        check("pair-ambiguous", ambiguous, warm=True, kernel=True, path="full")
        check("pair-ambiguous-edit", ambiguous.replace("id h", "id (id h)"),
              kernel=True, path="full")
        witness = ("import Init\nnamespace Probe\ntheorem witness : ∃ n : Nat, n = 1 := by\n"
                   "  refine ⟨?_, ?_⟩\n  · exact 1\n  · exact rfl\nend Probe\n")
        check("witness-base", witness, warm=True, kernel=True, path="full")
        check("witness-edit", witness.replace("exact 1", "exact 2"), ok=False, kernel=True, path="full")
        check("witness-repair", witness, kernel=True, path="full")

        suffix = "def next : Nat := value + 3\ndef last : Nat := next + value\ndef other : Nat := 1\n"
        cone = base.replace("end Probe", suffix + "end Probe")
        check("cone", cone, warm=True, kernel=True)
        edit = check("cone-edit", cone.replace("seed + 2", "id (seed + 2)"), kernel=True, path="delta")
        affected = ["Probe.value", "Probe.next", "Probe.last"]
        require(edit["delta"] == affected and edit["kernel"]["rechecked"] == affected, edit)
        check("cone-changed-value", cone.replace("seed + 2", "seed + 7"), kernel=True, path="full")

        def build(value):
            (root / "Dep.lean").write_text(f"def depValue : Nat := {value}\n")
            run("lean", "-j2", "-o", "rebuilt.olean", "Dep.lean")
            (root / "rebuilt.olean").replace(root / "Dep.olean")

        build(3)
        dep = "import Dep\nnamespace Probe\ntheorem reads : depValue = 3 := rfl\nend Probe\n"
        initial = check("import", dep, warm=True, kernel=True)
        old = (root / "Dep.olean").stat()
        build(4)
        os.utime(root / "Dep.olean", ns=(old.st_atime_ns, old.st_mtime_ns))
        stale = check("mtime-restored", dep, ok=False, kernel=True)
        require(not stale["imports_reused"] and stale["worker_pid"] != initial["worker_pid"], stale)
        check("new-import", dep.replace("= 3", "= 4"))
        # Exercise status eviction without passing an artificial companion
        # to the frontend. The main module stays byte-identical throughout.
        (root / "Dep.olean.private").touch()
        require(not cli("status")["files"], "new split file left stale worker live")
        (root / "Dep.olean.private").unlink()
        fresh = check("split-eviction", dep.replace("= 3", "= 4"))
        require(not fresh["imports_reused"], fresh)
        signature = root / "Dep.ir.sig"
        require(not signature.exists(), signature)
        signature.touch()
        require(not cli("status")["files"], "new .ir.sig left stale worker live")
        signature.unlink()
        fresh = check("signature-eviction", dep.replace("= 3", "= 4"))
        require(not fresh["imports_reused"], fresh)
        if version == "4.35.0":
            default = check("default-435", PRELUDE.read_text(), warm=True, kernel=True, reject=True)
            require(default["kernel"]["check"]["error_kind"] == "invalid_induct", default)

    # A single module path can be relative to more than one search root.
    # Lean resolves a package using the *first* matching directory.
    early, middle = root / "early", root / "middle"
    early.mkdir()
    (middle / "P").mkdir(parents=True)
    (root / "P").mkdir()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [early, middle, middle / "P"]))
    lib = root / "P/M.lean"
    lib.write_text("def nested : Nat := 17\n")
    run("lean", "-j2", "-o", middle / "P/M.olean", "P/M.lean")
    dep = "import P.M\nnamespace Probe\ntheorem reads : nested = 17 := rfl\nend Probe\n"
    with serve():
        old = check("nested-import", dep, warm=True)
        (early / "P").mkdir()
        require(not cli("status")["files"], "nested package shadow left stale worker live")
        lib.write_text("def nested : Nat := 18\n")
        run("lean", "-j2", "-o", early / "P/M.olean", "P/M.lean")
        bad = check("nested-shadow", dep, ok=False, kernel=True)
        require(not bad["imports_reused"] and bad["worker_pid"] != old["worker_pid"], bad)
        check("nested-repair", dep.replace("= 17", "= 18"))
    env["LEAN_PATH"] = str(root)

    if version == "4.35.0":
        with serve("--lean-4.35-compat"):
            official = check("official-435", PRELUDE.read_text(), warm=True, kernel=True)
            require(official["kernel"]["prelude"] == "official-lean-4.35.0", official)
    else:
        run(args.bin, "serve", "--socket", address, "--lean-4.35-compat", code=2)
    run(args.bin, "serve", "--socket", address, "--lean-4.35-compat",
        "--kernel-bin", args.kernel_bin, code=2)

    # A native worker can have the right Lean version but implement an
    # older private protocol. Refuse it before sending any source.
    stale = root / f"lamb-worker-v2-{version}"
    greeting = json.dumps({"lean_version": version, "worker_source": "outdated"})
    stale.write_text("#!/bin/sh\necho " + shlex.quote("LAMB/2 " + greeting) + "\n")
    stale.chmod(0o700)
    failed = run("env", f"LAMB_DAEMON_WORKER_DIR={root}", args.bin, "serve", "--socket", address, code=2)
    require("worker source mismatch" in failed and not address.exists(), failed)

    # The explicit external policy must launch the specified checker on
    # every accepted edit and never launch it on a Lean error.
    wrapper = root / "external"
    log = root / "calls"
    wrapper.write_text('#!/bin/sh\nset -eu\necho "$@" >> calls\nexec '
                       + shlex.quote(str(args.kernel_bin)) + ' "$@"\n')
    wrapper.chmod(0o700)
    with serve("--kernel-bin", wrapper):
        check("external-warm", base, warm=True, kernel=True, path="full")
        check("external-edit", valid, kernel=True, path="full")
        check("external-error", change("false"), ok=False, kernel=True, path="full")
        check("external-repair", base, kernel=True, path="full")
        calls = log.read_text().splitlines()
        require(len(calls) == 3 and all(line.startswith("olean --module Probe --mode slice --check ")
                                        for line in calls), calls)
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--kernel-bin", type=Path, required=True)
    parser.add_argument("--version", choices=VERSIONS, action="append")
    parser.add_argument("--pilot", action="store_true")
    parser.add_argument("--work-dir", type=Path, default=Path(tempfile.gettempdir()))
    parser.add_argument("--rounds", type=int, choices=[1, 2], default=2)
    args = parser.parse_args()
    args.bin = args.bin.resolve(strict=True)
    args.kernel_bin = args.kernel_bin.resolve(strict=True)
    for version in args.version or VERSIONS:
        hashes = []
        for _ in range(args.rounds):
            with tempfile.TemporaryDirectory(prefix="dv2-", dir=args.work_dir) as tmp:
                records = suite(args, version, Path(tmp).resolve())
            hashes.append(digest(records))
        require(len(set(hashes)) == 1, "semantic mismatch across fresh runs")
        print(json.dumps(dict(version=version, checks=len(records),
                              semantic_sha256=hashes, ok=True), sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
