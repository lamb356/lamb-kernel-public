#!/usr/bin/env python3
"""Reproduce the official 4.35.0 prelude drift and verify every new rule."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
CRATE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(CRATE.parents[1] / "research"))
import s2_prelude as frozen

GIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
SUPPLEMENT = CRATE / "src/Prelude435.append"


def supplement(doc):
    """Append new trie entries and structural rules without changing any v1 ID."""
    t = frozen.Templates()
    canonical = t.extract(frozen.reference(frozen.EXPORTS[0]))
    t.extract(frozen.reference(frozen.EXPORTS[1]))
    t.synthetic(canonical)
    for name in frozen.STANDARD:
        rule = t.extract(frozen.standard_axiom(name), [name])[name]
        t.standard.append(("V", name, rule, int(name == "Quot.sound")))
    assert t.render().encode() == frozen.TABLE.read_bytes()
    names, ids = [""], {"": 0}
    for line in t.render().splitlines():
        if not line.startswith("n "):
            continue
        _, p, segment = line.split()
        parent = names[int(p)]
        suffix = ("#" if segment[0] == "n" else "") + segment[1:]
        name = (parent + "." if parent else "") + suffix
        ids[name] = len(names)
        names.append(name)
    before = len(t.nodes), len(t.rules)
    t.extract(doc)
    nodes, rules = list(t.nodes)[before[0]:], list(t.rules)[before[1]:]
    assert (len(nodes), len(rules)) == (57, 19)
    additions = sorted({s for row in nodes + rules for s in row[1:]
                        if isinstance(s, str) and s not in ids})
    assert additions == ["Bool.and", "Bool.or"]
    lines = []
    for name in additions:
        parent, tail = name.rsplit(".", 1)
        lines.append(f"n {ids[parent]} s{tail}")
        ids[name] = len(ids)
    for tag, *args in nodes + rules:
        fields = [str(ids[a] if isinstance(a, str) else a) for a in args]
        lines.append(" ".join([tag, *fields]))
    return ("\n".join(lines) + "\n").encode(), [r[1] for r in rules]


def run(root, env, args, code=0):
    p = subprocess.run(args, cwd=root, env=env, text=True, capture_output=True, timeout=600)
    assert p.returncode == code, (args, p.returncode, p.stdout[-1200:], p.stderr[-1200:])
    return p.stdout.strip()


def main():
    if not __debug__:
        raise RuntimeError("use Python without optimization to run all template checks")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--frozen-kernel", required=True, type=Path)
    parser.add_argument("--write", action="store_true", help="regenerate the supplemental template")
    args = parser.parse_args()
    kernel = args.frozen_kernel.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="prelude435-") as tmp:
        root = Path(tmp).resolve()
        env = {**os.environ, "LEAN_NUM_THREADS": "2", "LEAN_PATH": str(root), "TMPDIR": str(root),
               "ELAN_TOOLCHAIN": "leanprover/lean4:v4.35.0", "LAMB_TEST_MODULE": "Prelude435"}
        env.pop("LEAN_SYSROOT", None)
        assert run(root, env, ["lean", "--githash"]) == GIT
        lib = Path(run(root, env, ["lean", "--print-prefix"])) / "lib/lean"
        (root / "Prelude435.lean").write_bytes((CRATE / "tests/Prelude435.lean").read_bytes())
        run(root, env, ["lean", "-j2", "-o", "Prelude435.olean", "Prelude435.lean"])
        # Build dependents before changing the header. Only the untrusted
        # adapter ever reads the deliberately modified artifacts.
        for module, source in [
            ("Changed", "import Init\ndef prior : Nat := 1\n"),
            ("UsesChanged", "import Changed\ndef later := prior\n"),
            ("Split", "module\npublic import Init\n@[expose] public section\ndef visible : Nat := 1\n"),
        ]:
            (root / f"{module}.lean").write_text(source)
            run(root, env, ["lean", "-j2", "-o", f"{module}.olean", f"{module}.lean"])
        for file in ("Changed.olean", "Split.olean.private"):
            raw = bytearray((root / file).read_bytes())
            assert raw[40:80] == GIT.encode()
            raw[40:80] = b"0" * 40
            (root / file).write_bytes(raw)
        env["LEAN_PATH"] = os.pathsep.join((str(root), str(lib)))
        frozen_report = json.loads(run(root, env, [kernel, "olean", "--module", "Prelude435",
            "--search-path", env["LEAN_PATH"], "--mode", "slice", "--out-json", "fresh.json",
            "--check"], 1))
        assert frozen_report["check"]["error_kind"] == "invalid_induct"
        assert frozen_report["check"]["decls_checked"] == 0
        assert frozen_report["ir_sha256"] == "700bfdf9de609608972a52ad8640a985e671317dd0163f2c59d846907255afae"
        data, rules = supplement(json.loads((root / "fresh.json").read_text()))
        if args.write:
            SUPPLEMENT.write_bytes(data)
        assert SUPPLEMENT.read_bytes() == data
        env["LAMB_MUTATE_NAMES"] = ",".join(rules)
        tests = run(root, env, ["cargo", "test", "--locked", "--manifest-path", CRATE / "Cargo.toml",
            "--release", "--features", "daemon-compat-435", "official_435_mutations", "--",
            "--ignored", "--test-threads=1"])
        assert "1 passed" in tests and "0 failed" in tests, tests
        print(json.dumps(dict(official_git=GIT, input_ir_sha256=frozen_report["ir_sha256"],
              frozen_error="invalid_induct", supplement_sha256=hashlib.sha256(data).hexdigest(),
              rejected_mutations=len(rules), rejected_release_mismatches=4, ok=True),sort_keys=True))


if __name__ == "__main__":
    main()
