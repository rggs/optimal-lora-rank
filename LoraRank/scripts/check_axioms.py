#!/usr/bin/env python3
"""CI gate for the LoraRank formalization.

1. Builds the library (`lake build`).
2. Runs `#print axioms` on every declaration in scripts/main_theorems.txt and fails if any
   depends on an axiom other than Lean's standard three (propext, Classical.choice, Quot.sound)
   or a declaration in the `LoraRank.Hyp` namespace (LoraRank/Hypotheses.lean).
3. Fails if any source file outside LoraRank/Hypotheses.lean contains `sorry`, `admit`,
   or an `axiom` declaration, or if Hypotheses.lean contains `sorry`/`admit`.
4. Reports, per main theorem, the named hypotheses it assumes: the `LoraRank.Hyp.*` structures
   among the premises of its statement (hypotheses are explicit `Prop`-valued arguments, so they do not
   show up in `#print axioms`). The table is also written to scripts/hypothesis_report.txt.

Usage:  python3 scripts/check_axioms.py      (from the LoraRank/ project root)
"""
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
HYP_PREFIX = "LoraRank.Hyp."
ENV = dict(os.environ, PATH=f"{Path.home()}/.elan/bin:" + os.environ.get("PATH", ""))


# A command printing the `LoraRank.Hyp.*` structures assumed as premises of a declaration
# (binder types of its statement; a structure that is only concluded, e.g. by
# `gaussianMaxBound_holds`, is not counted).
HYPS_CMD = """
open Lean Elab Command Meta in
elab "#hyps " id:ident : command => do
  let n := id.getId
  let env ← getEnv
  let some ci := env.find? n | throwError "unknown declaration {n}"
  let hs ← liftTermElabM <| forallTelescope ci.type fun xs _ => do
    let mut acc : Array Name := #[]
    for x in xs do
      for c in (← inferType x).getUsedConstants do
        if (`LoraRank.Hyp).isPrefixOf c && isStructure env c && !acc.contains c then
          acc := acc.push c
    return acc
  logInfo m!"HYPS {n}: {hs.toList}"
"""


def fail(msg: str) -> None:
    print(f"FAIL: {msg}")
    sys.exit(1)


def source_scan() -> None:
    bad = []
    for p in sorted((ROOT / "LoraRank").rglob("*.lean")) + [ROOT / "LoraRank.lean"]:
        text = p.read_text()
        # strip comments (line and block) before scanning
        code = re.sub(r"/-.*?-/", "", text, flags=re.S)
        code = re.sub(r"--.*", "", code)
        rel = p.relative_to(ROOT)
        for kw in ("sorry", "admit"):
            if re.search(rf"\b{kw}\b", code):
                bad.append(f"{rel}: contains `{kw}`")
        if rel != Path("LoraRank/Hypotheses.lean") and re.search(r"^\s*axiom\b", code, re.M):
            bad.append(f"{rel}: declares an `axiom` outside Hypotheses.lean")
    if bad:
        fail("\n  ".join(["source scan:"] + bad))
    print("source scan: OK (no sorry/admit; no axioms outside Hypotheses.lean)")


def main() -> None:
    r = subprocess.run(["lake", "build"], cwd=ROOT, env=ENV, capture_output=True, text=True)
    if r.returncode != 0:
        print(r.stdout[-4000:], r.stderr[-4000:])
        fail("lake build failed")
    print("lake build: OK")
    source_scan()

    names = [l.strip() for l in (ROOT / "scripts/main_theorems.txt").read_text().splitlines()
             if l.strip() and not l.lstrip().startswith("#")]
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=ROOT, delete=False) as f:
        f.write("import LoraRank\n")
        f.write(HYPS_CMD)
        for n in names:
            f.write(f"#print axioms {n}\n")
            f.write(f"#hyps {n}\n")
        tmp = f.name
    try:
        r = subprocess.run(["lake", "env", "lean", tmp], cwd=ROOT, env=ENV,
                           capture_output=True, text=True)
    finally:
        os.unlink(tmp)
    out = r.stdout + r.stderr
    if "error" in out:
        print(out)
        fail("#print axioms run reported errors (unknown declaration?)")
    # Messages look like: 'X' depends on axioms: [a, b, c]   /   'X' does not depend on any axioms
    found = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out, re.S):
        found[m.group(1)] = {a.strip() for a in m.group(2).split(",") if a.strip()}
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", out):
        found[m.group(1)] = set()
    missing = [n for n in names if n not in found]
    if missing:
        print(out)
        fail(f"no axiom report for: {missing}")
    bad = {n: sorted(a for a in ax if a not in STANDARD and not a.startswith(HYP_PREFIX))
           for n, ax in found.items()}
    bad = {n: a for n, a in bad.items() if a}
    for n in names:
        print(f"  {n}: {sorted(found[n]) or 'none'}")
    if bad:
        fail(f"non-standard axioms: {bad}")
    print(f"axiom check: OK ({len(names)} declarations; only standard axioms / LoraRank.Hyp)")
    hyps = {}
    for m in re.finditer(r"HYPS (\S+): \[([^\]]*)\]", out):
        hyps[m.group(1)] = [h.strip() for h in m.group(2).split(",") if h.strip()]
    missing = [n for n in names if n not in hyps]
    if missing:
        fail(f"no hypothesis report for: {missing}")
    lines = [f"{n}: {', '.join(hyps[n]) or '(none)'}" for n in names]
    (ROOT / "scripts/hypothesis_report.txt").write_text("\n".join(lines) + "\n")
    print("hypotheses assumed (LoraRank.Hyp.* structures among the premises):")
    for n in names:
        if hyps[n]:
            print(f"  {n}: {', '.join(hyps[n])}")
    print(f"  ({sum(1 for n in names if not hyps[n])} of {len(names)} use no hypothesis)")


if __name__ == "__main__":
    main()
