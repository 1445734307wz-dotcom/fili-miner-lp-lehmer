"""Check the project's sources with Lean, without using project oleans.
Run 'lake env python verification/verify.py' from a checkout after installing Mathlib.
"""
from pathlib import Path
import sys, re, subprocess, hashlib, os
ROOT = Path(__file__).resolve().parents[1]
MODULES = [
    "LpLehmer/Arithmetic/Foundation.lean",
    "LpLehmer/Geometry/Slits.lean",
    "LpLehmer/Geometry/Proper.lean",
    "LpLehmer/Euclidean/Basic.lean",
    "LpLehmer/Geometry/Factor.lean",
    "LpLehmer/Geometry/ProductDisk.lean",
    "LpLehmer/Geometry/StarDisk.lean",
    "LpLehmer/Arithmetic/Mobius.lean",
    "LpLehmer/Arithmetic/Outer.lean",
    "LpLehmer/Arithmetic/Bridge.lean",
    "LpLehmer/Euclidean/Result.lean",
    "LpLehmer/Euclidean/Sharp.lean",
    "LpLehmer/Euclidean/Statement.lean",
    "LpLehmer/LocalFields/Finite.lean",
    "LpLehmer/LocalFields/Count.lean",
    "LpLehmer/LocalFields/Dimension.lean",
    "LpLehmer/Measure/Haar.lean",
    "LpLehmer/Measure/Space.lean",
    "LpLehmer/Measure/Integral.lean",
    "LpLehmer/LocalFields/Completion.lean",
    "LpLehmer/Places/Places.lean",
    "LpLehmer/Places/Topology.lean",
    "LpLehmer/Measure/Regular.lean",
    "LpLehmer/Measure/Unique.lean",
    "LpLehmer/Measure/Theorem.lean",
    "LpLehmer/Places/Normalization.lean",
    "LpLehmer/Places/Ostrowski.lean",
    "LpLehmer/Measure/Final.lean",
    "LpLehmer.lean",
]
CHECK = set("AV.sharp_Lp AV.fili_miner_Lp AV.sharp_L2 AV.full_statement AV.representation AV.exists_unique_AV AV.complex_bridge AV.finite_completion_degree AV.arch_completion_degree AV.cylinder_mass AV.integral_places AV.normalized_iff AV.unique_representative AV.invariant AV.regular StatementAudit.all_algebraic".split())
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def require(ok, msg):
    if not ok:
        raise SystemExit(msg)

def main():
    source = ["import Mathlib\n"]
    sums = []
    for name in MODULES:
        s = (ROOT / name).read_text(encoding="utf8")
        forbidden = re.findall(r"\b(?:axiom|sorry|admit|sorryAx|unsafe|native_decide|implemented_by|extern|run_tac|run_elab|elab|opaque|initialize|macro_rules|syntax|setEnv|addDecl)\b", s)
        require(not forbidden, f"Forbidden tokens in {name}: {forbidden}")
        sums.append(hashlib.sha256(s.encode("utf8")).hexdigest() + "  " + name)
        # Preserve the scope of opens, variables and local options in each file.
        source += ["\nsection\n", re.sub(r"^import .+$", "", s, flags=re.M),
                   "\n", "end\n" if "noncomputable section" in s else "", "end\n"]
    source += ["\n", *["#print axioms " + n + "\n" for n in sorted(CHECK)]]
    lean = os.getenv("LEAN_EXE", "lean")
    version = subprocess.check_output([lean, "--version"], encoding="utf8").strip()
    print(version, flush=True)
    print(f"Checking {len(MODULES)} modules together under import Mathlib", flush=True)
    p = subprocess.run([lean,"-j3","--stdin"], input="".join(source), encoding="utf8",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(p.returncode == 0, p.stdout)
    require("sorryAx" not in p.stdout and "declaration uses" not in p.stdout, "Placeholder found")
    found = {}
    for n, line in re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", p.stdout):
        deps = {a.strip() for a in line.split(",") if a.strip()}
        require(deps <= ALLOWED, f"{n} unexpected axioms {deps-ALLOWED}")
        found[n] = ", ".join(sorted(deps))
    require(CHECK <= set(found), f"Missing queries {CHECK-set(found)}")
    print("Lean exit 0. Checked target declarations and transitive axiom dependencies.")
    print("\n".join(n + "  [" + found[n] + "]" for n in sorted(CHECK)))
    print("\nSHA-256 (UTF-8, LF line endings)")
    print("\n".join(sums))
if __name__ == "__main__":
    main()
