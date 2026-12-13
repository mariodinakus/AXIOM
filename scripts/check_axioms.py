"""Verify the exact set of names printed by the Lean dependency audit."""
from collections import Counter
from pathlib import Path
import re
import sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = 149
audit = Path(__file__).resolve().parents[1] / "Axiom" / "Audit.lean"
names = re.findall(r"^#print axioms\s+(\S+)\s*$", audit.read_text(), re.M)
if len(names) != expected or len(set(names)) != expected:
    raise SystemExit(f"Expected {expected} unique targets in {audit.name}.")
reports = re.findall(
    r"'([^'\n]+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
    Path(sys.argv[1]).read_text(),
)
actual = Counter(name for name, _ in reports)
wanted = Counter(names)
if actual != wanted:
    raise SystemExit(f"Missing {wanted-actual}, unexpected or duplicate {actual-wanted}")
for name, deps in reports:
    bad = {a.strip() for a in deps.split(",") if a.strip()} - allowed
    if bad:
        raise SystemExit(f"{name} uses nonstandard axioms: {bad}")
print(f"Verified the names and dependencies of {expected} distinct theorem targets.")
