import re, sys
from pathlib import Path
text = Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = 100
reports = re.findall(r"depends on axioms: \[(.*?)\]", text, re.S)
empty = re.findall(r"does not depend on any axioms", text)
if len(reports) + len(empty) != expected:
    raise SystemExit(f"Expected {expected} reports, found {len(reports)+len(empty)}")
for report in reports:
    bad = {a.strip() for a in report.split(",")} - allowed
    if bad:
        raise SystemExit(f"Nonstandard axioms: {bad}")
print("All expected theorem axiom reports passed.")
