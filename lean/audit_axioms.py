from __future__ import annotations

import argparse
import re
from pathlib import Path

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})


def audit_axioms(audit_source: str, compiler_log: str) -> set[str]:
    expected = set(re.findall(r"^#print axioms ([\w.']+)\s*$", audit_source, re.MULTILINE))
    if not expected:
        raise ValueError("No declarations listed for axiom audit")
    checked = set()
    records = re.finditer(r"^'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]", compiler_log, re.MULTILINE)
    for record in records:
        declaration, raw_axioms = record.groups()
        axioms = {entry.strip() for entry in raw_axioms.split(",") if entry.strip()}
        unexpected = axioms - ALLOWED_AXIOMS
        if unexpected:
            raise ValueError(f"{declaration}: disallowed axioms {sorted(unexpected)}")
        checked.add(declaration)
    checked.update(re.findall(r"^'([^'\n]+)' does not depend on any axioms$", compiler_log, re.MULTILINE))
    if checked != expected:
        raise ValueError(f"Audit coverage mismatch: missing={sorted(expected-checked)}, unexpected={sorted(checked-expected)}")
    return checked


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("audit_source", type=Path)
    parser.add_argument("compiler_log", type=Path)
    arguments = parser.parse_args()
    declarations = audit_axioms(arguments.audit_source.read_text(), arguments.compiler_log.read_text())
    print(f"Allowed axioms verified for {len(declarations)} listed declarations; source correspondence is a separate review.")


if __name__ == "__main__":
    main()
