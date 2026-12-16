"""Check the contents of a Lean axiom audit and the project's import coverage."""
import re
import sys
from pathlib import Path

ROOT = Path("LiebMasterReductionLean")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def check_sources():
    root = ROOT.with_suffix(".lean")
    paths = sorted(ROOT.rglob("*.lean"))
    modules = {".".join(path.with_suffix("").parts) for path in paths}
    imports = set(re.findall(r"^public import (\S+)$", root.read_text(), re.M))
    check(imports == modules, f"Import mismatch {sorted(modules ^ imports)}")
    forbidden = re.compile(r"\b(sorry|admit|axiom|native_decide|sorryAx|trustCompiler)\b")
    for path in [root, *paths, Path("Audit.lean")]:
        for lineno, line in enumerate(path.read_text().splitlines(), 1):
            check(not forbidden.search(line), f"Inspect {path} line {lineno}")
    print(f"Checked imports and source text for {len(modules)} modules plus root and audit")


def check_audit(log):
    targets = re.findall(r"^#print axioms (\S+)$", Path("Audit.lean").read_text(), re.M)
    check(targets and len(targets) == len(set(targets)), "Empty or duplicate audit targets")
    lines = log.read_text().splitlines()
    check(len(lines) == len(targets), f"Expected {len(targets)} reports, got {len(lines)}")
    used = set()
    for name, line in zip(targets, lines):
        if line == f"'{name}' does not depend on any axioms":
            continue
        match = re.fullmatch(rf"'{re.escape(name)}' depends on axioms: \[(.+)\]", line)
        check(match, f"Unexpected output for {name} in {line}")
        deps = set(match[1].split(", "))
        check(deps <= ALLOWED, f"Unexpected axiom for {name} in {line}")
        used.update(deps)
    print(f"Checked {len(targets)} reports. Axioms used {sorted(used)}")


if __name__ == "__main__":
    check_sources()
    check_audit(Path(sys.argv[1]))
