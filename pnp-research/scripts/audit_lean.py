"""Build the pinned project and check the axiom reports requested in Audit.lean."""

import argparse
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path


PROJECT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check_reports(audit, transcript):
    names = re.findall(r"^\s*#print\s+axioms\s+([^\s]+)\s*$", audit, re.MULTILINE)
    if not names or len(set(names)) != len(names):
        raise ValueError("Audit.lean must list at least one declaration and list each once")

    entries = Counter()
    axioms = set()
    record = re.compile(
        r"'([^'\s]+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])"
    )
    position = 0
    transcript = transcript.strip()
    while position < len(transcript):
        match = record.match(transcript, position)
        if match is None:
            raise ValueError(f"unrecognized audit output: {transcript[position:position+150]}")
        name, dependencies = match.groups()
        entries[name] += 1
        if dependencies:
            used = {dep.strip() for dep in dependencies.split(",")}
            unexpected = used - ALLOWED_AXIOMS
            if unexpected:
                raise ValueError(f"{name} uses unapproved axioms: {sorted(unexpected)}")
            axioms.update(used)
        position = match.end()
        while position < len(transcript) and transcript[position].isspace():
            position += 1

    expected = Counter(names)
    if expected != entries:
        raise ValueError(f"missing {list((expected - entries).elements())}, "
                         f"extra {list((entries - expected).elements())}")
    return len(names), sorted(axioms)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--recorded", action="store_true",
                        help="check proof-audit.txt without running Lean")
    args = parser.parse_args()
    if args.recorded:
        transcript = (PROJECT / "proof-audit.txt").read_text()
        mode = "Archived transcript only (Lean was not run)"
    else:
        pin = (PROJECT / "lean-toolchain").read_text().strip()
        version = subprocess.check_output(["lake", "env", "lean", "--version"],
                                          cwd=PROJECT, text=True).strip()
        if f"(version {pin.split(':v')[-1]}," not in version:
            raise ValueError(f"expected {pin}, found {version}")
        print(version, flush=True)
        subprocess.run(["lake", "build"], cwd=PROJECT, check=True)
        transcript = subprocess.check_output(["lake", "env", "lean", "Audit.lean"],
                                             cwd=PROJECT, text=True)
        mode = "Live build and axiom audit"
    count, axioms = check_reports((PROJECT / "Audit.lean").read_text(), transcript)
    print(f"{mode}. Checked {count} listed declarations. Axioms: {', '.join(axioms) or 'none'}.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        if error.output:
            print(error.output, file=sys.stderr)
        sys.exit(str(error))
    except (OSError, ValueError) as error:
        sys.exit(str(error))
