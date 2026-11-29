#!/usr/bin/env python3
"""Check the definition and all selected theorem signatures against the pinned source."""
import json
import re
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
revision = "f606af160664c5a10952e9a957b100a1cd45bbeb"
source = "FormalConjectures/Wikipedia/LeinsterGroup.lean"
upstream = subprocess.check_output(["git", "-C", sys.argv[1], "show", revision + ":" + source])


def verify(pattern, paths):
    def declaration(data):
        matches = re.findall(pattern, data, re.MULTILINE | re.DOTALL)
        if len(matches) != 1:
            raise SystemExit(f"Expected one declaration matching {pattern!r}")
        return matches[0]

    expected = declaration(upstream)
    for path in paths:
        if declaration((root / path).read_bytes()) != expected:
            raise SystemExit(f"Mismatch in {path}: {expected.splitlines()[0]!r}")
        print(f"Matched {expected.splitlines()[0].decode()} in {path}")


verify(rb"^def IsLeinster\b.*?(?=\n\n)", ["Challenge.lean", "LeinsterGroup/Defs.lean"])
config = json.loads((root / "comparator.json").read_text())
for name in config["theorem_names"]:
    local = name.split(".")[-1].encode()
    verify(rb"^theorem " + re.escape(local) + rb"\b.*? := by", ["Challenge.lean", "LeinsterGroup.lean"])
