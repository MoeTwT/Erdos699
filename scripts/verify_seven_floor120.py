#!/usr/bin/env python3
"""Check the 120 lower bound and its new 2/5 and 3/5 certificates.

Run python3 -I -B scripts/verify_seven_floor120.py Erdos699.
"""
from ast import literal_eval
from pathlib import Path
from runpy import run_path
import re
import sys


def verify(root):
    def helper(name):
        return run_path(str(Path(__file__).with_name(f"verify_seven_{name}.py")))

    def source(name):
        raw = (root / f"Seven{name}.lean").read_text(encoding="utf-8")
        return re.sub(r"/-.*?-/|--[^\n]*", "", raw, flags=re.S)

    tight, ratio, jet = (helper(name) for name in ("tight_pair", "ratio", "jet_caps58"))
    require, match = ratio["require"], ratio["match"]
    text = source("Floor120")
    jets = jet["rows"](source("JetCaps58"))
    derived = {}
    count = 0
    for ident, encoded in re.findall(
            r"private def pairAt(\d+) : TightPair\.Row :=\s*⟨([⟨⟩,*^\s\d]+)⟩", text):
        row = tuple(map(tight["number"], re.findall(r"(?:\d+\*)?\d+(?:\^\d+)?", encoded)))
        require(len(row) == 24, "Bad pair length")
        caps = tight["numeric"](row)
        require(caps.get(5) == int(ident) and set(caps) in ({2,5}, {3,5}), "Pair name or primes")
        require(ident not in derived, "Repeated pair")
        if row[-1] != 1:
            a, b = match(rf"checked hn pairAt{ident}\s+(\[[\d, ]+\])\s+(\[[\d, ]+\])", text)
            count += ratio["verify_floor_ratio"](literal_eval(a), literal_eval(b),
                                                row[13:16], row[-2], row[-1])
        else:
            require(f"pairAt{ident}.ok := by decide +kernel" in text, "Expected a plain pair")
        derived[ident] = caps
    require(len(derived) == 13, "Unexpected number of new pairs")
    other = {}
    for label, theorem in (("Ratio012", "ratio012a"), ("Ratio012", "ratio012b"),
                           ("RatioFive", "ratio53c"), ("Caps", "cap19")):
        claim = source(label).split(f"theorem {theorem} ", 1)[1].split(":=", 1)[0]
        other[theorem] = {int(p):int(u) for p, u in re.findall(
            r"Peaks\.Ten\.level n 7 (\d+) ≤ (\d+)", claim)}
        require(len(other[theorem]) == 2, f"Missing pair in {theorem}")
    proof = text.split("split120 ub uc hw", 1)[1].split("end Erdos699.Seven", 1)[0]
    calls = re.findall(r"\(row58 hn (\d+) \(by decide\)\)|\((ratio012[ab]|ratio53c|cap19) hn\)|"
                       r"\(use(\d+) hn\)|\(pairAt(\d+)\.bound hn pairAt\4_ok\)", proof)
    edges = []
    for ix, label, ratio_id, basic_id in calls:
        if ix:
            p, a, q, b = jet["edge"](jets[int(ix)])
            edges.append({p:a, q:b})
        elif label:
            edges.append(other[label])
        else:
            edges.append(derived[ratio_id or basic_id])
    require(len(edges) == 27 and all(v in edges for v in derived.values()), "Incomplete split")
    statement = text.split("private theorem split120", 1)[1].split(":= by", 1)[0]
    levels = {"a":2, "b":3, "c":5}
    stated = [{levels[p]:int(x), levels[q]:int(y)} for p,x,q,y in re.findall(
        r"\(([abc]) ≤ (\d+) ∨ ([abc]) ≤ (\d+)\)", statement)]
    require(stated == edges, "The pair order differs from the proof")
    body = " ".join(text.split("theorem lower120Tight", 1)[1].split(":=", 1)[0].split())
    require("2^524288 ≤ n" in body and "Ten.level n 7 3 ≤ 2400" in body and
            "Ten.level n 7 5 ≤ 2400" in body and
            "364776 ≤ 72 * Ten.level n 7 2 + 64 * Ten.level n 7 3 + 75 * Ten.level n 7 5" in body
            and body.endswith("1534 ≤ Ten.level n 7 2"), "Incorrect lower bound statement")
    # Under a <= 1533, maximize each positive component at every possible c.
    high = 0
    for c in range(2401):
        a,b = 1533,2400
        for edge in edges:
            if c > edge[5]:
                a,b = min(a,edge.get(2,a)), min(b,edge.get(3,b))
        high = max(high, 72*a + 64*b + 75*c)
    require(high < 364776, "The weighted comparison is insufficient")
    print(f"Verified {len(derived)} new pairs, {count} floor intervals and {len(edges)} splits.")
    print(f"Maximum below level 1534 is {high} < 364776.")


if __name__ == "__main__":
    verify(Path(sys.argv[1]) if len(sys.argv) > 1 else Path("Erdos699"))
