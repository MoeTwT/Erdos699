"""Lower bound for a line-cover coefficient at a specified depth profile.

Example: python3 -I -B research/jet_cover/line_limit.py 2015 0.72 0.71 0.72 0.72
Use four distinct positions in prime order 2, 3, 5, 7. Decimals and fractions
are read exactly. This calculation tests the model in JetOptimum.lean. It cannot
declare that a placement is valid or that an exceptional row exists.
"""

import argparse
from fractions import Fraction
from pathlib import Path

PRICES = (3146, 2123, 1270, 1680, 1344, 569, 960, 800)
TOTAL = 6720


def bound(placement, depths):
    """Return a necessary lower bound on the normalized budget D / (200 k)."""
    if (
        len(placement) != 4
        or len(set(placement)) != 4
        or not set(placement) <= set("01234567")
    ):
        raise ValueError("use four distinct digits from 0 to 7, in prime order")
    if len(depths) != 4:
        raise ValueError("four depths are required")
    assigned = [Fraction(0)] * 8
    for digit, depth in zip(placement, depths, strict=True):
        if isinstance(depth, float):
            raise TypeError("use an exact fraction or a decimal string")
        value = Fraction(depth)
        if not 0 <= value <= 1:
            raise ValueError("depths must lie between zero and one")
        assigned[int(digit)] = value
    return sum(w * (1 - x) for w, x in zip(PRICES, assigned, strict=True)) / TOTAL


def check_inputs():
    """Check the small arithmetic interface against the two Lean optima."""
    text = (
        Path(__file__).resolve().parents[2] / "Erdos699" / "JetOptimum.lean"
    ).read_text()
    expected = "![" + ",".join(map(str, PRICES)) + "]"
    if expected not in text or f"≤ {TOTAL} * D" not in text:
        raise RuntimeError(
            "check the row prices and denominator against the Lean source"
        )
    profile = ("0.72", "0.71", "0.72", "0.72")
    for key, target in (
        ("2015", Fraction(68057, 67200)),
        ("1025", Fraction(68057, 67200)),
        ("5102", Fraction(679547, 672000)),
    ):
        if bound(key, profile) != target:
            raise RuntimeError(f"mismatched calibration for {key}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "placement", help="four distinct positions, including leading zeros"
    )
    parser.add_argument(
        "depths", nargs=4, metavar="DEPTH", help="exact decimals or fractions"
    )
    args = parser.parse_args()
    check_inputs()
    try:
        result = bound(args.placement, args.depths)
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    print(f"Line-model coefficient must be at least {result} ({float(result):.9f}).")
    if result > 1:
        print("Coefficient one is impossible in this model at these depths.")
    else:
        print("This lower bound is inconclusive about coefficient one.")
