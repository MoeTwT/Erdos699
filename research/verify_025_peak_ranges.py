"""Check the arithmetic and interpolation tests at the two new profiles.

Run from the root with python3 research/verify_025_peak_ranges.py.
These are tests on abstract vectors. They assert neither the existence
of an integer row nor the existence of an interpolating polynomial.

The prime order is 2, 3, 5, 7. The new (3, 5) inequality in the tall
range requires min(b,706896) + min(c,714196) < 1420610. Its left side
is 1420196 at LEFT and 1420496 at RIGHT. At the two older profiles it
was 1420774 and 1420753, respectively. Both older values even violate
the weaker bound 1420627 available for every failing row.

In CASES the integer after the orders is the first degree ruled out
by the genus estimate alone. Each list follows the 36 grid points in
increasing order of i+j, then increasing i. For LEFT and 5102 the
row sums are (280,294,280,1000,1000,280,1000,1000). Thus each row has
the required mass at scale 1000. Here W=5134 and Q=979772. Put d=111+u
in (2000*d+2-W)^2 - Q*(4*(d-1)*(d-2)+36). Its coefficients in ascending
order are (6592512,9191728,80912), so it is positive for all u >= 0.
The genus inequality therefore bounds a selected overweight factor
by degree 110, with no restriction on the degree of the product.
"""

import re
from pathlib import Path

from verify_025_dimension import (
    ORDERS, SCALE, WEIGHTS, check_conics, check_dimension, check_interpolation,
    check_large_degrees, check_prices, check_rows, degree_66_witness,
    projected_cuts, require, violations,
)

LEFT = (720000, 706000, 720000, 720000)
RIGHT = (720000, 709300, 713600, 720000)
CASES = [
    (LEFT, ("2015", "1025"), 160, (
        294, 140, 140, 88, 104, 88, 244, 256, 256, 244,
        184, 212, 208, 212, 184, 0, 63, 77, 77, 63, 0,
        46, 134, 207, 226, 207, 134, 46, 4, 91, 164, 241, 241, 164, 91, 4,
    )),
    (LEFT, ("5102",), 111, (
        280, 147, 147, 89, 102, 89, 246, 254, 254, 246,
        184, 212, 208, 212, 184, 0, 62, 78, 78, 62, 0,
        48, 133, 207, 224, 207, 133, 48, 6, 90, 164, 240, 240, 164, 90, 6,
    )),
    (RIGHT, ("2015",), 253, (
        291, 144, 144, 89, 102, 89, 245, 255, 255, 245,
        186, 211, 206, 211, 186, 0, 65, 75, 75, 65, 0,
        44, 134, 210, 224, 210, 134, 44, 1, 89, 165, 245, 245, 165, 89, 1,
    )),
    (RIGHT, ("5102",), 209, (
        287, 146, 146, 89, 102, 89, 245, 255, 255, 245,
        187, 210, 206, 210, 187, 0, 64, 76, 76, 64, 0,
        45, 134, 209, 224, 209, 134, 45, 1, 89, 165, 245, 245, 165, 89, 1,
    )),
    (RIGHT, ("1025",), 191, (
        291, 140, 140, 91, 105, 91, 245, 255, 255, 245,
        186, 211, 206, 211, 186, 0, 65, 75, 75, 65, 0,
        46, 134, 208, 224, 208, 134, 46, 1, 90, 165, 244, 244, 165, 90, 1,
    )),
]


def check_ranges(profile):
    # The thresholds in EightPeakRange* retain the arithmetic rounding
    # terms of 317 and 455 in the two corresponding interpolation bounds.
    first = {5: 33, 1: 77, 0: 91, 2: 58}
    second = {5: 55, 1: 116, 0: 110, 2: 101}
    for order in ORDERS:
        levels = dict(zip(map(int, order), profile, strict=True))
        w = sum(first[t] * x for t, x in levels.items())
        v = sum(second[t] * x for t, x in levels.items())
        require(w >= 182999683 and v >= 265999545, ("two forms", order, w, v))
        print(order, "weighted lower estimates", w, v)


def check_extra(src, profile):
    path = src / "EightPeakTable.lean"
    table = path.read_text().split("def added : List Row := [", 1)[1].split("]", 1)[0]
    rows = re.findall(r"⟨⟨([01,]+)⟩,\s*⟨([0-9,]+)⟩, (\d+)⟩", table)
    require(len(rows) == 59, ("additional rows", len(rows)))
    for weights, caps, bound in rows:
        w = tuple(map(int, weights.split(",")))
        c = tuple(map(int, caps.split(",")))
        value = sum(z * min(x, a) for z, x, a in zip(w, profile, c, strict=True))
        require(value < int(bound), ("additional row", c, bound, value))
    print("Additional truncated upper estimates checked", len(rows))


def check(src, extra):
    check_conics(degree_66_witness(src))
    cuts = projected_cuts(src)
    for profile in (LEFT, RIGHT):
        print("Checking", profile)
        bad = violations(cuts, profile)
        require(not bad, ("projected cuts", profile, bad))
        check_rows([src / "EightOrdTwoTable.lean", src / "EightOrdThreeTable.lean"], profile)
        check_extra(extra, profile)
        check_prices(src, profile)
        check_interpolation(src, profile)
        check_ranges(profile)
        covered = set()
        for x, orders, start, weights in CASES:
            if x != profile:
                continue
            covered.update(orders)
            # An irreducible conic is smooth, so its mass can grow by at
            # most the sum of the positive changes at the 36 points.
            # check_conics verifies the original maximum of 1842.
            increase = sum(max(0, a - b) for a, b in zip(weights, WEIGHTS, strict=True))
            require(1842 + increase <= 2 * SCALE, ("conic transfer", orders))
            print("Orders", orders, "conic mass at most", 1842 + increase)
            check_dimension(x, orders, weights)
            check_large_degrees(weights, start)
        require(covered == set(ORDERS), ("missing orders", profile, covered))


if __name__ == "__main__":
    source = Path("Erdos699")
    check(source, source)
