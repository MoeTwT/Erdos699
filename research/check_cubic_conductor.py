#!/usr/bin/env python3
"""Scan the 50 Cremona allcurves files in order of conductor.

Run with CPython 3.10+ and the standard library:
  python3 check_cubic_conductor.py /tmp/cremona-allcurves --download
Omit --download to repeat the scan without network access. The first run
uses about 119 MB of disk space. This verifies a property of that release,
not the completeness of the modular-symbol computation producing the list.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen

REVISION = "6fedd3ab463a70e52061ebc0b04832ad19fd2e01"
BASE = f"https://raw.githubusercontent.com/JohnCremona/ecdata/{REVISION}/allcurves"
DIGEST = "53f87e199e071f5427bd6493a77858ce9336495ce40b6265e16b3b705f81e468"


def valuation2(n):
    if not n:
        raise ValueError("valuation of zero")
    return (n & -n).bit_length() - 1


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--download", action="store_true",
                        help="fetch missing files from the pinned ecdata release")
    args = parser.parse_args()
    args.directory.mkdir(exist_ok=True, parents=True)
    digest = sha256()
    curves = classes = near = 0
    largest = -1
    labels = []
    for start in range(0, 500000, 10000):
        path = args.directory / f"allcurves.{start:05}-{start + 9999:05}"
        if not path.exists() and args.download:
            with urlopen(f"{BASE}/{path.name}", timeout=90) as resp:
                data = resp.read()
            path.write_bytes(data)
        data = path.read_bytes()
        digest.update(data)
        seen = set()
        for line in data.splitlines():
            level, letter, num, coeff, _, _ = line.split()
            if not start <= int(level) < start + 10000:
                raise ValueError(f"conductor outside range in {path.name}")
            seen.add((level, letter))
            curves += 1
            a1, a2, a3, a4, a6 = map(int, coeff[1:-1].split(b","))
            b2 = a1*a1 + 4*a2
            b4 = a1*a3 + 2*a4
            b6 = a3*a3 + 4*a6
            c4 = b2*b2 - 24*b4
            c6 = -b2**3 + 36*b2*b4 - 216*b6
            if not 0 < (1 << 19)*c6**2 < c4**3:
                continue
            near += 1
            delta, remainder = divmod(c4**3 - c6**2, 1728)
            if remainder or delta <= 0:
                raise ValueError(f"invalid discriminant for {line!r}")
            pole = max(0, valuation2(delta) - 3*valuation2(c4))
            if pole > largest:
                largest, labels = pole, []
            if pole == largest:
                labels.append((level + letter + num).decode("ascii"))
        classes += len(seen)
    if digest.hexdigest() != DIGEST or (curves, classes) != (3064705, 2164260):
        raise ValueError("dataset differs from the pinned release")
    print(f"SHA-256 {digest.hexdigest()}")
    print(f"curves {curves}  isogeny classes {classes}  near 1728 {near}")
    print(f"maximum pole order {largest}  labels {' '.join(labels)}")
    if largest != 48 or labels != ["182790g1", "182790m2"]:
        raise ValueError("unexpected extremal curves")


if __name__ == "__main__":
    main()
