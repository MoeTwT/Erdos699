"""Integer verifier for the finite part of research/IndexEight.md.

Run with Python 3.9 or newer. The output is independent of machine word size.
All bounds use integer arithmetic. A surviving pair raises an exception.
"""

from functools import cache
from itertools import combinations, permutations, product
from math import comb, prod


PRIMES = (2, 3, 5, 7)
TARGET_BITS = 40_000


@cache
def power(p, k, d):
    """Return the least p-power q with q**d >= 2**k."""
    lo, hi = -1, (k + d - 1) // d
    while hi - lo > 1:
        m = (lo + hi) // 2
        if pow(p, d * m).bit_length() > k:
            hi = m
        else:
            lo = m
    return p**hi


def classes(moduli, upper):
    """Enumerate least CRT representatives for all choices of positions."""
    modulus = prod(moduli)
    if modulus < 1 << upper:
        raise ArithmeticError("The CRT modulus does not cover this band")
    basis = [(modulus // q) * pow(modulus // q, -1, q) for q in moduli]
    for positions in product(range(8), repeat=len(moduli)):
        yield sum(t * b for t, b in zip(positions, basis)) % modulus


def four_prime_band(lower, upper):
    rows = set()
    for hs in product(range(5), repeat=4):
        if sum(hs) != 4:
            continue
        moduli = [power(p, h * upper, 4) for p, h in zip(PRIMES, hs) if h]
        for n in classes(moduli, upper):
            if lower < n.bit_length() <= upper:
                rows.add(n)
    return rows


def two_prime_band(lower, upper):
    # The two largest powers cover one of the splits (4,4) or (5,3).
    small = {p: power(p, upper, 16) for p in PRIMES}
    pairs = [(p, q, 4) for p, q in combinations(PRIMES, 2)]
    pairs += [(p, q, 5) for p, q in permutations(PRIMES, 2)]
    candidates = 0
    rows = set()
    for p, q, h in pairs:
        moduli = (power(p, h * upper, 8), power(q, (8 - h) * upper, 8))
        rest = [small[r] for r in PRIMES if r != p and r != q]
        for n in classes(moduli, upper):
            if lower < n.bit_length() <= upper:
                candidates += 1
                if any(n % t < 8 for t in rest):
                    rows.add(n)
    return rows, candidates


def check(n):
    """Return the number of columns checked after the triangular estimate."""
    v = comb(n, 8)
    for p in PRIMES:
        while v % p == 0:
            v //= p
    if (v**8 << 30) > n**45:
        return 0
    for j in range(9, n // 2 + 1):
        if comb(j, 8) % v == 0:
            raise ArithmeticError(f"Unresolved row n={n}, column j={j}")
    return n // 2 - 8


def main():
    rows = columns = largest = 0
    bands = candidates = screened = 0
    lower = 0
    while lower < TARGET_BITS:
        if lower == 0:
            upper = 18
            current = range(18, 1 << upper)
        elif lower < 45:
            upper = (19 * lower - 72) // 14
            current = four_prime_band(lower, upper)
        else:
            upper = (19 * lower - 72) // 17
            current, count = two_prime_band(lower, upper)
            bands += 1
            candidates += count
            screened += len(current)
        if upper <= lower:
            raise ArithmeticError("Empty band")
        for n in current:
            tested = check(n)
            if tested:
                rows += 1
                largest = max(largest, n)
                columns += tested
        lower = upper
    print(f"Verified 18 <= n < 2^{lower}")
    print(f"Two-prime bands {bands}, candidates {candidates}, screened rows {screened}")
    print(f"Triangle survivors {rows}, largest row {largest}, columns tested {columns}")


if __name__ == "__main__":
    main()
