"""Generate candidate witnesses only. Lean verifies every condition, including primality."""
from collections import Counter
from functools import cache
from pathlib import Path
from math import prod
import subprocess
import argparse

@cache
def factors(m):
    parts = subprocess.check_output(['factor', str(m)], text=True).split()[1:]
    return Counter(map(int, parts))

@cache
def pc(p):
    if p <= 4096**2:
        return f'.s {p}'
    f = factors(p-1)
    a = next(t for t in range(2, p)
             if pow(t, p-1, p) == 1 and all(pow(t, (p-1)//q, p) != 1 for q in f))
    sub = ','.join(f'({pc(q)},{k})' for q, k in f.items())
    return f'.l {p} {a} [{sub}]'

def cost(p):
    return 1 if p < 4097**2 else 3 + p.bit_length() / 8 + len(pc(p))/20

def row(h,u):
    n = 2**h*u
    a = sorted(((p**k,p,k) for p,k in factors(n-1).items()), reverse=True)
    b = sorted(((p**k,p,k) for p,k in factors((n-2)//2).items()), reverse=True)
    r = []
    for q,p,k in a:
        if q**6*27*u*u >= 4*n**4:
            r.append((cost(p), f'.f ({pc(p)}) {k}'))
    for q,p,k in b:
        if q*q >= n*(1 if u>3 else 2):
            r.append((cost(p), f'.s ({pc(p)}) {k}'))
    steps = []
    m = u
    v = 1
    for q,p,k in a:
        v += cost(p)
        steps.append(f'({pc(p)},{k},{pow(m,-1,q)})')
        m *= q
        if 3*n < 4*m:
            break
    assert 3*n < 4*m
    r.append((v + (1 << len(steps)) / 3, '.t [' + ','.join(steps) + ']'))
    return min(r)[1]

def header():
    return '''module

public import Erdos699.CubicSieve

/-!
# Kernel-checked certificates for cubic rows

The entries below are untrusted inputs to the theorems in CubicSieve.
-/

@[expose] public section
namespace Erdos699I3.Sieve
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
'''

def level(h,R,part=64):
    u = 1
    data=[]
    while 127*u**3 < 27*2**h and (not R or u*2**h <= R):
        data.append(row(h,u))
        u+=2
    out = []
    theorems = []
    for idx in range(0,len(data),part):
        x = 1+2*idx
        entries = data[idx:idx+part]
        z = x+2*len(entries)
        name = f'chunk{h}_{x}'
        out.append(f'\nprivate def {name} : List Row := [\n  '+',\n  '.join(entries)+']\n')
        out.append(f'private theorem {name}_ok : Strip {h} {x} {z} :=\n  strip {name} (by decide +kernel)\n')
        theorems.append(f'{name}_ok')
    if not theorems:
        raise RuntimeError(f'Empty level {h}')
    while len(theorems) > 1:
        theorems = [f'(Strip.join {a[0]} {a[1]})' if len(a)==2 else a[0]
                    for a in (theorems[i:i+2] for i in range(0,len(theorems),2))]
    out.append(f'\ntheorem done{h} : Clear {h} {R} :=\n  finish {theorems[0]} (by decide +kernel)\n')
    return ''.join(out)

# Each file depends only on CubicSieve. The last block also uses a row bound.
BATCHES = [(18, 25, 0), (26, 33, 0), (34, 36, 0), (37, 38, 0),
           (39, 39, 0), (40, 49, 10**15)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true",
                        help="replace the certificate sources instead of comparing them")
    args = parser.parse_args()
    folder = Path(__file__).resolve().parents[1] / "Erdos699"
    for first, last, limit in BATCHES:
        src = header() + "".join(level(h, limit) for h in range(first, last+1))
        src += "\nend Erdos699I3.Sieve\n"
        file = folder / f"CubicRows{first}.lean"
        if args.write:
            file.write_text(src, encoding="utf-8")
        elif file.read_text(encoding="utf-8") != src:
            raise ValueError(f"Different certificate in {file.name}")
        print(f"{file.name}: {src.count(chr(10) + '  .')} row certificates", flush=True)


if __name__ == "__main__":
    main()
