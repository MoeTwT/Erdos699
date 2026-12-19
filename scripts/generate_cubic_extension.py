"""Generate row and cubic-gap hints. The Lean kernel checks all of them.

Run with python3 -I -B scripts/generate_cubic_extension.py to compare, or
add --write to regenerate. GNU factor is used only to propose witnesses.
"""
from pathlib import Path
from math import isqrt
import argparse
import runpy

base = Path(__file__).resolve().parents[1]
row = runpy.run_path(str(base / 'scripts/generate_cubic_rows.py'))['row']
batches = [(40,45), (46,47), (48,49), (50,50), (51,51), (52,52), (53,53),
           (54,54), (55,66)]


def cube_root(a):
    w = 1 << ((a.bit_length()+2)//3)
    while True:
        z = (2*w+a//(w*w))//3
        if z >= w:
            return w
        w = z


def fold(names, lemma):
    while len(names) > 1:
        names = [f'({lemma} {a[0]} {a[1]})' if len(a) == 2 else a[0]
                 for a in (names[i:i+2] for i in range(0,len(names),2))]
    return names[0]


def layer(h):
    H = 1 << h
    a = 1 + 2*((10**15//H+1)//2)
    bound = 1 + 2*((10**20//H+1)//2)
    b = min(bound, max(a, 2*(isqrt(isqrt(H))//3)+1))
    count = 0 if b == bound else (27*H-1)//(128*b**3)
    print(h, (b-a)//2, count, flush=True)
    out = []
    pieces = []
    for start in range(a, b, 128):
        end = min(b, start+128)
        entries = [row(h,u) for u in range(start,end,2)]
        name = f'rows{h}_{start}'
        out.append(f'\nprivate def {name} : List Row := [\n  '+',\n  '.join(entries)+']\n')
        out.append(f'private theorem {name}_ok : Strip {h} {start} {end} :=\n  strip {name} (by decide +kernel)\n')
        pieces.append(f'{name}_ok')
    if pieces:
        strip = fold(pieces, 'Strip.join')
    else:
        strip = '(by intro n j u _ ha hb; omega)'
    if count == 0:
        out.append(f'\ntheorem full{h} : Clear {h} (10^20) :=\n  finite_end (a := {a}) (b := {b}) {strip} (by decide +kernel)\n')
        return ''.join(out)
    pieces = []
    for start in range(1, count+1, 128):
        end = min(count+1, start+128)
        roots = []
        for f in range(start,end):
            A = 54*f*H*H
            w = cube_root(A)+1
            assert (w-1)**3 <= A < w**3 and 9*w*w <= b*b*(w**3-A)
            roots.append(str(w))
        name = f'gaps{h}_{start}'
        body = ',\n  '.join(', '.join(roots[i:i+6]) for i in range(0,len(roots),6))
        out.append(f'\nprivate def {name} : List ℕ := [\n  '+body+']\n')
        out.append(f'private theorem {name}_ok : Gap {h} {b} {start} {end} :=\n  certify {name} (by decide +kernel)\n')
        pieces.append(f'{name}_ok')
    gaps = fold(pieces, 'Gap.join')
    out.append(f'\ntheorem full{h} : Clear {h} 0 :=\n  combined (a := {a}) (b := {b}) (r := {count+1})\n    {strip}\n    {gaps}\n    (by decide +kernel)\n')
    return ''.join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    for first,last in batches:
        s = '''module

public import Erdos699.CubicGapSieve

/-!
# Row and cube interval certificates

Each record is checked against the general theorems of CubicGapSieve.
-/

@[expose] public section
namespace Erdos699I3.Sieve.Extended
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
'''
        s += ''.join(layer(h) for h in range(first,last+1))
        s += '\nend Erdos699I3.Sieve.Extended\n'
        path = base / 'Erdos699' / f'CubicExt{first}.lean'
        if args.write:
            path.write_text(s,encoding='utf-8')
        elif path.read_text(encoding='utf-8') != s:
            raise ValueError(f'Different certificate in {path.name}')


if __name__ == '__main__':
    main()
