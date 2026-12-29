#!/usr/bin/env python3
"""Check the 118 covers and their six extensions using only the standard library.

Usage: python3 -B generate_line_cover_118.py [diagnostic.log]
Without a log, run verify_025_quartic.py in memory. Supplying its log skips
the enumeration. Both forms check the committed Lean files without modifying them.
The generated declarations check the actual incidences in Lean. No claim
of exhaustiveness is encoded or needed for the given-support exclusion.
"""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path
import sys

HERE = Path(__file__).resolve().parent


def read_log():
    if len(sys.argv) == 2:
        return Path(sys.argv[1]).read_text(encoding="utf-8")
    if len(sys.argv) != 1:
        raise SystemExit(__doc__)
    output = StringIO()
    with redirect_stdout(output):
        run_path(str(HERE / "verify_025_quartic.py"), run_name="__main__")
    return output.getvalue()


def reflect(p):
    t, s = divmod(p, 10)
    return 10*t + t-s


def certificates(text):
    for line in text.splitlines():
        if not line.startswith("00 ") or line.count(" / ") != 2:
            continue
        left, mid, right = line.split(" / ")
        points = tuple(int(p) for p in left.split())
        lines = tuple(int(l) for l in right.split())
        m = int(mid)
        assert len(points) == len(set(points)) == 17
        assert 10 in points and 11 not in points and len(lines) == 5*m and m in (1, 2)
        yield points, m, lines
        yield (tuple(sorted(map(reflect, points))), m,
               tuple(100*reflect(l//100) + reflect(l%100) for l in lines))


HEADER = """module

public import Erdos699.EightLineCover
import Mathlib.Data.List.Nodup

/-!
# Line covers for 118 specified supports

Each row encodes 17 points, a multiplicity and a list of lines. The two
decimal digits ts denote the grid point (t,s), and tsuv denotes the line
joining (t,s) to (u,v), with implicit leading zeros. The kernel checks all
118 covers, including both orientations of each of the 59 representatives.

Only containment in one of the listed supports is required. This file does
not claim that the supports exhaust a placement or all 17-mark cases.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.LineCover

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

structure Certificate where
  points : List (ℕ × ℕ)
  mult : ℕ
  lines : List Line

def Certificate.check (c : Certificate) : Bool :=
  decide (0 < c.mult) && decide (c.lines.length ≤ 5*c.mult) &&
  c.lines.all (fun l => decide (valid l)) &&
  c.points.all (fun p => decide (c.mult ≤ c.lines.countP (hit p.1 p.2)))

theorem Certificate.impossible {c : Certificate} (h : c.check = true) {n j : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hc : ∀ t : ℕ, t < 8 → ∀ s ∈ marks n j t, (t,s) ∈ c.points) : False := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact LineCover.impossible hij hj hbad h.1.1.1 h.1.1.2 h.1.2
    (fun t ht s hs => h.2 (t,s) (hc t ht s hs))

def pt (p : ℕ) : ℕ × ℕ := (p/10, p%10)

def entry (S : List ℕ) (m : ℕ) (L : List ℕ) : Certificate :=
  ⟨S.map pt, m, L.map (fun l => (pt (l/100), pt (l%100)))⟩

def given : List Certificate := [
"""

FOOTER = """]

/-- The explicitly supplied supports, with their points in row order. -/
def givenSupports : List (List (ℕ × ℕ)) := given.map Certificate.points

private theorem checked : given.all Certificate.check = true := by decide +kernel

theorem given_length : givenSupports.length = 118 := by decide +kernel

private def pointMask (S : List (ℕ × ℕ)) : ℕ :=
  (S.map (fun p => 2^(8*p.1+p.2))).sum

theorem given_distinct : givenSupports.Nodup := by
  apply List.Nodup.of_map pointMask
  decide +kernel

theorem given_size {S : List (ℕ × ℕ)} (hs : S ∈ givenSupports) :
    S.length = 17 ∧ S.Nodup := by
  have h : givenSupports.all (fun T => decide (T.length = 17 ∧ T.Nodup)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h S hs)

/-- This only excludes the supplied supports and their subsets, for all n and j. -/
theorem given_impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {S : List (ℕ × ℕ)} (hs : S ∈ givenSupports)
    (hc : ∀ t : ℕ, t < 8 → ∀ s ∈ marks n j t, (t,s) ∈ S) : False := by
  obtain ⟨c,hc',rfl⟩ := List.mem_map.mp hs
  exact Certificate.impossible (List.all_eq_true.mp checked c hc') hij hj hbad hc

theorem given_prime {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    {S : List (ℕ × ℕ)} (hs : S ∈ givenSupports)
    (hc : ∀ t : ℕ, t < 8 → ∀ s ∈ marks n j t, (t,s) ∈ S) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra hbad
  exact given_impossible hij hj hbad hs hc

end Erdos699.Peaks.Eight.LineCover
"""


def lean_list(xs):
    return "[" + ",".join(map(str, xs)) + "]"


def check_extensions(cases):
    """Combine every set having the same marks on the four free rows."""
    tools = run_path(str(HERE / "verify_025_quartic.py"))
    groups = {}
    for points, _, _ in cases:
        key = tuple(i for i in points if i // 10 in (3, 4, 6, 7))
        assert len(key) == 13
        groups.setdefault(key, set()).update(points)
    assert len(groups) == 112
    entries = []
    for tags in sorted(tuple(sorted(s)) for s in groups.values() if len(s) > 17):
        points = tuple(divmod(i, 10) for i in tags)
        for m in (1, 2):
            cover = tools["certificate"](points, m)
            if cover is not None:
                break
        else:
            raise AssertionError(("No cover for union", tags))
        tools["check_cover"](points, m, cover)
        lines = [int(tools["code"](a) + tools["code"](b)) for a, b in cover]
        entries.append(f"  entry {lean_list(tags)} {m} {lean_list(lines)}")
    assert len(entries) == 6
    target = HERE.parent / "Erdos699" / "Eight025Extensions.lean"
    source = target.read_text(encoding="utf-8")
    actual = source.split("def extended : List Certificate := [\n", 1)[1].split("]\n\n", 1)[0]
    if actual != ",\n".join(entries):
        raise ValueError("The six covers for unions do not match")
    print("Verified the six 18-point unions in Eight025Extensions.lean.")


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions to verify every certificate.")
    cases = sorted(certificates(read_log()))
    assert len(cases) == len(set(p for p, _, _ in cases)) == 118
    assert sum(m == 1 for _, m, _ in cases) == 100
    entries = [f"  entry {lean_list(points)} {m} {lean_list(lines)}"
               for points, m, lines in cases]
    text = HEADER + ",\n".join(entries) + FOOTER
    target = HERE.parent / "Erdos699" / "EightLineCover118.lean"
    if target.read_text(encoding="utf-8") != text:
        raise ValueError("The generated list or its Lean wrapper has changed")
    print("All 118 certificates reproduce EightLineCover118.lean.")
    check_extensions(cases)


if __name__ == "__main__":
    main()
