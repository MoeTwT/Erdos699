module

public import Erdos699.SevenPrimeMass

/-!
# Rational frequencies and cutoffs for the common-divisor estimates

The frequency a/b carries multiplicity w. A cutoff c charges a copy
of lcm(1,…,⌊N/c⌋) with the indicated multiplicity.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic

structure Term where
  a : ℕ
  b : ℕ
  w : ℕ

structure Tail where
  c : ℕ
  w : ℕ

def floors (P : List Term) (N q : ℕ) : ℕ :=
  (P.map fun e => e.w * (e.a*N/(e.b*q))).sum

def costs (C : List Tail) (N q : ℕ) : ℕ :=
  (C.map fun e => if e.c*q ≤ N then e.w else 0).sum

end Erdos699.Seven.Analytic
