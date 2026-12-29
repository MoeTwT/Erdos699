module

public import Mathlib.Algebra.Ring.Int.Defs

/-! # Five roots of a vertical restriction, counted with multiplicity -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint

structure Roots where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  deriving DecidableEq

def Roots.labels (R : Roots) : List ℕ := [R.a,R.b,R.c,R.d,R.e]

def Roots.sorted (t : ℕ) (R : Roots) : Prop :=
  R.a ≤ R.b ∧ R.b ≤ R.c ∧ R.c ≤ R.d ∧ R.d ≤ R.e ∧ R.e ≤ t ∧ R.a < R.e

instance (t : ℕ) (R : Roots) : Decidable (R.sorted t) := by
  unfold Roots.sorted
  infer_instance

def Roots.count (R : Roots) : ℕ :=
  1 + (if R.a = R.b then 0 else 1) + (if R.b = R.c then 0 else 1) +
    (if R.c = R.d then 0 else 1) + (if R.d = R.e then 0 else 1)

def Roots.total (R : Roots) : ℕ := R.a + R.b + R.c + R.d + R.e

def Roots.pair (R : Roots) : ℕ :=
  R.a*R.b + R.a*R.c + R.a*R.d + R.a*R.e + R.b*R.c + R.b*R.d + R.b*R.e +
    R.c*R.d + R.c*R.e + R.d*R.e

def Roots.val (R : Roots) (y : ℤ) : ℤ := (y-R.a)*(y-R.b)*(y-R.c)*(y-R.d)*(y-R.e)

end Erdos699.Peaks.Eight.Quint
