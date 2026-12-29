module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Int.Defs

/-! # Four roots of a vertical restriction, counted with multiplicity -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo

structure Roots where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def Roots.labels (R : Roots) : Finset ℕ := {R.a,R.b,R.c,R.d}
def Roots.total (R : Roots) : ℕ := R.a + R.b + R.c + R.d
def Roots.pair (R : Roots) : ℕ :=
  R.a*R.b + R.a*R.c + R.a*R.d + R.b*R.c + R.b*R.d + R.c*R.d
def Roots.eval (R : Roots) (y : ℤ) : ℤ := (y-R.a)*(y-R.b)*(y-R.c)*(y-R.d)

end Erdos699.Peaks.Eight.Solo
