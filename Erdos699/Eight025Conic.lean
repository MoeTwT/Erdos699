module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Finset.Basic

/-!
# A conic through two pairs and one extra point
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Conic025

def H (t u a b c d X Y : ℤ) : ℤ :=
  (u-t)*(Y-a)*(Y-b)+(X-t)*((a+b-c-d)*Y+(c*d-a*b))

def F (t u v a b c d e X Y : ℤ) : ℤ :=
  (v-t)*(v-u)*H t u a b c d X Y-H t u a b c d v e*(X-t)*(X-u)


def ordering (t u v w : ℕ) : Prop :=
  (t = 3 ∧ u = 4 ∧ v = 6 ∧ w = 7) ∨
  (t = 3 ∧ u = 6 ∧ v = 4 ∧ w = 7) ∨
  (t = 3 ∧ u = 7 ∧ v = 4 ∧ w = 6) ∨
  (t = 4 ∧ u = 6 ∧ v = 3 ∧ w = 7) ∨
  (t = 4 ∧ u = 7 ∧ v = 3 ∧ w = 6) ∨
  (t = 6 ∧ u = 7 ∧ v = 3 ∧ w = 4)

end Erdos699.Peaks.Eight.Conic025
