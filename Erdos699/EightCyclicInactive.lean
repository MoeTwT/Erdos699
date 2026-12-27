module

public import Mathlib
public import OAI.NumberTheory.Beal.Cyclic.Local
import OAI.NumberTheory.Beal.Jets.Peel

/-!
# Inactive local estimates for a signed integer

An integral unit has zero derivative cost. At a positive valuation the
loss of one jet level is absorbed by two thirds of the valuation.
At 3 and 5 the assumed triple divisibility absorbs this loss directly.
-/

@[expose] public section
noncomputable section
namespace Erdos699.CyclicEight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem inactive_gain (p : Nat.Primes) {z : ℤ} (hz : z ≠ 0)
    (h3 : 3 ≤ z.natAbs.factorization 3) (h5 : 3 ≤ z.natAbs.factorization 5) :
    Shape.Local .hex p 3 (z : PadicAlgCl p.val)
      (if p.val = 3 then -(1/2:ℝ) else if p.val = 5 then 0
       else -(2/3:ℝ) * z.natAbs.factorization p.val) := by
  have hj : JExact (z : PadicAlgCl p.val) (z.natAbs.factorization p.val)
      ((z.natAbs.factorization p.val : ℝ) - 1) := by
    rw [Nat.factorization_def _ p.property]
    exact .intCast hz
  by_cases hp3 : p.val = 3
  · have hv : (3 : ℝ) ≤ z.natAbs.factorization 3 := by exact_mod_cast h3
    apply Shape.Local.inactive hj (by norm_num)
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    rw [Nat.factorization_def _ (by decide : Nat.Prime 3)] at hv
    norm_num [Shape.vd, Shape.wild, Shape.n, hp3]
    linarith only [hv]
  by_cases hp5 : p.val = 5
  · have hv : (3 : ℝ) ≤ z.natAbs.factorization 5 := by exact_mod_cast h5
    apply Shape.Local.inactive hj (by norm_num)
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    rw [Nat.factorization_def _ (by decide : Nat.Prime 5)] at hv
    norm_num [Shape.vd, Shape.wild, Shape.n, hp5]
    linarith only [hv]
  by_cases hm : z.natAbs.factorization p.val = 0
  · have hu : JExact (z : PadicAlgCl p.val) 0 (0-0) := by
      simpa only [hm, Nat.cast_zero, sub_zero] using (JBound.intCast z).exact hj.val
    apply Shape.Local.inactive hu (by norm_num)
    norm_num [Shape.vd, Shape.wild, Shape.n, hp3, hp5, hm]
  have hv : (1 : ℝ) ≤ z.natAbs.factorization p.val := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  apply Shape.Local.inactive hj (by norm_num)
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  norm_num [Shape.vd, Shape.wild, Shape.n, hp3, hp5]
  linarith only [hv]

end Erdos699.CyclicEight
