module

public import Mathlib.RingTheory.Binomial
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring

/-!
# Coefficients of the four-point Padé forms

The change from powers of 81 to powers of 80 is a finite double sum.
Chu–Vandermonde gives its inner sum for arbitrary rational exponents.
-/

@[expose] public section

namespace Erdos699.Seven.Four
open Finset

def half (A : ℕ) : ℚ := (A : ℚ) + 1/2

noncomputable def P (A B l : ℕ) : ℚ :=
  ∑ j ∈ range (l+1), Ring.choose (half A) j * 80^j * ((A+B+1-j).choose (l-j) : ℚ)

noncomputable def Q (A B k : ℕ) : ℚ :=
  ∑ j ∈ range (k+1), Ring.choose (half A) j * Ring.choose (half B) (k-j) * 9^(2*A+1-2*j)

theorem translate (a b x : ℚ) (l : ℕ) :
    (∑ j ∈ range (l+1), Ring.choose a j * x^j * Ring.choose (a+b-j) (l-j)) =
      ∑ j ∈ range (l+1), Ring.choose a j * (1+x)^j * Ring.choose b (l-j) := by
  let f (i j : ℕ) : ℚ := (i.choose j : ℚ) * Ring.choose a i * x^j * Ring.choose b (l-i)
  calc
    _ = ∑ j ∈ range (l+1), ∑ i ∈ range (l+1), f i j := by
      refine sum_congr rfl fun j hj => ?_
      have hjl : j ≤ l := Nat.le_of_lt_succ (mem_range.mp hj)
      have hz : ∑ i ∈ range j, f i j = 0 := by
        refine sum_eq_zero fun i hi => ?_
        simp [f, Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
      rw [← sum_range_add_sum_Ico (fun i => f i j) (show j ≤ l+1 by omega),
        hz, zero_add, sum_Ico_eq_sum_range, show l+1-j = l-j+1 by omega,
        show a+b-j = (a-j)+b by ring, Ring.add_choose_eq _ (Commute.all _ _),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have hc := Ring.choose_smul_choose a (Nat.le_add_right j i)
      rw [nsmul_eq_mul, Nat.add_sub_cancel_left] at hc
      unfold f
      rw [hc, Nat.sub_add_eq]
      dsimp
      ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      have hil : i ≤ l := Nat.le_of_lt_succ (mem_range.mp hi)
      have hs : ∑ j ∈ range (i+1), f i j = ∑ j ∈ range (l+1), f i j := by
        refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
        have h : i < j := by rw [mem_range] at hj; omega
        simp [f, Nat.choose_eq_zero_of_lt h]
      rw [← hs, add_comm (1 : ℚ) x, add_pow, mul_sum, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      unfold f
      rw [one_pow]
      ring

theorem P_eq {A B l : ℕ} (hl : l ≤ A+B+1) :
    P A B l = ∑ j ∈ range (l+1), Ring.choose (half A) j * 81^j * Ring.choose (half B) (l-j) := by
  rw [show (81 : ℚ) = 1+80 by norm_num, ← translate]
  refine sum_congr rfl fun j hj => ?_
  have hjl : j ≤ l := Nat.le_of_lt_succ (mem_range.mp hj)
  have h : half A + half B - j = ((A+B+1-j : ℕ) : ℚ) := by
    rw [Nat.cast_sub (hjl.trans hl)]
    unfold half
    push_cast
    ring
  rw [h, Ring.choose_natCast]

end Erdos699.Seven.Four
