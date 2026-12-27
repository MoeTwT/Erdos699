module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

/-!
# Taylor coefficients of a quadratic family of integer polynomials
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Abs
open Finset Polynomial

set_option maxHeartbeats 1000000

def form (A B D : ℤ[X]) (m : ℕ) := A + C (m:ℤ) * B + C (m:ℤ)^2 * D

def jet (P : ℤ[X]) (x i : ℕ) := (taylor (x:ℤ) P).coeff i

theorem jet_form (A B D : ℤ[X]) (m x i : ℕ) :
    jet (form A B D m) x i =
      jet A x i + m * jet B x i + (m:ℤ)^2 * jet D x i := by
  simp only [jet, form, ← map_pow, map_add, taylor_mul, taylor_C, coeff_add, coeff_C_mul]

theorem jet_sub (A B : ℤ[X]) (x i : ℕ) :
    jet (A-B) x i = jet A x i - jet B x i := by
  rw [jet, map_sub, coeff_sub]
  rfl

theorem jet_sum (P : ℤ[X]) (x i : ℕ) :
    jet P x i = ∑ j ∈ range (P.natDegree+1),
      (j.choose i:ℤ) * P.coeff j * (x:ℤ)^(j-i) := by
  rw [jet, taylor_coeff]
  conv_lhs => rw [P.as_sum_range]
  simp only [map_sum, hasseDeriv_monomial, eval_finsetSum, eval_monomial]

theorem jet_bound {P : ℤ[X]} {d H x X₀ : ℕ} (i : ℕ) (hd : P.natDegree ≤ d)
    (ha : ∀ j, (P.coeff j).natAbs ≤ 2^H) (hx : x ≤ X₀) (hx₀ : 0 < X₀) :
    (jet P x i).natAbs ≤ 2^(2*d+H) * X₀^d := by
  rw [jet_sum]
  refine (Int.natAbs_sum_le _ _).trans ?_
  have h (j : ℕ) (hj : j ∈ range (P.natDegree+1)) :
      ((j.choose i : ℤ) * P.coeff j * (x:ℤ)^(j-i)).natAbs ≤ 2^d * 2^H * X₀^d := by
    have hjd := (Nat.le_of_lt_succ (mem_range.mp hj)).trans hd
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.mul_le_mul (Nat.mul_le_mul ((Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by decide) hjd)) (ha j))
      ((Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right hx₀ ((Nat.sub_le _ _).trans hjd)))
  refine (Finset.sum_le_sum h).trans ?_
  rw [sum_const, card_range, smul_eq_mul]
  have hc : P.natDegree+1 ≤ 2^d := (Nat.succ_le_succ hd).trans Nat.lt_two_pow_self
  refine (Nat.mul_le_mul_right _ hc).trans_eq ?_
  rw [show 2*d+H = d+(d+H) by omega, pow_add, pow_add, mul_assoc, mul_assoc, mul_assoc]

theorem jet_shift_dvd {P : ℤ[X]} {s n a i : ℕ}
    (hs : s ≤ n) (hz : ∀ j < a, jet P s j = 0) :
    ((n-s:ℕ):ℤ)^(a-i) ∣ jet P n i := by
  have he : jet P n i = jet (taylor (s:ℤ) P) (n-s) i := by
    simp only [jet, taylor_taylor, Nat.cast_sub hs, sub_add_cancel]
  rw [he,jet_sum]
  refine Finset.dvd_sum fun j _ => ?_
  by_cases hj : j < a
  · rw [show (taylor (s:ℤ) P).coeff j = 0 from hz j hj, mul_zero, zero_mul]
    exact dvd_zero _
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.sub_le_sub_right (le_of_not_gt hj) i)) _

theorem jet_dvd {P : ℤ[X]} {n a : ℕ} (hz : ∀ j < a, jet P n j = 0) :
    (X - C (n:ℤ))^a ∣ P := by
  obtain ⟨Q,hQ⟩ := (X_pow_dvd_iff.mpr hz : X^a ∣ taylor (n:ℤ) P)
  refine ⟨taylor (-(n:ℤ)) Q, ?_⟩
  have hh := congrArg (taylor (-(n:ℤ))) hQ
  simpa only [taylor_taylor, neg_add_cancel, taylor_zero, taylor_mul, taylor_pow, taylor_X,
    map_neg, sub_eq_add_neg] using hh

end Erdos699.Peaks.Eight.Abs
