module

public import Erdos699.EightTopLift
public import Erdos699.EightDecicRoot
import Mathlib.Tactic.FinCases

/-! # A single nonzero leading term dominates all lower terms -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.TopPair
open Finset MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 1100000

private theorem triangle (D : ℕ) (hD : D ≤ 255) : (indices D).card ≤ 2^16 := by
  rw [indices_card]
  calc
    _ ≤ ∑ _i ∈ range (D+1), 256 := sum_le_sum fun _ _ => by omega
    _ = (D+1) * 256 := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ 2^16 := by omega

private theorem exp_eq {D : ℕ} {e : Exp2} (h : e 0 + e 1 = D) :
    e = top D (e 1) := by
  ext i
  fin_cases i <;> simp [top]
  omega

theorem leading_zero {P : Biv} {n j D H : ℕ} (hj : j ≤ n) (hn : 2^(16+H) < n)
    (hd : 0 < D) (hd' : D ≤ 255) (dp : P.totalDegree ≤ D)
    (bp : ∀ e, (P.coeff e).natAbs ≤ 2^H)
    (hp : ∀ i ∈ range D, P.coeff (top D (i+1)) = 0)
    (hz : eval ![(n:ℤ),(j:ℤ)] P = 0) :
    P.coeff (top D 0) = 0 := by
  let e := top D 0
  let Q : Biv := P - monomial e (P.coeff e)
  have hcoeff (d : Exp2) : Q.coeff d = if d = e then 0 else P.coeff d := by
    rw [show Q = P - monomial e (P.coeff e) from rfl, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_monomial]
    split <;> simp_all only [sub_self, sub_zero]
  have dq : Q.totalDegree ≤ D-1 := by
    apply Finset.sup_le
    intro d h
    have hdq := mem_support_iff.mp h
    rw [hcoeff] at hdq
    split at hdq
    · contradiction
    next hne =>
      have hle := mem_indices.mp (support_le dp (mem_support_iff.mpr hdq))
      rw [exp_sum]
      by_contra hgt
      have hd' := exp_eq (show d 0 + d 1 = D by omega)
      have h1 : d 1 ≠ 0 := by
        intro h0
        exact hne (hd'.trans (by rw [h0]))
      have heu := hp (d 1 - 1) (by rw [mem_range]; omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ d 1), ← hd'] at heu
      exact hdq heu
  have bq (d : Exp2) : (Q.coeff d).natAbs ≤ 2^H := by
    rw [hcoeff]
    split
    · exact Nat.zero_le _
    exact bp d
  have hn' : 0 < n := Nat.zero_lt_of_lt hn
  have hv := grid_value dq bq (triangle _ (by omega)) hn' hj
  rw [show Q = P - monomial e (P.coeff e) from rfl, map_sub, hz, zero_sub, Int.natAbs_neg, monomial_fin_two, map_mul,
    map_mul, eval_C, map_pow, map_pow, eval_X, eval_X, Int.natAbs_mul, Int.natAbs_mul,
    Int.natAbs_pow, Int.natAbs_pow] at hv
  simp only [e, top, expPair_zero, expPair_one, Nat.sub_zero, Matrix.cons_val_zero,
    Int.natAbs_natCast, pow_zero, mul_one] at hv
  by_contra hne
  have hp0 := Int.natAbs_pos.mpr hne
  apply (Nat.not_lt_of_le hv)
  calc
    _ < n * n^(D-1) := Nat.mul_lt_mul_of_pos_right hn (Nat.pow_pos hn')
    _ = n^D := by rw [← pow_succ', Nat.sub_add_cancel hd]
    _ ≤ _ := Nat.le_mul_of_pos_left _ hp0

end Erdos699.Peaks.Eight.Quint.TopPair
