module

public import Erdos699.EightWeightedCharge
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Nonuniform interpolation through degree fifteen

The 136 coefficients allow 135 conditions. The integer dependence
bound costs at most 53 bits per condition, below the 7200-bit budget.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1200000

private theorem triangle_mono15 {k l : ℕ} (h : k ≤ l) : Multi.triangle k ≤ Multi.triangle l :=
  Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right h 1) (Nat.add_le_add_right h 2))

/-- All orders are allowed. At most 135 equations cost 53 bits each and
one free coefficient suffices to pay for the entire box. -/
theorem weighted15_exists {S : Finset GridPt} {m : GridPt → ℕ} {k : ℕ}
    (hk : k ≤ 15) (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8) {T : Finset Exp2}
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) + T.card < Multi.triangle k) :
    ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ k ∧ (∀ d, (F.coeff d).natAbs ≤ 2^7200) ∧
      (∀ d ∈ T, F.coeff d = 0) ∧ ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p →
        (shiftAt ![(p.1 : ℤ), (p.2 : ℤ)] F).coeff d = 0 := by
  have hc : Multi.triangle k ≤ 136 := triangle_mono15 hk
  apply weighted_exists_of_bits (b := 8) (by omega) hg
  refine (Nat.mul_le_mul_right _ (show 7200 + 3*k + 8 ≤ 7253 by omega)).trans_lt ?_
  omega

private theorem absorb15 {a n k w g z : ℕ}
    (hn : a^500000000 ≤ n) (hw : w ≤ a^8500) (hz : z ≤ n^k)
    (hd : g ≤ w*z) : g^1000000 ≤ n^(1000000*k+17) := by
  have hw' : w^1000000 ≤ n^17 := by
    refine (Nat.pow_le_pow_left hw _).trans (le_trans ?_ (Nat.pow_le_pow_left hn 17))
    rw [← pow_mul, ← pow_mul]
  apply (Nat.pow_le_pow_left hd _).trans
  rw [mul_pow, Nat.mul_comm 1000000, pow_add, pow_mul, Nat.mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hz _) hw'

/-- A loss of seventeen millionths suffices for all the coefficients and overlaps. -/
theorem weighted15_root {n j k : ℕ} {S : Finset GridPt} {m : GridPt → ℕ} {F : Biv}
    (hn : 2^500000000 ≤ n) (hj : 8 ≤ j) (hjn : j ≤ n)
    (hk : k ≤ 15) (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (hm : ∑ p ∈ S, m p ≤ 135)
    (hw : n^(1000000*k+17) < (∏ p ∈ S, Nat.gcd (n-p.1) (j-p.2) ^ m p)^1000000)
    (df : F.totalDegree ≤ k) (bf : ∀ d, (F.coeff d).natAbs ≤ 2^7200)
    (hz : ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p →
      (shiftAt ![(p.1 : ℤ), (p.2 : ℤ)] F).coeff d = 0) :
    eval ![(n:ℤ),(j:ℤ)] F = 0 := by
  by_contra hne
  have hn8 := hj.trans hjn
  have hc : (indices k).card ≤ 2^8 := by
    rw [Multi.size, Multi.triangle]
    exact (Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hk 1)
      (Nat.add_le_add_right hk 2))).trans (by decide)
  have hv := grid_value df bf hc ((show 0 < 8 by decide).trans_le hn8) hjn
  have hd := weighted_grid_overlap (m := m) hn8 hj hg (fun p hp =>
    eval_dvd_jet ((hg p hp).1.le.trans hn8) ((hg p hp).2.le.trans hj) (hz p hp))
  have hl : 420^(∑ p ∈ S, m p) * 2^(8+7200) ≤ 2^8500 := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 420 ≤ 2^9) _)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by clear * - hm; omega)
  apply hw.not_ge
  refine absorb15 hn hl (le_refl _) ?_
  rw [Nat.mul_assoc]
  exact (Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) _) (Int.natAbs_pos.mpr hne)) hd).trans
    (Nat.mul_le_mul_left _ hv)

private theorem order_cost15 {S : Finset GridPt} {m : GridPt → ℕ} {k : ℕ} (hk : k ≤ 15)
    {T : Finset Exp2} (ht : (∑ p ∈ S, m p * (m p + 1) / 2) + T.card < Multi.triangle k) :
    ∑ p ∈ S, m p ≤ 135 := by
  have hc : Multi.triangle k ≤ 136 := Nat.div_le_div_right
    (Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add_right hk 2))
  refine le_trans (b := ∑ p ∈ S, m p * (m p + 1) / 2) ?_ (by omega)
  refine sum_le_sum fun p _ => ?_
  by_cases h : m p = 0
  · rw [h]
  have h' := Nat.mul_le_mul_left (m p) (show 2 ≤ m p + 1 by omega)
  omega

/-- Construct a nonzero bounded equation, with prescribed zero coefficients
and orders, that vanishes at the candidate. -/
theorem weighted15_root_exists {n j k : ℕ} {S : Finset GridPt} {m : GridPt → ℕ}
    (hn : 2^500000000 ≤ n) (hj : 8 ≤ j) (hjn : j ≤ n)
    (hk : k ≤ 15) (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    {T : Finset Exp2} (ht : (∑ p ∈ S, m p * (m p + 1) / 2) + T.card < Multi.triangle k)
    (hw : n^(1000000*k+17) < (∏ p ∈ S, Nat.gcd (n-p.1) (j-p.2) ^ m p)^1000000) :
    ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ k ∧ (∀ d, (F.coeff d).natAbs ≤ 2^7200) ∧
      (∀ d ∈ T, F.coeff d = 0) ∧ (∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < m p →
        (shiftAt ![(p.1 : ℤ), (p.2 : ℤ)] F).coeff d = 0) ∧
      eval ![(n:ℤ),(j:ℤ)] F = 0 := by
  obtain ⟨F,hf,df,bf,ho,hz⟩ := weighted15_exists hk hg ht
  exact ⟨F,hf,df,bf,ho,hz,weighted15_root hn hj hjn hk hg (order_cost15 hk ht) hw df bf hz⟩

end Erdos699.Peaks.Eight.Quint
