module

public import Erdos699.EightBeyondForce
public import Erdos699.EightUniformTwentyOne
import all Erdos699.EightWeightedBox
import Mathlib.Data.Nat.Log

/-! # A weighted bound from nonvanishing in degree 21 -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open MvPolynomial Finset Solo ShortSpan
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 9000

def beyondBudget (D k : ℕ) : ℕ :=
  min (Multi.triangle k - Multi.triangle (k-D) - 1)
    ((3740*Multi.triangle k-1)/(3740+3*k+10))

theorem beyond_root {n j D k : ℕ} {S : Finset GridPt} {m : GridPt → ℕ}
    (hn : 2^500000000 ≤ n) (hj : 8 ≤ j) (hjn : j ≤ n)
    (hpos : 1 ≤ D) (hD : D ≤ 28) (hk : 24 ≤ k) (hu : k ≤ 32)
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (hc : (∑ p ∈ S, m p * (m p + 1) / 2) ≤ beyondBudget D k)
    (hw : n^(1000000*k+136) < (∏ p ∈ S, Nat.gcd (n-p.1) (j-p.2) ^ m p)^1000000) :
    ∃ A : Biv, Prime A ∧ A.totalDegree < D ∧ (∀ e, (A.coeff e).natAbs ≤ 2^4000) ∧
      eval ![(n:ℤ),(j:ℤ)] A = 0 := by
  have hi : Multi.triangle k < 2^10 :=
    (Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hu 1)
      (Nat.add_le_add_right hu 2))).trans_lt (by decide : Multi.triangle 32 < 2^10)
  have hb : beyondBudget D k ≤ 545 ∧
      beyondBudget D k + Multi.triangle (k-D) < Multi.triangle k ∧
      (3740+3*k+10)*beyondBudget D k < 3740*Multi.triangle k :=
    (by decide +kernel : ∀ q ∈ range 33, 24 ≤ q → ∀ r ∈ range 29, 1 ≤ r →
      beyondBudget r q ≤ 545 ∧
      beyondBudget r q + Multi.triangle (q-r) < Multi.triangle q ∧
      (3740+3*q+10)*beyondBudget r q < 3740*Multi.triangle q)
      k (mem_range.mpr (by clear hn; omega)) hk D (mem_range.mpr (by clear hn; omega)) hpos
  obtain ⟨F,hf,df,bf,_,hz⟩ := weighted_exists_of_bits (T:=∅) (m:=m) (r:=3740) hi hg (by
    rw [card_empty,Nat.sub_zero]
    exact (Nat.mul_le_mul_left _ hc).trans_lt hb.2.2)
  exact Raised.force_below hn hj hjn hu hD hg (hc.trans hb.1)
    ((Nat.add_le_add_right hc _).trans_lt hb.2.1) hw hf df bf hz

theorem beyond_score {n j D k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hpos : 1 ≤ D) (hD : D ≤ 28) (hk : 24 ≤ k) (hu : k ≤ 32)
    (m : GridPt → ℕ)
    (hc : (∑ p ∈ points n j, m p * (m p + 1) / 2) ≤ beyondBudget D k)
    (h : 1000000*k+136 < ∑ p ∈ points n j, m p * TwentyThree.score n j p) :
    ∃ A : Biv, Prime A ∧ A.totalDegree < D ∧ (∀ e, (A.coeff e).natAbs ≤ 2^4000) ∧
      eval ![(n:ℤ),(j:ℤ)] A = 0 := by
  apply beyond_root (PeakBoundary.triple_large hij hj hbad hr) hij.le (by omega) hpos hD hk hu
    (point_bounds hij hj hbad) hc
  refine (Nat.pow_lt_pow_right (by omega : 1 < n) h).trans_le ?_
  rw [← prod_pow_eq_pow_sum,← prod_pow]
  refine prod_le_prod fun p hp => ?_
  have hpos : 0 < Nat.gcd (n-p.1) (j-p.2) :=
    Nat.gcd_pos_of_pos_left _ (by have := (mem_points.mp hp).1; omega)
  rw [← pow_mul, Nat.mul_comm (m p) 1000000, pow_mul _ 1000000, Nat.mul_comm (m p), pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self n (pow_pos hpos _).ne') _

theorem cap_twentyone {n j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hk : 24 ≤ k) (hu : k ≤ 32)
    (m : GridPt → ℕ) (hc : (∑ p ∈ points n j, m p * (m p + 1) / 2) ≤ 22*k-210) :
    (∑ p ∈ points n j, m p * TwentyThree.score n j p) ≤ 1000000*k+136 := by
  by_contra! h
  have ht : 22*k-210 ≤ beyondBudget 22 k :=
    (by decide +kernel : ∀ q ∈ range 33, 24 ≤ q → 22*q-210 ≤ beyondBudget 22 q)
      k (mem_range.mpr (by omega)) hk
  obtain ⟨A,ha,da,ba,hz⟩ := beyond_score hij hj hbad (Or.inr (Or.inl hr)) (D:=22)
    (by decide) (by decide) hk hu m (hc.trans ht) h
  exact no_prime_twentyone hij hj hbad hr ha (Nat.le_of_lt_succ da) ba hz

end Erdos699.Peaks.Eight.Quint.Geo.High
