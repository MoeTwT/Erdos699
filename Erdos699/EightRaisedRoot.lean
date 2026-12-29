module

public import Erdos699.EightRaisedValue
import Mathlib.Data.Nat.Log

/-!
# Forcing a small prime factor by two interpolations

For degrees k between 21 and 35 one can omit all multiples of any
leading monomial of degree D. With D equal to 20 this forces a factor
of degree at most 19. With D equal to 21 the bound is 20.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open MvPolynomial Finset Solo ShortSpan
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 9000

def raisedBudget (D k : ℕ) :=
  if D = 20 then 20*k-171 else Raised.budget k

theorem raised_root {n j D k : ℕ} {S : Finset GridPt} {m : GridPt → ℕ}
    (hn : 2^500000000 ≤ n) (hj : 8 ≤ j) (hjn : j ≤ n)
    (hD : D = 20 ∨ D = 21) (hk : 21 ≤ k) (hu : k ≤ 35)
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (hc : (∑ p ∈ S, m p * (m p + 1) / 2) ≤ raisedBudget D k)
    (hw : n^(1000000*k+136) < (∏ p ∈ S, Nat.gcd (n-p.1) (j-p.2) ^ m p)^1000000) :
    ∃ A : Biv, Prime A ∧ A.totalDegree < D ∧ (∀ e, (A.coeff e).natAbs ≤ 2^4000) ∧
      eval ![(n:ℤ),(j:ℤ)] A = 0 := by
  have hb := (by decide +kernel :
    ∀ q ∈ range 36, 21 ≤ q → ∀ r ∈ ({20,21} : Finset ℕ),
      raisedBudget r q ≤ Raised.budget q ∧ raisedBudget r q ≤ 545 ∧
      raisedBudget r q + Multi.triangle (q-r) < Multi.triangle q)
      k (mem_range.mpr (by omega)) hk D (by simp;omega)
  obtain ⟨F,hf,df,bf,hz⟩ := Raised.first_equation (m:=m) hk hu hg (hc.trans hb.1)
  exact Raised.force_small hn hj hjn hu (by omega) hg (hc.trans hb.2.1)
    ((Nat.add_le_add_right hc _).trans_lt hb.2.2) hw hf df bf hz

theorem raised_score {n j D k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hD : D = 20 ∨ D = 21) (hk : 21 ≤ k) (hu : k ≤ 35)
    (m : GridPt → ℕ)
    (hc : (∑ p ∈ points n j, m p * (m p + 1) / 2) ≤ raisedBudget D k)
    (h : 1000000*k+136 < ∑ p ∈ points n j, m p * TwentyThree.score n j p) :
    ∃ A : Biv, Prime A ∧ A.totalDegree < D ∧ (∀ e, (A.coeff e).natAbs ≤ 2^4000) ∧
      eval ![(n:ℤ),(j:ℤ)] A = 0 := by
  apply raised_root (PeakBoundary.triple_large hij hj hbad hr) hij.le (by omega) hD hk hu
    (point_bounds hij hj hbad) hc
  refine (Nat.pow_lt_pow_right (by omega : 1 < n) h).trans_le ?_
  rw [← prod_pow_eq_pow_sum,← prod_pow]
  refine prod_le_prod fun p hp => ?_
  have hpos : 0 < Nat.gcd (n-p.1) (j-p.2) :=
    Nat.gcd_pos_of_pos_left _ (by have := (mem_points.mp hp).1; omega)
  rw [← pow_mul, Nat.mul_comm (m p) 1000000, pow_mul _ 1000000, Nat.mul_comm (m p), pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self n (pow_pos hpos _).ne') _

end Erdos699.Peaks.Eight.Quint.Geo.High
