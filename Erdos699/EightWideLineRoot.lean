module

public import Erdos699.EightWideLine
import Mathlib.Tactic.Ring

/-!
# First two power sums of the roots of a split section

Multiplying by X² lets the same induction apply for zero, one and many
roots. The three highest coefficients then record the degree and both
power sums without truncated subtraction.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Wide
open Finset Polynomial

set_option Elab.async false
set_option maxHeartbeats 1300000

private def topThree (P : Polynomial ℤ) (n : ℕ) (s q : ℤ) : Prop :=
  P.natDegree ≤ n + 2 ∧ P.coeff (n+2) = 1 ∧ P.coeff (n+1) = -s ∧
    2 * P.coeff n + q = s^2

private theorem topThree_step {P : Polynomial ℤ} {n : ℕ} {s q : ℤ}
    (hp : topThree P n s q) (z : ℤ) :
    topThree (P * (X-C z)) (n+1) (s+z) (q+z^2) := by
  obtain ⟨hd,ht,h1,h2⟩ := hp
  have hz := coeff_eq_zero_of_natDegree_lt (show P.natDegree < n+2+1 by omega)
  refine ⟨natDegree_mul_le.trans (by rw [natDegree_X_sub_C]; omega),?_,?_,?_⟩
  · rw [show n+1+2 = n+2+1 by omega,coeff_mul_X_sub_C,ht,hz,zero_mul,sub_zero]
  · rw [coeff_mul_X_sub_C,h1,ht]; ring
  · rw [coeff_mul_X_sub_C,h1]
    calc
      _ = (2 * P.coeff n + q) + 2*s*z + z^2 := by ring
      _ = _ := by rw [h2]; ring

private theorem topThree_power {P : Polynomial ℤ} {n : ℕ} {s q : ℤ}
    (hp : topThree P n s q) (z : ℤ) (k : ℕ) :
    topThree (P * (X-C z)^k) (n+k) (s+k*z) (q+k*z^2) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [pow_succ,← mul_assoc,← Nat.add_assoc,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,
      ← add_assoc,← add_assoc]
    exact topThree_step ih z

private theorem topThree_factors (T : Finset ℕ) (m : ℕ → ℕ) :
    topThree (Line.factors T m * X^2) (∑ t ∈ T, m t)
      (∑ t ∈ T, (m t:ℤ)*t) (∑ t ∈ T, (m t:ℤ)*t^2) := by
  induction T using Finset.induction_on with
  | empty => simp [Line.factors,topThree,coeff_X_pow]
  | @insert t T ht ih =>
    have h := topThree_power ih (t:ℤ) (m t)
    rw [Line.factors,Finset.prod_insert ht,Finset.sum_insert ht,Finset.sum_insert ht,
      Finset.sum_insert ht,mul_assoc,mul_comm ((X-C (t:ℤ))^m t),Nat.add_comm,
      add_comm ((m t:ℤ)*t),add_comm ((m t:ℤ)*t^2)]
    exact h

theorem factors_coefficients (T : Finset ℕ) (m : ℕ → ℕ) {d : ℕ}
    (hd : 2 ≤ d) (hs : ∑ t ∈ T, m t = d) :
    (Line.factors T m).coeff (d-1) = -(∑ t ∈ T, (m t:ℤ)*t) ∧
      2 * (Line.factors T m).coeff (d-2) + (∑ t ∈ T, (m t:ℤ)*t^2) =
        (∑ t ∈ T, (m t:ℤ)*t)^2 := by
  have h := topThree_factors T m
  rw [hs] at h
  obtain ⟨_,_,h1,h2⟩ := h
  rw [show d+1 = (d-1)+2 by omega, coeff_mul_X_pow] at h1
  rw [show d = (d-2)+2 by omega, coeff_mul_X_pow] at h2
  exact ⟨h1,h2⟩

end Erdos699.Peaks.Eight.Quint.Wide
