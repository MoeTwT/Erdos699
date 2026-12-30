module

public import Erdos699.EightTangentBox
import Mathlib.Algebra.MvPolynomial.Coeff

/-! # Turning the integral equations into two sets of contacts -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil
open Finset MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 3200000

private theorem entry_sum (a : Exp2 → ℤ) (t s k i : ℕ) :
    entry (multiplier (indices 27) a) t s k i =
      ∑ d ∈ indices 27, a d * entry (monomial d 1) t s k i := by
  let v := ![(t:ℤ),(s:ℤ)]
  have hc (z : ℤ) : shiftAt v (C z) = C z := aeval_C _ _
  unfold entry multiplier
  rw [map_sum, coeff_sum]
  apply sum_congr rfl
  intro d _
  rw [← coeff_C_mul, ← hc (a d), ← map_mul, C_mul_monomial, mul_one]

private theorem tangent_sum (a : Exp2 → ℤ) (t s k : ℕ) (v : Dir) (z : ℕ) :
    tangent (multiplier (indices 27) a) t s k v z =
      ∑ d ∈ indices 27, a d * tangent (monomial d 1) t s k v z := by
  simp only [tangent,entry_sum,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro i _
  simp only [mul_assoc]

theorem linearity (a : Exp2 → ℤ) (V : Field) (R : Row) :
    functional V R (multiplier (indices 27) a) =
      ∑ d ∈ indices 27, a d * M V d R := by
  obtain ⟨t,s,k,u,z⟩ := R
  by_cases h : u = 2
  · simpa only [functional,M,ite_eq_left h] using entry_sum a t s k z
  simpa only [functional,M,ite_eq_right h] using tangent_sum a t s k (V t s u) z

theorem contacts_of_system (V : Field) (G : Biv)
    (h : ∀ R ∈ rows, functional V R G = 0)
    (t s u : ℕ) (ht : t < 8) (hs : s ≤ t) (hu : u < 2) :
    contact G t s (orders t) (V t s u) := by
  intro k hk z hz
  by_cases hb : k+1 ≤ 2*(orders t-k)
  · apply sum_eq_zero
    intro i hi
    have hw : entry G t s k i = 0 := by
      simpa only [functional,ite_true] using h _ (entry_mem ht hs hk hb
        (Nat.le_of_lt_succ (mem_range.mp hi)))
    rw [hw,zero_mul,zero_mul,zero_mul]
  simpa only [functional,ite_eq_right (show u ≠ 2 by omega)] using
    h _ (tangent_mem ht hs hk hb hu hz)

def fitsBoth (G : Biv) (V : Field) : Prop :=
  ∀ t s : ℕ, t < 8 → s ≤ t →
    (∀ k < orders t - orders t / 3, ∀ i ≤ k, entry G t s k i = 0) ∧
    (∀ u < 2, contact G t s (orders t) (V t s u))

theorem fits_of_system (V : Field) (G : Biv)
    (h : ∀ R ∈ rows, functional V R G = 0) : fitsBoth G V := by
  intro t s ht hs
  refine ⟨?_,fun u hu => contacts_of_system V G h t s u ht hs hu⟩
  intro k hk i hi
  have hb : k+1 ≤ 2*(orders t-k) := by omega
  simpa only [functional,ite_true] using h _ (entry_mem ht hs (by omega) hb hi)

theorem polynomial_of_solution (V : Field) (a : Exp2 → ℤ)
    (ha : ∃ d ∈ indices 27, a d ≠ 0)
    (hb : ∀ d ∈ indices 27, (a d).natAbs ≤ 2^3848)
    (hz : ∀ R ∈ rows, ∑ d ∈ indices 27, a d * M V d R = 0) :
    ∃ G : Biv, G ≠ 0 ∧ G.totalDegree ≤ 27 ∧ (∀ e, (G.coeff e).natAbs ≤ 2^3848) ∧
      fitsBoth G V := by
  refine ⟨multiplier (indices 27) a,?_,?_,?_,fits_of_system V _ fun R hR => ?_⟩
  · obtain ⟨d,hd,hd'⟩ := ha
    intro he
    have h := coeff_multiplier (indices 27) a d
    rw [he,ite_eq_left hd] at h
    exact hd' h.symm
  · apply totalDegree_finsetSum_le
    intro e he
    refine (totalDegree_monomial_le ..).trans ?_
    change e.sum (fun _ k => k) ≤ 27
    rw [exp_sum]
    exact mem_indices.mp he
  · intro d
    rw [coeff_multiplier]
    split
    next h => exact hb d h
    exact Nat.zero_le _
  rw [linearity,hz R hR]

theorem polynomial (V : Field)
    (hv : ∀ t s u : ℕ, t < 8 → s ≤ t → u < 2 → small (V t s u)) :
    ∃ G : Biv, G ≠ 0 ∧ G.totalDegree ≤ 27 ∧ (∀ e, (G.coeff e).natAbs ≤ 2^3848) ∧
      fitsBoth G V := by
  obtain ⟨a,ha,hb,hz⟩ := solution V hv
  exact polynomial_of_solution V a ha hb hz

end Erdos699.Peaks.Eight.Quint.Pencil
