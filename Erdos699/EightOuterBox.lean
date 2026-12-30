module

public import Erdos699.EightOuterDefs
import all Erdos699.EightFocusBox
import all Erdos699.EightTangentBoxHeight
import Mathlib.Data.Nat.Log

/-! # Two-direction interpolation on the outer cells

The equation list takes its orders and allowances as parameters. Layers
below the cutoff use ordinary coefficients, so these cells incur no
directional cost. The outer choice needs 395 equations at degree 27.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Outer
open Finset MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 4000

variable (h b : ℕ → ℕ → ℕ)

def layer (t s k : ℕ) : List (ℕ × ℕ) :=
  if k < h t s - b t s then
    (List.range (k+1)).map fun i => (2,i)
  else
    (List.range 2).flatMap fun u => (List.range (h t s-k)).map fun z => (u,z)

def equationList : List Row :=
  (List.range 8).flatMap fun t =>
    (List.range (t+1)).flatMap fun s =>
      (List.range (h t s)).flatMap fun k =>
        (layer h b t s k).map fun w => (t,s,k,w)

private def equations : Finset Row := (equationList h b).toFinset

private theorem mem_equations {t s k u z : ℕ} :
    (t,s,k,u,z) ∈ equations h b ↔ t < 8 ∧ s ≤ t ∧ k < h t s ∧
      (if k < h t s - b t s then u = 2 ∧ z ≤ k else u < 2 ∧ z < h t s-k) := by
  have he : (t,s,k,u,z) ∈ equations h b ↔
      t < 8 ∧ s ≤ t ∧ k < h t s ∧ (u,z) ∈ layer h b t s k := by
    simp [equations, equationList, List.mem_flatMap, Nat.lt_succ_iff,
      and_assoc, and_left_comm, and_comm]
  rw [he, layer]
  split <;> simp [List.mem_flatMap, Nat.lt_succ_iff, eq_comm, and_comm]

private theorem matrix_bound {V : Field} (hv : Focus.allowed V)
    (d : Exp2) (hd : d ∈ indices 27) (R : Row) (hR : R ∈ equations h b) :
    (M V d R).natAbs ≤ 2^(Focus.wideBits R) := by
  obtain ⟨t,s,k,u,z⟩ := R
  obtain ⟨ht,hs,_,hf⟩ := (mem_equations h b).mp hR
  unfold Focus.wideBits
  rw [Nat.log2_eq_log_two]
  refine le_trans ?_ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Focus.wideSize t k u)).le
  simp only [M, functional, Focus.wideSize]
  split
  · exact entry_bound hd hs k z
  next hne =>
    have hu : u < 2 := by
      split at hf
      · exact False.elim (hne hf.1)
      · exact hf.1
    exact Focus.wide_tangent_bound hd hs k z (hv t s u ht hs hu)

private theorem fits_budget (L : List Row)
    (hc : L.length * 3848 + (L.map (fun R => Focus.wideBits R + 9)).sum < 406 * 3848) :
    (∑ R ∈ L.toFinset, (3848 + Focus.wideBits R + 9)) < 3848 * (indices 27).card := by
  have h₁ := List.toFinset_card_le L
  have h₂ := sum_list_bound L (fun R => Focus.wideBits R + 9)
  have h₃ : (indices 27).card = 406 := by rw [indices_card]; decide +kernel
  simp only [Nat.add_assoc, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at h₂ ⊢
  omega

private theorem all_layers {V : Field} {G : Biv}
    (he : ∀ R ∈ equations h b, functional V R G = 0) : Focus.fits G V h b := by
  intro t s ht hs
  have low (k : ℕ) (hk : k < h t s - b t s) (i : ℕ) (hi : i ≤ k) :
      entry G t s k i = 0 := by
    have hm : (t,s,k,2,i) ∈ equations h b :=
      (mem_equations h b).mpr ⟨ht,hs,hk.trans_le (Nat.sub_le _ _),
        by rw [ite_eq_left hk]; exact ⟨rfl,hi⟩⟩
    simpa only [functional,ite_true] using he _ hm
  refine ⟨low,?_⟩
  intro u hu k hk z hz
  by_cases hb : k < h t s - b t s
  · apply sum_eq_zero
    intro i hi
    rw [low k hb i (Nat.le_of_lt_succ (mem_range.mp hi)),zero_mul,zero_mul,zero_mul]
  have hm : (t,s,k,u,z) ∈ equations h b :=
    (mem_equations h b).mpr ⟨ht,hs,hk,by rw [ite_eq_right hb]; exact ⟨hu,hz⟩⟩
  simpa only [functional,ite_eq_right hu.ne] using he _ hm

theorem polynomial_of_budget (V : Field) (hv : Focus.allowed V)
    (hc : (equationList h b).length * 3848 +
      ((equationList h b).map (fun R => Focus.wideBits R + 9)).sum < 406 * 3848) :
    ∃ G : Biv, G ≠ 0 ∧ G.totalDegree ≤ 27 ∧ (∀ e, (G.coeff e).natAbs ≤ 2^3848) ∧
      Focus.fits G V h b := by
  obtain ⟨a,⟨d,hd,hne⟩,ha,hz⟩ := row_dependence (indices 27) (equations h b)
    (r:=3848) (b:=9) Focus.wideBits (by rw [indices_card]; decide +kernel)
    (fits_budget _ hc) (M V) (matrix_bound h b hv)
  refine ⟨multiplier (indices 27) a,?_,?_,?_,all_layers h b (V:=V) fun R hR => ?_⟩
  · intro he
    have hh := coeff_multiplier (indices 27) a d
    rw [he,ite_eq_left hd] at hh
    exact hne hh.symm
  · apply totalDegree_finsetSum_le
    intro e he
    refine (totalDegree_monomial_le ..).trans ?_
    change e.sum (fun _ k => k) ≤ 27
    rw [exp_sum]
    exact mem_indices.mp he
  · intro e
    rw [coeff_multiplier]
    split
    next he => exact ha e he
    exact Nat.zero_le _
  rw [linearity,hz R hR]

theorem equation_cost : (equationList jet cost).length = 395 ∧
    ((equationList jet cost).map (fun R => Focus.wideBits R + 9)).sum = 39077 := by
  decide +kernel

theorem outer_polynomial (V : Field) (hv : Focus.allowed V) :
    ∃ G : Biv, G ≠ 0 ∧ G.totalDegree ≤ 27 ∧ (∀ e, (G.coeff e).natAbs ≤ 2^3848) ∧
      Focus.fits G V jet cost := by
  apply polynomial_of_budget jet cost V hv
  rw [equation_cost.1, equation_cost.2]
  decide

end Erdos699.Peaks.Eight.Quint.Pencil.Outer
