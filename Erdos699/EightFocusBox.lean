module

public import Erdos699.EightFocusDefs
import all Erdos699.EightTangentBoxHeight
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Bounds

/-! # Simultaneous contacts on fourteen cells

At every cell the layers below jet - cost vanish identically. The
remaining layers impose contacts along the two prescribed directions.
Outside the fourteen cells cost is zero, so no directions are needed.
Only the directional layers pay for the forty-bit bound on each coordinate.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Focus
open Finset MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 4000

def wide (v : Dir) : Prop := 0 < v.1 ∧ v.1 ≤ 2^40 ∧ v.2 ≤ 2^40

def allowed (V : Field) : Prop :=
  ∀ t s u : ℕ, t < 8 → s ≤ t → u < 2 → wide (V t s u)

def layer (t s k : ℕ) : List (ℕ × ℕ) :=
  if k < jet t s - cost t s then
    (List.range (k+1)).map fun i => (2,i)
  else
    (List.range 2).flatMap fun u => (List.range (jet t s-k)).map fun z => (u,z)

def equationList : List Row :=
  (List.range 8).flatMap fun t =>
    (List.range (t+1)).flatMap fun s =>
      (List.range (jet t s)).flatMap fun k =>
        (layer t s k).map fun w => (t,s,k,w)

private def equations : Finset Row := equationList.toFinset

private theorem mem_equations {t s k u z : ℕ} :
    (t,s,k,u,z) ∈ equations ↔ t < 8 ∧ s ≤ t ∧ k < jet t s ∧
      (if k < jet t s - cost t s then u = 2 ∧ z ≤ k else u < 2 ∧ z < jet t s-k) := by
  have h : (t,s,k,u,z) ∈ equations ↔
      t < 8 ∧ s ≤ t ∧ k < jet t s ∧ (u,z) ∈ layer t s k := by
    simp [equations, equationList, List.mem_flatMap, Nat.lt_succ_iff,
      and_assoc, and_left_comm, and_comm]
  rw [h, layer]
  split <;> simp [List.mem_flatMap, Nat.lt_succ_iff, eq_comm, and_comm]

def wideSize (t k u : ℕ) : ℕ :=
  if u = 2 then (t+1)^27 else (k+1)*((t+1)^27 * (2^41)^k)

def wideBits (R : Row) : ℕ := (wideSize R.1 R.2.2.1 R.2.2.2.1).log2 + 1

private theorem wide_tangent_bound {d : Exp2} (hd : d ∈ indices 27) {t s : ℕ} (hs : s ≤ t)
    (k z : ℕ) {v : Dir} (hv : wide v) :
    (tangent (monomial d 1) t s k v z).natAbs ≤ (k+1)*((t+1)^27 * (2^41)^k) := by
  unfold tangent
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range (k+1), (t+1)^27 * (2^41)^k := by
      apply sum_le_sum
      intro i hi
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
      rw [Nat.mul_assoc _ (v.1^_), Nat.mul_assoc _ (i.choose z),
        show (2:ℕ)^41 = 2*(2^40) by decide, mul_pow]
      refine Nat.mul_le_mul (entry_bound hd hs k i) (Nat.mul_le_mul
        ((Nat.choose_le_two_pow i z).trans (Nat.pow_le_pow_right (by decide) hi')) ?_)
      refine (Nat.mul_le_mul (Nat.pow_le_pow_left hv.2.1 (k-i))
        (Nat.pow_le_pow_left hv.2.2 (i-z))).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_id]

private theorem matrix_bound {V : Field} (hv : allowed V)
    (d : Exp2) (hd : d ∈ indices 27) (R : Row) (hR : R ∈ equations) :
    (M V d R).natAbs ≤ 2^(wideBits R) := by
  obtain ⟨t,s,k,u,z⟩ := R
  obtain ⟨ht,hs,_,h⟩ := mem_equations.mp hR
  unfold wideBits
  rw [Nat.log2_eq_log_two]
  refine le_trans ?_ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (wideSize t k u)).le
  simp only [M, functional, wideSize]
  split
  · exact entry_bound hd hs k z
  next hne =>
    have hu : u < 2 := by
      split at h
      · exact False.elim (hne h.1)
      · exact h.1
    exact wide_tangent_bound hd hs k z (hv t s u ht hs hu)

theorem equation_cost : equationList.length = 396 ∧
    (equationList.map (fun R => wideBits R + 9)).sum = 38303 := by
  decide +kernel

private theorem fits_budget (L : List Row)
    (hc : L.length = 396 ∧ (L.map (fun R => wideBits R + 9)).sum = 38303) :
    (∑ R ∈ L.toFinset, (3848 + wideBits R + 9)) < 3848 * (indices 27).card := by
  have h₁ := (List.toFinset_card_le L).trans_eq hc.1
  have h₂ := (sum_list_bound L (fun R => wideBits R + 9)).trans_eq hc.2
  have h₃ : (indices 27).card = 406 := by rw [indices_card]; decide +kernel
  simp only [Nat.add_assoc, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at h₂ ⊢
  omega

private theorem all_layers {V : Field} {G : Biv}
    (h : ∀ R ∈ equations, functional V R G = 0)
    (t s : ℕ) (ht : t < 8) (hs : s ≤ t) :
    (∀ k < jet t s - cost t s, ∀ i ≤ k, entry G t s k i = 0) ∧
    (∀ u < 2, contact G t s (jet t s) (V t s u)) := by
  have low (k : ℕ) (hk : k < jet t s - cost t s) (i : ℕ) (hi : i ≤ k) :
      entry G t s k i = 0 := by
    have hm : (t,s,k,2,i) ∈ equations :=
      mem_equations.mpr ⟨ht,hs,hk.trans_le (Nat.sub_le _ _),
        by rw [ite_eq_left hk]; exact ⟨rfl,hi⟩⟩
    simpa only [functional,ite_true] using h _ hm
  refine ⟨low,?_⟩
  intro u hu k hk z hz
  by_cases hb : k < jet t s - cost t s
  · apply sum_eq_zero
    intro i hi
    rw [low k hb i (Nat.le_of_lt_succ (mem_range.mp hi)),zero_mul,zero_mul,zero_mul]
  have hm : (t,s,k,u,z) ∈ equations :=
    mem_equations.mpr ⟨ht,hs,hk,by rw [ite_eq_right hb]; exact ⟨hu,hz⟩⟩
  simpa only [functional,ite_eq_right hu.ne] using h _ hm

theorem focus_polynomial (V : Field) (hv : allowed V) :
    ∃ G : Biv, G ≠ 0 ∧ G.totalDegree ≤ 27 ∧ (∀ e, (G.coeff e).natAbs ≤ 2^3848) ∧
      ∀ t s : ℕ, t < 8 → s ≤ t →
        (∀ k < jet t s - cost t s, ∀ i ≤ k, entry G t s k i = 0) ∧
        (∀ u < 2, contact G t s (jet t s) (V t s u)) := by
  obtain ⟨a,⟨d,hd,hne⟩,hb,hz⟩ := row_dependence (indices 27) equations
    (r:=3848) (b:=9) wideBits (by rw [indices_card]; decide +kernel)
    (fits_budget equationList equation_cost) (M V) (matrix_bound hv)
  refine ⟨multiplier (indices 27) a,?_,?_,?_,all_layers (V:=V) fun R hR => ?_⟩
  · intro he
    have h := coeff_multiplier (indices 27) a d
    rw [he,ite_eq_left hd] at h
    exact hne h.symm
  · apply totalDegree_finsetSum_le
    intro e he
    refine (totalDegree_monomial_le ..).trans ?_
    change e.sum (fun _ k => k) ≤ 27
    rw [exp_sum]
    exact mem_indices.mp he
  · intro e
    rw [coeff_multiplier]
    split
    next he => exact hb e he
    exact Nat.zero_le _
  rw [linearity,hz R hR]

end Erdos699.Peaks.Eight.Quint.Pencil.Focus
