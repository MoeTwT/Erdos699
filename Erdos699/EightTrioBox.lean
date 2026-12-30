module

public import Erdos699.EightTrioDefs
import all Erdos699.EightFocusBox
import all Erdos699.EightTangentBoxHeight
import Mathlib.Data.Nat.Log

/-! # Three directional contacts in degree 27

The tag 2 retains its meaning of an ordinary coefficient. Tags 0, 1 and
3 refer to the three directions, with 3 decoded as direction 2. This
lets all equations use the original linear functionals and height bounds.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Trio
open Finset MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 4000

def tags : List ℕ := [0,1,3]

def relabel (V : Field) : Field := fun t s u => V t s (min u 2)

def layer (t s k : ℕ) : List (ℕ × ℕ) :=
  if k < jet t s - cost t s then
    (List.range (k+1)).map fun i => (2,i)
  else
    tags.flatMap fun u => (List.range (jet t s-k)).map fun z => (u,z)

def equationList : List Row :=
  (List.range 8).flatMap fun t =>
    (List.range (t+1)).flatMap fun s =>
      (List.range (jet t s)).flatMap fun k =>
        (layer t s k).map fun w => (t,s,k,w)

private def equations : Finset Row := equationList.toFinset

private theorem mem_equations {t s k u z : ℕ} :
    (t,s,k,u,z) ∈ equations ↔ t < 8 ∧ s ≤ t ∧ k < jet t s ∧
      (if k < jet t s - cost t s then u = 2 ∧ z ≤ k else u ∈ tags ∧ z < jet t s-k) := by
  have h : (t,s,k,u,z) ∈ equations ↔
      t < 8 ∧ s ≤ t ∧ k < jet t s ∧ (u,z) ∈ layer t s k := by
    simp [equations, equationList, List.mem_flatMap, Nat.lt_succ_iff,
      and_assoc, and_left_comm, and_comm]
  rw [h, layer]
  split <;> simp [List.mem_flatMap, Nat.lt_succ_iff, eq_comm, and_comm]

private theorem matrix_bound {V : Field} (hv : allowed V)
    (d : Exp2) (hd : d ∈ indices 27) (R : Row) (hR : R ∈ equations) :
    (M (relabel V) d R).natAbs ≤ 2^(Focus.wideBits R) := by
  obtain ⟨t,s,k,u,z⟩ := R
  obtain ⟨ht,hs,_,_⟩ := mem_equations.mp hR
  unfold Focus.wideBits
  rw [Nat.log2_eq_log_two]
  refine le_trans ?_ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Focus.wideSize t k u)).le
  simp only [M, functional, Focus.wideSize, relabel]
  split
  · exact entry_bound hd hs k z
  exact Focus.wide_tangent_bound hd hs k z
    (hv t s (min u 2) ht hs (Nat.lt_succ_of_le (min_le_right _ _)))

theorem equation_cost : equationList.length = 394 ∧
    (equationList.map (fun R => Focus.wideBits R + 9)).sum = 43670 := by
  decide +kernel

private theorem fits_budget (L : List Row)
    (hc : L.length = 394 ∧ (L.map (fun R => Focus.wideBits R + 9)).sum = 43670) :
    (∑ R ∈ L.toFinset, (3848 + Focus.wideBits R + 9)) < 3848 * (indices 27).card := by
  have h₁ := (List.toFinset_card_le L).trans_eq hc.1
  have h₂ := (sum_list_bound L (fun R => Focus.wideBits R + 9)).trans_eq hc.2
  have h₃ : (indices 27).card = 406 := by rw [indices_card]; decide +kernel
  simp only [Nat.add_assoc, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at h₂ ⊢
  omega

private theorem direction_tag (u : ℕ) (hu : u < 3) :
    ∃ w ∈ tags, w ≠ 2 ∧ min w 2 = u := by
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl|rfl|rfl
  · exact ⟨0, by decide, by decide, rfl⟩
  · exact ⟨1, by decide, by decide, rfl⟩
  exact ⟨3, by decide, by decide, rfl⟩

private theorem all_layers {V : Field} {G : Biv}
    (h : ∀ R ∈ equations, functional (relabel V) R G = 0)
    (t s : ℕ) (ht : t < 8) (hs : s ≤ t) :
    (∀ k < jet t s - cost t s, ∀ i ≤ k, entry G t s k i = 0) ∧
    (∀ u < 3, contact G t s (jet t s) (V t s u)) := by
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
  obtain ⟨w,hw,hw2,hmin⟩ := direction_tag u hu
  have hm : (t,s,k,w,z) ∈ equations :=
    mem_equations.mpr ⟨ht,hs,hk,by rw [ite_eq_right hb]; exact ⟨hw,hz⟩⟩
  simpa only [functional,ite_eq_right hw2,relabel,hmin] using h _ hm

theorem trio_polynomial (V : Field) (hv : allowed V) :
    ∃ G : Biv, G ≠ 0 ∧ G.totalDegree ≤ 27 ∧ (∀ e, (G.coeff e).natAbs ≤ 2^3848) ∧
      ∀ t s : ℕ, t < 8 → s ≤ t →
        (∀ k < jet t s - cost t s, ∀ i ≤ k, entry G t s k i = 0) ∧
        (∀ u < 3, contact G t s (jet t s) (V t s u)) := by
  obtain ⟨a,⟨d,hd,hne⟩,hb,hz⟩ := row_dependence (indices 27) equations
    (r:=3848) (b:=9) Focus.wideBits (by rw [indices_card]; decide +kernel)
    (fits_budget equationList equation_cost) (M (relabel V)) (matrix_bound hv)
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

end Erdos699.Peaks.Eight.Quint.Pencil.Trio
