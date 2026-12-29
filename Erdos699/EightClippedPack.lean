module

public import Erdos699.EightClippedPlans
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Matching lists of orders to marked positions

Order the marked positions by their required multiplicities. A collection
of lists covering these values gives genuine interpolation orders via
the index of each marked position in the ordered list.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
open Finset Nine Solo ShortSpan Geo
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def Plan.positions (w : Plan) (U : Mask) : List GridPt :=
  (CutGrid.pts.filter fun p => decide (p.2 ∈ U p.1)).mergeSort
    (fun p q => decide (w.order p ≤ w.order q))

def Plan.sorted (w : Plan) (U : Mask) := (w.positions U).map w.order

def Packed (x : List ℕ) (ms : List (List ℕ)) : Bool :=
  (ms.all fun m => decide ((∑ i ∈ range x.length, m.getD i 0 * (m.getD i 0+1) / 2) ≤ 460)) &&
  ((List.range x.length).all fun i => decide (x.getD i 0 ≤ (ms.map fun m => m.getD i 0).sum))

private theorem listed : CutGrid.pts.toFinset = triangleGrid := by decide +kernel

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hc : strongCount n j ≤ 25)
include hij hj hbad hr hc

omit hr hc in
private theorem listed_at (w : Plan) (p : GridPt) (hp : p ∈ points n j) :
    p ∈ w.positions (strongMarks n j) := by
  obtain ⟨ht,hs⟩ := mem_points.mp hp
  unfold Plan.positions
  refine (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_filter.mpr ⟨?_,decide_eq_true hs⟩)
  rw [← List.mem_toFinset,listed,triangleGrid]
  exact mem_image.mpr ⟨⟨p.1,p.2⟩,mem_sigma.mpr
    ⟨mem_range.mpr ht,strong_sub_grid hij hj hbad ht hs⟩,rfl⟩

theorem packed29 (w : Plan) (ms : List (List ℕ))
    (ht : Packed (w.sorted (strongMarks n j)) ms = true)
    {L : ℕ} (hfee : w.fee (strongMarks n j) ≤ L) :
    w.target29 ms.length L ≤ w.r 5*(levels n).a + w.r 1*(levels n).b +
      w.r 0*(levels n).c + w.r 2*(levels n).d := by
  let V := w.positions (strongMarks n j)
  let f := fun p : GridPt => V.idxOf p
  let lift := fun (m : List ℕ) (p : GridPt) => m.getD (f p) 0
  have hv (p) (hp : p ∈ points n j) : p ∈ V := listed_at hij hj hbad w p hp
  have hl (p) (hp : p ∈ points n j) : f p < (w.sorted (strongMarks n j)).length := by
    rw [Plan.sorted,List.length_map]
    exact List.idxOf_lt_length_iff.mpr (hv p hp)
  have hi : Set.InjOn f ↑(points n j) := by
    intro p hp q _ he
    exact (List.idxOf_inj (hv p hp)).mp he
  have hs : (points n j).image f ⊆ range (w.sorted (strongMarks n j)).length := by
    intro i h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (hl p hp)
  obtain ⟨ht₁,ht₂⟩ := Bool.and_eq_true_iff.mp ht
  rw [← List.length_map (f:=lift) (as:=ms)]
  refine blended29 hij hj hbad hr hc w (ms.map lift) ?_ ?_ hfee
  · intro m hm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    have hb := of_decide_eq_true (List.all_eq_true.mp ht₁ a ha)
    have hd := sum_le_sum_of_subset_of_nonneg
      (f:=fun i => a.getD i 0 * (a.getD i 0 + 1) / 2) hs (fun _ _ _ => Nat.zero_le _)
    rw [sum_image hi] at hd
    exact hd.trans hb
  · intro p hp
    have hb := of_decide_eq_true
      (List.all_eq_true.mp ht₂ (f p) (List.mem_range.mpr (hl p hp)))
    have hg : (w.sorted (strongMarks n j)).getD (f p) 0 = w.order p := by
      change (V.map w.order).getD (V.idxOf p) 0 = w.order p
      simp [List.getD_eq_getElem?_getD,List.getElem?_idxOf (hv p hp)]
    rw [hg] at hb
    rw [List.map_map]
    exact hb

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
