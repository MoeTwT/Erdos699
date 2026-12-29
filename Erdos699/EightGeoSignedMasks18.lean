module

public import Erdos699.EightGenusLosses

/-!
# Finite choices of the two axis deficits

Sort the two families by their four-digit codes. The total remaining
intersection budget is at most 73, yielding only small individual losses.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Eighteen
open CutGrid
set_option Elab.async false
set_option maxHeartbeats 1800000

def losses73 : List Loss :=
  (((List.range 3).flatMap fun z =>
    (List.range 3).flatMap fun a =>
      (List.range 5).flatMap fun b =>
        (List.range 9).map fun c => Loss.mk z a b c)).filter (fun u => decide (u.cost ≤ 73))

def pairs73 (p : Pattern) : List (Loss × Loss) :=
  (losses73.product losses73).filter fun q =>
    decide (q.1.code ≤ q.2.code ∧ q.1.cost + q.2.cost ≤ p.w)

theorem mem_losses73 {u : Loss} (h : u.cost ≤ 73) : u ∈ losses73 := by
  rcases u with ⟨z,a,b,c⟩
  rw [losses73,List.mem_filter]
  refine ⟨?_,decide_eq_true h⟩
  simp only [Loss.cost] at h
  refine List.mem_flatMap.mpr ⟨z,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨c,List.mem_range.mpr (by omega),rfl⟩

theorem cover73 {N : ℕ} (p : Pattern) (hp : p.w ≤ 73) {L : List (Loss × Loss)}
    (h : pairs73 p = L) (hL : ∀ x ∈ L, Block N p x) : Complete N p := by
  intro μ u v ho hc
  have hb := hc.cap
  have hm : (u,v) ∈ pairs73 p := by
    rw [pairs73,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨mem_losses73 (by omega),mem_losses73 (by omega)⟩,decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [h] at hm
  exact hL (u,v) hm hc

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Eighteen
