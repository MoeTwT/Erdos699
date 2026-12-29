module

public import Erdos699.EightGenusFrame

/-!
# Finite choices of the two axis deficits

Sort the two families by their four-digit codes. The total remaining
intersection budget is at most 56, yielding only small individual losses.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced
open CutGrid
set_option Elab.async false
set_option maxHeartbeats 1800000

def losses : List Loss :=
  (((List.range 2).flatMap fun z =>
    (List.range 3).flatMap fun a =>
      (List.range 4).flatMap fun b =>
        (List.range 7).map fun c => Loss.mk z a b c)).filter (fun u => decide (u.cost ≤ 56))

def pairs (p : Pattern) : List (Loss × Loss) :=
  (losses.product losses).filter fun q =>
    decide (q.1.code ≤ q.2.code ∧ q.1.cost + q.2.cost ≤ p.w)

theorem mem_losses {u : Loss} (h : u.cost ≤ 56) : u ∈ losses := by
  rcases u with ⟨z,a,b,c⟩
  rw [losses,List.mem_filter]
  refine ⟨?_,decide_eq_true h⟩
  simp only [Loss.cost] at h
  refine List.mem_flatMap.mpr ⟨z,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨c,List.mem_range.mpr (by omega),rfl⟩

def Block (N : ℕ) (p : Pattern) (x : Loss × Loss) : Prop :=
  ∀ {μ : GridPt → ℕ}, Conditions N μ p x.1 x.2 → False

def Complete (N : ℕ) (p : Pattern) : Prop :=
  ∀ {μ : GridPt → ℕ} {u v : Loss}, u.code ≤ v.code → Conditions N μ p u v → False

theorem cover {N : ℕ} (p : Pattern) (hp : p.w ≤ 56) {L : List (Loss × Loss)}
    (h : pairs p = L) (hL : ∀ x ∈ L, Block N p x) : Complete N p := by
  intro μ u v ho hc
  have hb := hc.cap
  have hm : (u,v) ∈ pairs p := by
    rw [pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨mem_losses (by omega),mem_losses (by omega)⟩,decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [h] at hm
  exact hL (u,v) hm hc

end Erdos699.Peaks.Eight.Quint.Geo.Priced
