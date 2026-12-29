module

public import Erdos699.EightGenusLosses

/-!
# Finite choices of the two axis deficits

Sort the two families by their four-digit codes. Each coefficient of the
remaining intersection budget bounds the corresponding individual loss.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.VariableLoss
open CutGrid
set_option Elab.async false
set_option maxHeartbeats 1800000

def choices (w : ℕ) : List Loss :=
  (((List.range (w/35+1)).flatMap fun z =>
    (List.range (w/26+1)).flatMap fun a =>
      (List.range (w/17+1)).flatMap fun b =>
        (List.range (w/9+1)).map fun c => Loss.mk z a b c)).filter (fun u => decide (u.cost ≤ w))

def pairs (p : Pattern) : List (Loss × Loss) :=
  ((choices p.w).product (choices p.w)).filter fun q =>
    decide (q.1.code ≤ q.2.code ∧ q.1.cost + q.2.cost ≤ p.w)

theorem mem_losses {w : ℕ} {u : Loss} (h : u.cost ≤ w) : u ∈ choices w := by
  rcases u with ⟨z,a,b,c⟩
  rw [choices,List.mem_filter]
  refine ⟨?_,decide_eq_true h⟩
  simp only [Loss.cost] at h
  refine List.mem_flatMap.mpr ⟨z,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨c,List.mem_range.mpr (by omega),rfl⟩

theorem coverAll {N : ℕ} (p : Pattern) {L : List (Loss × Loss)}
    (h : pairs p = L) (hL : ∀ x ∈ L, Block N p x) : Complete N p := by
  intro μ u v ho hc
  have hb := hc.cap
  have hm : (u,v) ∈ pairs p := by
    rw [pairs,List.mem_filter]
    exact ⟨List.mem_product.mpr ⟨mem_losses (w:=p.w) (by omega),mem_losses (w:=p.w) (by omega)⟩,decide_eq_true ⟨ho,by dsimp; omega⟩⟩
  rw [h] at hm
  exact hL (u,v) hm hc

end Erdos699.Peaks.Eight.Quint.Geo.Priced.VariableLoss
