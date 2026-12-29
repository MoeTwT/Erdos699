module

public import Erdos699.Eight025Reduced

/-!
# Retaining a prescribed point in a smaller configuration

Leave every free row unchanged. On each occupied row choose a single
point, using the prescribed label if this is its row. Both axis counts
can only decrease, and the same polynomial still vanishes throughout.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Finset

set_option Elab.async false

theorem Configuration.select {S : ℕ → Finset ℕ} (h : Configuration S)
    {t s : ℕ} (ht : t < 8) (hs : s ∈ S t) :
    ∃ T : ℕ → Finset ℕ, Configuration T ∧
      (∀ u ∈ ({3,4,6,7} : Finset ℕ), T u = S u) ∧
      (∀ u ∈ ({0,1,2,5} : Finset ℕ), (T u).card = 1) ∧ s ∈ T t := by
  have pick (u : ℕ) : ∃ v, (u < 8 → v ∈ S u) ∧ (u = t → v = s) := by
    by_cases he : u = t
    · subst u
      exact ⟨s,fun _ => hs,fun _ => rfl⟩
    by_cases hu : u < 8
    · obtain ⟨v,hv⟩ := h.nonempty u hu
      exact ⟨v,fun _ => hv,fun e => False.elim (he e)⟩
    exact ⟨s,fun e => False.elim (hu e),fun _ => rfl⟩
  let f := fun u => Classical.choose (pick u)
  have hf (u : ℕ) : (u < 8 → f u ∈ S u) ∧ (u = t → f u = s) :=
    Classical.choose_spec (pick u)
  let T := fun u => if u ∈ ({3,4,6,7} : Finset ℕ) then S u else {f u}
  have free (u : ℕ) (hu : u ∈ ({3,4,6,7} : Finset ℕ)) : T u = S u :=
    ite_eq_left hu
  have sub (u : ℕ) (hu : u < 8) : T u ⊆ S u := by
    unfold T
    split
    · exact Subset.refl _
    exact singleton_subset_iff.mpr ((hf u).1 hu)
  have one (u : ℕ) (hu : u ∈ ({0,1,2,5} : Finset ℕ)) : (T u).card = 1 := by
    have hn : u ∉ ({3,4,6,7} : Finset ℕ) := by
      simp only [mem_insert,mem_singleton] at hu ⊢
      omega
    simp only [T,ite_eq_right hn,card_singleton]
  have fixed : s ∈ T t := by
    have hft := (hf t).1 ht
    unfold T
    split
    · rwa [(hf t).2 rfl] at hft
    exact mem_singleton.mpr ((hf t).2 rfl).symm
  refine ⟨T,⟨?_,?_,?_,?_,?_,?_⟩,free,one,fixed⟩
  · exact fun u hu v hv => h.grid u hu v (sub u hu hv)
  · intro u hu
    unfold T
    split
    · exact h.nonempty u hu
    exact singleton_nonempty _
  · intro u hu
    rw [free u hu]
    exact h.sizes u hu
  · rw [free 3 (by decide),free 4 (by decide),free 6 (by decide),free 7 (by decide)]
    exact h.total
  · intro a ha
    obtain ⟨h1,h2⟩ := h.axes a ha
    constructor
    · refine le_trans (card_le_card ?_) h1
      intro u hu
      obtain ⟨hr,hv⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hr,sub u (mem_range.mp hr) hv⟩
    refine le_trans (card_le_card ?_) h2
    intro u hu
    obtain ⟨hr,v,hv,he⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hr,v,sub u (mem_range.mp hr) hv,he⟩
  · obtain ⟨P,hk,hz⟩ := h.curve
    exact ⟨P,hk,fun u hu v hv => hz u hu v (sub u hu hv)⟩

end Erdos699.Peaks.Eight.Quartic025
