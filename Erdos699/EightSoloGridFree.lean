module

public import Erdos699.Eight025Kept
public import Erdos699.EightJointColumns

/-!
# A unit triangle on the four free rows

If a row contains no adjacent marks, two copies of its labels, shifted
one place apart, fit in the row's interior after removing the endpoints.
All four free rows together then have at most thirteen labels. Equality
would force at least six endpoint incidences there. Rows zero and one
supply three more, violating the two quartic axis bounds.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm.SoloGrid
open Finset ShortSpan Quartic025

set_option Elab.async false
set_option maxHeartbeats 1500000

private def edges (t : ℕ) (S : Finset ℕ) : ℕ :=
  (if 0 ∈ S then 1 else 0) + (if t ∈ S then 1 else 0)

private theorem independent_row {t : ℕ} {S : Finset ℕ}
    (hg : ∀ s ∈ S, s ≤ t) (ha : ∀ s ∈ S, s+1 ∉ S) :
    2*S.card ≤ t + edges t S ∧ 2*S.card ≤ t+2 := by
  let T := (S.erase t).image (fun x => x+1)
  have hd : Disjoint (S.erase 0) T := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
    exact ha y (mem_of_mem_erase hy) (mem_of_mem_erase hx)
  have hs : S.erase 0 ∪ T ⊆ Icc 1 t := by
    intro x hx
    rcases mem_union.mp hx with hm|hm
    · obtain ⟨hne,hm⟩ := mem_erase.mp hm
      exact mem_Icc.mpr ⟨by omega,hg _ hm⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    have := hg _ hy
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hcard := card_le_card hs
  have he : T.card = (S.erase t).card := card_image_of_injective _ (fun _ _ he => by omega)
  rw [card_union_of_disjoint hd,he,Nat.card_Icc,card_erase_eq_ite,card_erase_eq_ite] at hcard
  unfold edges
  split_ifs at * <;> omega

private theorem endpoint_limit {S : ℕ → Finset ℕ} (hc : Configuration S) :
    edges 3 (S 3) + edges 4 (S 4) + edges 6 (S 6) + edges 7 (S 7) ≤ 5 := by
  obtain ⟨hx,hy⟩ := hc.axes 0 (by decide)
  have hs : (∑ t ∈ range 8, edges t (S t)) ≤ 8 := by
    have he : ((range 8).filter fun t => ∃ s ∈ S t, s+0=t) =
        ((range 8).filter fun t => t ∈ S t) := by ext t; simp
    rw [he] at hy
    rw [card_filter] at hx hy
    simp only [edges,sum_add_distrib]
    exact Nat.add_le_add hx hy
  have h0 : edges 0 (S 0) = 2 := by
    obtain ⟨s,h⟩ := hc.nonempty 0 (by decide)
    have he := hc.grid 0 (by decide) s h
    rw [show s = 0 by omega] at h
    simp [edges,h]
  have h1 : 1 ≤ edges 1 (S 1) := by
    obtain ⟨s,h⟩ := hc.nonempty 1 (by decide)
    have he := hc.grid 1 (by decide) s h
    have : 0 ∈ S 1 ∨ 1 ∈ S 1 := by
      rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
      · exact Or.inl h
      exact Or.inr h
    rcases this with h1|h1 <;> simp [edges,h1]
  simp only [sum_range_succ,sum_range_zero,zero_add] at hs
  omega

theorem free_adjacent {n j : ℕ} (h : Fails n j) (hr : Three.placement (residues n 3)) :
    ∃ t ∈ ({3,4,6,7} : Finset ℕ), ∃ s ∈ marks n j t, s+1 ∈ marks n j t := by
  by_contra! ha
  have hb (t : ℕ) (ht : t ∈ ({3,4,6,7} : Finset ℕ)) :=
    independent_row (t:=t) (S:=marks n j t)
      (fun _ hs => mark_le h.1 h.2.1 h.2.2 (by simp at ht; omega) hs) (ha t ht)
  have h3 := hb 3 (by decide)
  have h4 := hb 4 (by decide)
  have h6 := hb 6 (by decide)
  have h7 := hb 7 (by decide)
  have hl := thirteen_free h.1 h.2.1 h.2.2 hr
  have he := endpoint_limit (configuration_of_thirteen h.1 h.2.1 h.2.2 hr (by omega))
  rw [kept_free (t:=3) (by decide), kept_free (t:=4) (by decide),
    kept_free (t:=6) (by decide), kept_free (t:=7) (by decide)] at he
  omega

/-- The three marks are on a pair of adjacent free rows, whose heights
differ by one. Their two-dimensional lattice determinant is a unit. -/
theorem free_triangle {n j : ℕ} (h : Fails n j) (hr : Three.placement (residues n 3)) :
    ∃ t ∈ ({3,4,6,7} : Finset ℕ), ∃ u ∈ ({3,4,6,7} : Finset ℕ),
      ∃ s ∈ marks n j t, ∃ v ∈ marks n j u, s+1 ∈ marks n j t ∧
        ((u:ℤ) - t).natAbs = 1 := by
  obtain ⟨t,ht,s,hs,hs'⟩ := free_adjacent h hr
  have hu : ∃ u ∈ ({3,4,6,7} : Finset ℕ), ((u:ℤ) - t).natAbs = 1 := by
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact ⟨4,by decide,by decide⟩
    · exact ⟨3,by decide,by decide⟩
    · exact ⟨7,by decide,by decide⟩
    exact ⟨6,by decide,by decide⟩
  obtain ⟨u,hu,he⟩ := hu
  obtain ⟨v,hv⟩ := card_pos.mp (one_mark h.1 h.2.1 h.2.2 (t:=u) (by simp at hu; omega))
  exact ⟨t,ht,u,hu,s,hs,v,hv,hs',he⟩

/-- No proper integral affine sublattice contains the free marks alone. -/
theorem free_saturated {n j : ℕ} (h : Fails n j) (hr : Three.placement (residues n 3))
    {a b c m : ℤ}
    (hc : ∀ t ∈ ({3,4,6,7} : Finset ℕ), ∀ s ∈ marks n j t, m ∣ a*t+b*s+c) :
    m ∣ a ∧ m ∣ b ∧ m ∣ c := by
  obtain ⟨t,ht,u,hu,s,hs,v,hv,hs',he⟩ := free_triangle h hr
  have hb : m ∣ b := by
    convert dvd_sub (hc t ht _ hs') (hc t ht _ hs) using 1
    push_cast
    ring
  have hr1 : m ∣ a*t+c := by
    convert dvd_sub (hc t ht _ hs) (dvd_mul_of_dvd_left hb (s:ℤ)) using 1
    ring
  have hr2 : m ∣ a*u+c := by
    convert dvd_sub (hc u hu _ hv) (dvd_mul_of_dvd_left hb (v:ℤ)) using 1
    ring
  have ha : m ∣ a := by
    have hd := dvd_sub hr2 hr1
    rw [add_sub_add_right_eq_sub, ← mul_sub] at hd
    rcases (show (u:ℤ) - t = 1 ∨ (u:ℤ) - t = -1 by omega) with he'|he' <;>
      simpa [he'] using hd
  exact ⟨ha,hb,(dvd_add_right (dvd_mul_of_dvd_left ha (t:ℤ))).mp hr1⟩

end Erdos699.Peaks.Eight.JointForm.SoloGrid
