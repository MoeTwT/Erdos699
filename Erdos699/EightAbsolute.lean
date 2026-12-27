module

public import Erdos699.EightAbsCount
public import Erdos699.EightAbsGap
import Erdos699.NineJointCapacity
public import Mathlib.Data.Set.Finite.Basic

/-!
# An absolute bound for exceptional rows of column eight

A finite set of rows with its own witness in each row has a bound
independent of both the row heights and the witnesses.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Finset Nine Slots

set_option maxHeartbeats 3000000
set_option maxRecDepth 60000
set_option synthInstance.maxSize 8192
set_option exponentiation.threshold 1000000

private theorem by_class {α β : Type} [DecidableEq α] [DecidableEq β]
    {s : Finset ℕ} {u : Finset α} {v : Finset β}
    (f : ℕ → α) (g : ℕ → β) (d e : ℕ)
    (hu : u.card ≤ d) (hv : v.card ≤ e)
    (hf : ∀ n ∈ s, f n ∈ u) (hg : ∀ n ∈ s, g n ∈ v)
    (hc : ∀ t : Finset ℕ, t ⊆ s → (∀ n ∈ t, ∀ m ∈ t, f n = f m ∧ g n = g m) →
      t.card ≤ 7) : s.card ≤ 7 * (d * e) := by
  let q := fun n => (f n,g n)
  have hq (n : ℕ) (hn : n ∈ s) : q n ∈ u ×ˢ v := mem_product.mpr ⟨hf n hn,hg n hn⟩
  have ht : (u ×ˢ v).card ≤ d * e := by rw [card_product]; exact Nat.mul_le_mul hu hv
  refine le_trans (card_le_mul_card_image_of_maps_to hq 7 ?_) (Nat.mul_le_mul_left _ ht)
  intro b _
  refine hc _ (filter_subset _ _) ?_
  intro n hn m hm
  have he : q n = q m := (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
  exact Prod.mk.inj he

/-- The number of rows in *any* finite set of exceptions is uniformly bounded. -/
theorem count_with_cover {s : Finset ℕ} (placements : List Quad) (d : ℕ)
    (hd : ∀ n ∈ s, (pairedProfile (levels n)).2.2 < d)
    (hc : ∀ n ∈ s, residues n 3 ∈ placements)
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ 7 * (placements.length * (9 * (9 * d))) := by
  refine by_class (u:=placements.toFinset) (v:=range 9 ×ˢ range 9 ×ˢ range d)
    (fun n => residues n 3) (fun n => pairedProfile (levels n)) placements.length (9 * (9 * d))
    placements.toFinset_card_le ?_ ?_ ?_ ?_
  · simp only [card_product,card_range,le_refl]
  · intro n hn
    exact List.mem_toFinset.mpr (hc n hn)
  · intro n hn
    obtain ⟨j,hij,hj,h⟩ := hbad n hn
    have hu := paired_profile_mem (paired_bounds hij hj h)
    simp only [mem_product, mem_range] at hu ⊢
    exact ⟨hu.1,hu.2.1,hd n hn⟩
  intro t hsub heq
  refine paired_chains_small ?_ ?_ ?_
  · intro n hn
    obtain ⟨j,hij,hj,_⟩ := hbad n (hsub hn)
    omega
  · intro n hn m hm hlt
    obtain ⟨j,hij,hj,h⟩ := hbad n (hsub hn)
    obtain ⟨k,hik,hk,h'⟩ := hbad m (hsub hm)
    have he : residues n 3 = residues m 3 := (heq n hn m hm).1
    exact growth_paired hij hj h hik hk h' hlt he (heq n hn m hm).2
  · intro n hn m hm r hr hl hu
    obtain ⟨j,hij,hj,h⟩ := hbad n (hsub hn)
    obtain ⟨k,hik,hk,h'⟩ := hbad m (hsub hm)
    have he : residues n 3 = residues m 3 := (heq n hn m hm).1
    have ht' : pairedProfile (levels n) = pairedProfile (levels m) := (heq n hn m hm).2
    exact abs_gap hij hj h hik hk h' he
      (paired_overlap (paired_bounds hij hj h) (paired_bounds hik hk h') ht') hr hl hu

/-- Absolute row count for the unique placement with a collision. -/
theorem repeated_count {s : Finset ℕ}
    (hr : ∀ n ∈ s, hasCollision (residues n 3))
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ 1701 := by
  refine count_with_cover [⟨2,1,1,0⟩] 3 ?_ ?_ hbad
  · intro n hn
    obtain ⟨j,hij,hj,h⟩ := hbad n hn
    have he := repeated_residues hij hj h (hr n hn) le_rfl (by decide)
    have h3 : n % 3^3 = 1 := congrArg Quad.b he
    have h5 : n % 5^3 = 1 := congrArg Quad.c he
    refine collision_profile (paired_bounds hij hj h) ?_
    have hp : top n 9 3 ∣ n-1 := h3 ▸ (abs_position hij hj h (p:=3) (by decide)).2
    have hq : top n 9 5 ∣ n-1 := h5 ▸ (abs_position hij hj h (p:=5) (by decide)).2
    have hl := collision_low (i:=9) (s:={3,5}) (by omega : 1 < n)
      (by decide : 0 < 1000000) (by decide)
      (by
        intro p ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl|rfl
        · exact hp
        · exact hq)
    simpa only [sum_insert (by decide : 3 ∉ ({5} : Finset ℕ)), sum_singleton, levels, Quad.pack] using hl
  intro n hn
  obtain ⟨j,hij,hj,h⟩ := hbad n hn
  exact List.mem_singleton.mpr (repeated_residues hij hj h (hr n hn) le_rfl (by decide))

theorem absolute_count {s : Finset ℕ}
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ 1701 + 7 * ((concentrated.length - 1) * 810) := by
  classical
  let P := fun n => hasCollision (residues n 3)
  let distinct := concentrated.filter fun w => !decide (hasCollision w)
  have hlen : distinct.length = concentrated.length - 1 := by
    unfold distinct
    decide +kernel
  rw [← card_filter_add_card_filter_not (s:=s) P, ← hlen]
  refine Nat.add_le_add (repeated_count (fun n hn => (mem_filter.mp hn).2)
    (fun n hn => hbad n (mem_filter.mp hn).1)) ?_
  refine count_with_cover distinct 10 ?_ ?_ (fun n hn => hbad n (mem_filter.mp hn).1)
  · intro n hn
    obtain ⟨j,hij,hj,h⟩ := hbad n (mem_filter.mp hn).1
    have hu := paired_profile_mem (paired_bounds hij hj h)
    simp only [mem_product, mem_range] at hu
    exact hu.2.2
  · intro n hn
    obtain ⟨j,hij,hj,h⟩ := hbad n (mem_filter.mp hn).1
    have hp : ¬hasCollision (residues n 3) := (mem_filter.mp hn).2
    exact List.mem_filter.mpr ⟨residues_mem hij hj h le_rfl (by decide), by simp [hp]⟩

end Erdos699.Peaks.Eight

namespace Erdos699
open Peaks.Eight

/-- Only finitely many rows can fail the original assertion with i=8. -/
theorem eight_exceptional_finite :
    {n : ℕ | ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)}.Finite := by
  by_contra h
  obtain ⟨s,hs,hc⟩ := Set.Infinite.exists_subset_card_eq h (1701 + 7 * ((concentrated.length - 1) * 810) + 1)
  have hu := absolute_count (s:=s) (fun _ hn => hs hn)
  exact (Nat.not_succ_le_self _) (hc ▸ hu)

/-- The exceptional rows have a common upper bound, with no claim of effectivity. -/
theorem eight_eventually :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j : ℕ, 8 < j → j ≤ n/2 →
      ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  obtain ⟨B,hB⟩ := eight_exceptional_finite.bddAbove
  refine ⟨B+1,fun n hn j hij hj => ?_⟩
  by_contra h
  exact (Nat.not_le_of_lt hn) (hB (show n ∈ {m : ℕ | ∃ k : ℕ, 8 < k ∧ k ≤ m/2 ∧
    ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k)} from ⟨j,hij,hj,h⟩))

end Erdos699
