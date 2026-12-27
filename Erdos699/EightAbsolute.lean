module

public import Erdos699.EightAbsCount
public import Erdos699.EightAbsGap
public import Mathlib.Data.Set.Finite.Basic

/-!
# An absolute bound for exceptional rows of column eight

A finite set of rows with its own witness in each row has a bound
independent of both the row heights and the witnesses.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Finset Nine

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
      t.card ≤ 14) : s.card ≤ 14 * (d * e) := by
  let q := fun n => (f n,g n)
  have hq (n : ℕ) (hn : n ∈ s) : q n ∈ u ×ˢ v := mem_product.mpr ⟨hf n hn,hg n hn⟩
  have ht : (u ×ˢ v).card ≤ d * e := by rw [card_product]; exact Nat.mul_le_mul hu hv
  refine le_trans (card_le_mul_card_image_of_maps_to hq 14 ?_) (Nat.mul_le_mul_left _ ht)
  intro b _
  refine hc _ (filter_subset _ _) ?_
  intro n hn m hm
  have he : q n = q m := (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
  exact Prod.mk.inj he

/-- The number of rows in *any* finite set of exceptions is uniformly bounded. -/
theorem count_with_cover {s : Finset ℕ} (placements : List Quad)
    (hc : ∀ n ∈ s, residues n 3 ∈ placements)
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ 14 * (placements.length * 1200) := by
  refine by_class (u:=placements.toFinset) (v:=range 10 ×ˢ range 12 ×ˢ range 10)
    (fun n => residues n 3) (fun n => pairedProfile (levels n)) placements.length (1200)
    placements.toFinset_card_le ?_ ?_ ?_ ?_
  · simp only [card_product,card_range]
    decide
  · intro n hn
    exact List.mem_toFinset.mpr (hc n hn)
  · intro n hn
    obtain ⟨j,hij,hj,h⟩ := hbad n hn
    exact paired_profile_mem (paired_bounds hij hj h)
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

theorem absolute_count {s : Finset ℕ}
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ 14 * (concentrated.length * 1200) := by
  refine count_with_cover concentrated ?_ hbad
  intro n hn
  obtain ⟨j,hij,hj,h⟩ := hbad n hn
  exact residues_mem hij hj h le_rfl (by decide)

end Erdos699.Peaks.Eight

namespace Erdos699
open Peaks.Eight

/-- Only finitely many rows can fail the original assertion with i=8. -/
theorem eight_exceptional_finite :
    {n : ℕ | ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)}.Finite := by
  by_contra h
  obtain ⟨s,hs,hc⟩ := Set.Infinite.exists_subset_card_eq h (14 * (concentrated.length * 1200) + 1)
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
