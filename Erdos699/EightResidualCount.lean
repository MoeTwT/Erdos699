module

public import Erdos699.EightCommonOverlapMixed
public import Erdos699.EightCommonOverlap2071
public import Erdos699.EightResidualGap
public import Erdos699.EightMixedCount

/-!
# Counting the rows in the two orders 2061 and 2071

For 2071 the overlap inequality holds for every pair of rows. For
2061 split at a single threshold on the exponent of 2. No bound on
the row numbers or common choice of the second index is assumed.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Residual
open Finset Nine
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000000000

private theorem one_group {s : Finset ℕ} {t : ℕ} (ht : t = 6 ∨ t = 7)
    (hr : ∀ n ∈ s, residues n 3 = ⟨2,0,t,1⟩)
    (he : t = 6 → ∀ n ∈ s, ∀ m ∈ s, (levels n).a < 533316 ↔ (levels m).a < 533316)
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ 7 := by
  refine MixedAbs.chain_small (by decide : 0 < 100)
    (by decide : 394*100^7 ≤ 259^7) ?_ ?_ hbad
  · intro n hn m hm hlt
    obtain ⟨j,hij,hj,h⟩ := hbad n hn
    obtain ⟨k,hik,hk,h'⟩ := hbad m hm
    have hn' : eitherOrder n := by
      rcases ht with rfl | rfl
      · exact Or.inl (hr n hn)
      · exact Or.inr (hr n hn)
    exact (same_gap hij hj h hik hk h' hlt hn' ((hr n hn).trans (hr m hm).symm)).trans
      (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  · intro n hn m hm
    obtain ⟨j,hij,hj,h⟩ := hbad n hn
    obtain ⟨k,hik,hk,h'⟩ := hbad m hm
    rcases ht with rfl | rfl
    · exact CommonPeaks.overlap2061 hij hj h (hr n hn) hik hk h' (hr m hm) (he rfl n hn m hm)
    · exact CommonPeaks.overlap2071 hij hj h (hr n hn) hik hk h' (hr m hm)

theorem count2071 {s : Finset ℕ} (hr : ∀ n ∈ s, residues n 3 = ⟨2,0,7,1⟩)
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ 7 :=
  one_group (Or.inr rfl) hr (by intro h; contradiction) hbad

theorem count2061 {s : Finset ℕ} (hr : ∀ n ∈ s, residues n 3 = ⟨2,0,6,1⟩)
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ 14 := by
  let f := fun n => (levels n).a < 533316
  rw [← card_filter_add_card_filter_not (s:=s) f]
  refine Nat.add_le_add (show (s.filter f).card ≤ 7 from ?_)
    (show (s.filter (fun n => ¬ f n)).card ≤ 7 from ?_)
  · exact one_group (Or.inl rfl) (fun n hn => hr n (mem_filter.mp hn).1)
      (fun _ _ hn _ hm => iff_of_true (mem_filter.mp hn).2 (mem_filter.mp hm).2)
      (fun n hn => hbad n (mem_filter.mp hn).1)
  · exact one_group (Or.inl rfl) (fun n hn => hr n (mem_filter.mp hn).1)
      (fun _ _ hn _ hm => iff_of_false (mem_filter.mp hn).2 (mem_filter.mp hm).2)
      (fun n hn => hbad n (mem_filter.mp hn).1)

private theorem mixed_group {s : Finset ℕ}
    (hr : ∀ n ∈ s, eitherOrder n)
    (he : ∀ n ∈ s, ∀ m ∈ s, (levels n).a < 533316 ↔ (levels m).a < 533316)
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ 8 := by
  refine MixedAbs.chain_small (by decide : 0 < 9) (by decide : 394*9^8 ≤ 19^8) ?_ ?_ hbad
  · intro n hn m hm hlt
    obtain ⟨j,hij,hj,h⟩ := hbad n hn
    obtain ⟨k,hik,hk,h'⟩ := hbad m hm
    exact (gap hij hj h hik hk h' hlt (hr n hn) (hr m hm)).trans
      (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  · intro n hn m hm
    obtain ⟨j,hij,hj,h⟩ := hbad n hn
    obtain ⟨k,hik,hk,h'⟩ := hbad m hm
    exact CommonPeaks.overlap_mixed hij hj h (hr n hn) hik hk h' (hr m hm) (he n hn m hm)

/-- Both orders together require just two classes, even when the
    second indices differ and the positions alternate along the chain. -/
theorem count_both {s : Finset ℕ} (hr : ∀ n ∈ s, eitherOrder n)
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ 16 := by
  let f := fun n => (levels n).a < 533316
  rw [← card_filter_add_card_filter_not (s:=s) f]
  refine Nat.add_le_add (show (s.filter f).card ≤ 8 from ?_)
    (show (s.filter (fun n => ¬ f n)).card ≤ 8 from ?_)
  · exact mixed_group (fun n hn => hr n (mem_filter.mp hn).1)
      (fun _ hn _ hm => iff_of_true (mem_filter.mp hn).2 (mem_filter.mp hm).2)
      (fun n hn => hbad n (mem_filter.mp hn).1)
  · exact mixed_group (fun n hn => hr n (mem_filter.mp hn).1)
      (fun _ hn _ hm => iff_of_false (mem_filter.mp hn).2 (mem_filter.mp hm).2)
      (fun n hn => hbad n (mem_filter.mp hn).1)

end Erdos699.Peaks.Eight.Residual
