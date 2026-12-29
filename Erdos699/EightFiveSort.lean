module

public import Erdos699.EightFiveRoots
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Finset.Card

/-! # Sorting the roots of a split vertical restriction

Expand each label with its multiplicity, sort the multiset and retain
both the original multiplicities and the factored value at every integer.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open Finset

set_option Elab.async false
set_option maxHeartbeats 700000

private theorem five_distinct {a b c d e : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) :
    (Roots.mk a b c d e).count = [a,b,c,d,e].toFinset.card := by
  simp only [Roots.count, List.toFinset_cons, List.toFinset_nil, card_insert_eq_ite,
    mem_insert, notMem_empty, or_false, ite_false, card_empty]
  simp only [show (a = b ∨ a = c ∨ a = d ∨ a = e) ↔ a = b by omega,
    show (b = c ∨ b = d ∨ b = e) ↔ b = c by omega, show (c = d ∨ c = e) ↔ c = d by omega]
  split_ifs <;> rfl

private theorem expand_roots {T : Finset ℕ} {m : ℕ → ℕ} (hs : ∑ s ∈ T, m s = 5) :
    ∃ R : Roots, R.labels.Pairwise (· ≤ ·) ∧
      ∀ s : ℕ, R.labels.count s = if s ∈ T then m s else 0 := by
  let M := ∑ s ∈ T, Multiset.replicate (m s) s
  have hlen : (M.sort (· ≤ ·)).length = 5 := by
    simpa only [M, Multiset.length_sort, Multiset.card_sum, Multiset.card_replicate] using hs
  obtain ⟨a, l, he, hl⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨b, c, d, e, rfl⟩ := List.length_eq_four.mp hl
  let R := Roots.mk a b c d e
  have hr : R.labels = M.sort (· ≤ ·) := he
  refine ⟨R, hr.symm ▸ Multiset.pairwise_sort M (· ≤ ·), ?_⟩
  intro s
  rw [hr, ← Multiset.coe_count, Multiset.sort_eq]
  simp only [M, Multiset.count_sum', Multiset.count_replicate, sum_ite_eq']

/-- The sorted roots encode the split restriction, the size of its label
set, and the precise order prescribed at every nonnegative integer. -/
theorem sorted_roots {T : Finset ℕ} {t : ℕ} {m : ℕ → ℕ}
    (hc : 2 ≤ T.card) (ht : ∀ s ∈ T, s ≤ t) (hm : ∀ s ∈ T, 0 < m s)
    (hs : ∑ s ∈ T, m s = 5) :
    ∃ R : Roots, R.sorted t ∧ R.count = T.card ∧
      (∀ y : ℤ, R.val y = ∏ s ∈ T, (y-(s:ℤ))^(m s)) ∧
      ∀ s : ℕ, R.labels.count s = if s ∈ T then m s else 0 := by
  obtain ⟨R, hp, hcount⟩ := expand_roots hs
  have heq : R.labels.toFinset = T := by
    ext s
    rw [List.mem_toFinset, ← List.count_pos_iff, hcount]
    by_cases h : s ∈ T
    · exact iff_of_true (by rw [ite_eq_left h]; exact hm s h) h
    · simp [h]
  have hchain : R.a ≤ R.b ∧ R.b ≤ R.c ∧ R.c ≤ R.d ∧ R.d ≤ R.e := by
    simp [Roots.labels, List.pairwise_cons] at hp
    omega
  obtain ⟨hab, hbc, hcd, hde⟩ := hchain
  have hsize : R.count = T.card :=
    (five_distinct hab hbc hcd hde).trans (congrArg Finset.card heq)
  refine ⟨R, ⟨hab, hbc, hcd, hde, ?_, ?_⟩, hsize, ?_, hcount⟩
  · exact ht _ (by rw [← heq]; simp [Roots.labels])
  · rw [← hsize] at hc
    by_contra h
    simp [Roots.count, show R.a = R.b by omega, show R.b = R.c by omega,
      show R.c = R.d by omega, show R.d = R.e by omega] at hc
  · intro y
    calc
      R.val y = (R.labels.map (fun s : ℕ => y - (s:ℤ))).prod := by
        simp [Roots.val, Roots.labels, mul_assoc]
      _ = _ := by
        rw [prod_list_map_count, heq]
        apply prod_congr rfl
        intro s hs
        rw [hcount, ite_eq_left hs]

end Erdos699.Peaks.Eight.Quint
