module

public import Erdos699.EightProfileBudget
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Summing the individual bounds

The witness j may vary with the row. No upper bound on the rows is
assumed. Equal centers give the overlap required by the mixed gap theorem.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ProfileSpeed
open Finset Nine ProductTree ProfileCover

set_option Elab.async false
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1000000000

theorem count_of_table {s : Finset ℕ}
    (hv : ∀ n ∈ s, Valid Ord0413.table (levels n) ∧ Valid extra (levels n))
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ 7420 := by
  let f := fun n => pairedProfile (levels n)
  have hf : (s : Set ℕ).MapsTo f centers := by
    intro n hn
    obtain ⟨j,hij,hj,h⟩ := hbad n hn
    exact stays hij hj h (hv n hn)
  rw [card_eq_sum_card_fiberwise hf, ← total]
  refine sum_le_sum ?_
  intro t _
  let z := s.filter fun n => f n = t
  have sub : z ⊆ s := filter_subset _ _
  have eq {n : ℕ} (hn : n ∈ z) : pairedProfile (levels n) = t := (mem_filter.mp hn).2
  have chain {P Q : ℕ} (hq : 0 < Q) (hspan : 394*Q^(steps t) ≤ P^(steps t))
      (hg : ∀ n ∈ z, ∀ m ∈ z, n < m → n^P ≤ m^Q) : z.card ≤ steps t := by
    refine MixedAbs.chain_small hq hspan hg ?_ (fun n hn => hbad n (sub hn))
    intro n hn m hm
    obtain ⟨j,hij,hj,h⟩ := hbad n (sub hn)
    obtain ⟨k,hik,hk,h'⟩ := hbad m (sub hm)
    exact paired_overlap (paired_bounds hij hj h) (paired_bounds hik hk h')
      ((eq hn).trans (eq hm).symm)
  have hc : steps t = 29 ∨ 394*4000004^(steps t) ≤ speed (reconstructed t)^(steps t) :=
    firstBound_spec _ _
  rcases hc with hc|hc
  · refine chain (P:=16) (Q:=13) (by decide) (by rw [hc]; decide) ?_
    intro n hn m hm hlt
    obtain ⟨j,hij,hj,h⟩ := hbad n (sub hn)
    obtain ⟨k,hik,hk,h'⟩ := hbad m (sub hm)
    exact Affine.separation hij hj h hik hk h' hlt ((eq hn).trans (eq hm).symm)
  · refine chain (by decide : 0 < 4000004) hc ?_
    intro n hn m hm hlt
    obtain ⟨j,hij,hj,h⟩ := hbad n (sub hn)
    obtain ⟨k,hik,hk,h'⟩ := hbad m (sub hm)
    have hnm := separation hij hj h hik hk h' hlt ((eq hn).trans (eq hm).symm)
    rwa [eq hn] at hnm

end Erdos699.Peaks.Eight.ProfileSpeed
