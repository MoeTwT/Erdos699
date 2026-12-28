module

public import Erdos699.EightProfileBoxRows
public import Erdos699.EightProfileChains

/-!
# Counting only the remaining staggered cells

The same separation theorem and powers used for the original cells
apply to any smaller finite set of centers.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ProfileSpeed.Refined
open Finset Slots Nine ProductTree ProfileCover

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 1000000000

theorem count_on {s : Finset ℕ} {U : Finset Cell}
    (hm : ∀ n ∈ s, pairedProfile (levels n) ∈ U)
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ ∑ t ∈ U, steps t := by
  let f := fun n => pairedProfile (levels n)
  have hf : (s : Set ℕ).MapsTo f U := fun n hn => hm n hn
  rw [card_eq_sum_card_fiberwise hf]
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

theorem stays_retained {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hv : Valid Ord0413.table (levels n) ∧ Valid extra (levels n) ∧
      Valid Ord0162.table (levels n)) :
    pairedProfile (levels n) ∈ retained := by
  refine mem_filter.mpr ⟨stays hij hj hbad ⟨hv.1,hv.2.1⟩,?_⟩
  intro hmem
  obtain ⟨p,hp,he⟩ := List.mem_map.mp hmem
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 8) n p
  have hs : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  have hb := (mem_filter.mp (paired_profile_allowed hij hj hbad)).2
  exact checks_sound (strips_valid hin hv.1 hv.2.1 hv.2.2) (paired_bounds hij hj hbad)
    (levels_max (le_trans (by decide) hin.hn14)) hb.1
    (List.all_eq_true.mp certificates_checked p hp) he.symm

theorem count_of_table {s : Finset ℕ}
    (hv : ∀ n ∈ s, Valid Ord0413.table (levels n) ∧ Valid extra (levels n) ∧
      Valid Ord0162.table (levels n))
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ 5854 := by
  rw [← retained_steps]
  refine count_on ?_ hbad
  intro n hn
  obtain ⟨j,hij,hj,h⟩ := hbad n hn
  exact stays_retained hij hj h (hv n hn)

end Erdos699.Peaks.Eight.ProfileSpeed.Refined
