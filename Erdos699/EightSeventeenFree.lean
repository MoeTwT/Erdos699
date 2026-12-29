module

public import Erdos699.EightOccupiedMass
public import Erdos699.EightFreeGenus
public import Erdos699.EightTwentyFive5102
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# At least seventeen free marks in placement 5102

Use orders four and five on the sixteen free marks, order one
on the occupied marks outside a heavy triple and orders two and
three on that triple. This uses at most 229 interpolation conditions.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive
open Finset Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem occupied_triple (ho : 3 ≤ (occupiedPoints n j).card) :
    ∃ A ⊆ occupiedPoints n j, A.card = 3 ∧ 450000 ≤ massOf (score n j) A := by
  have hs : rowPoints n j 0 ∪ rowPoints n j 1 ⊆ occupiedPoints n j :=
    union_subset (partO (by decide)) (partO (by decide))
  have hd : Disjoint (rowPoints n j 0) (rowPoints n j 1) := row_disjoint (by decide)
  have hc : (rowPoints n j 0 ∪ rowPoints n j 1).card ≤ 3 := by
    rw [card_union_of_disjoint hd]
    exact Nat.add_le_add (rowPoints_le hij hj hbad (by decide)) (rowPoints_le hij hj hbad (by decide))
  obtain ⟨A,ha,hb,he⟩ := exists_subsuperset_card_eq hs hc ho
  refine ⟨A,hb,he,?_⟩
  have hm : massOf (score n j) (rowPoints n j 0 ∪ rowPoints n j 1) ≤ massOf (score n j) A :=
    sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => Nat.zero_le _)
  rw [massOf,sum_union hd] at hm
  exact (first_mass hij hj hbad hr).trans hm

theorem seventeen_free : 17 ≤ (freeSet n j).card := by
  by_contra! h
  have hc : (freeSet n j).card = 16 := by have := sixteen_free hij hj hbad hr; omega
  have hn := Geo.High.no_root_of_small_free hij hj hbad hr hc.le
  have ht : 25 ≤ (freeSet n j).card + (occupiedPoints n j).card := by
    rw [← card_union_of_disjoint (free_rows_split n j),free_rows_union,points_card]
    exact twenty_five_strong_5102 hij hj hbad hr
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have hf := free_low hij hj hbad hp
  change 4000000 ≤ massOf (score n j) (freeSet n j) + 2000*(24-(freeSet n j).card) + 40 at hf
  have ho := occupiedPoints_le hij hj hbad
  have hw := mass_log (by omega : 1 < n) (occupiedPoints_weight hij hj hbad hp)
  change 1098870 < massOf (score n j) (occupiedPoints n j) + (occupiedPoints n j).card at hw
  obtain ⟨A,ha,he,hM⟩ := occupied_triple hij hj hbad hr (by omega)
  have hs : massOf (score n j) (occupiedPoints n j \ A) + massOf (score n j) A =
      massOf (score n j) (occupiedPoints n j) := sum_sdiff ha
  have hl : (occupiedPoints n j \ A).card ≤ 9 := by rw [card_sdiff_of_subset ha]; omega
  obtain ⟨z,hz,hz'⟩ := Pick.raise (score n j) 4 9 hc (by decide)
  obtain ⟨u,hu,hu'⟩ := Pick.raise (score n j) 2 2 he (by decide)
  have hR := hu.fill (Pick.flat (score n j) 1 (rfl : (occupiedPoints n j \ A).card = _)) ha
  have hP := hz.join hR (free_rows_split n j)
  rw [free_rows_union] at hP
  obtain ⟨m,hm,hm'⟩ := hP
  have hB := hm'.trans (equation_bound hij hj hbad hp hn (by decide : 20 ≤ 20) m (hm.trans (by
    change 205 + (15 + (occupiedPoints n j \ A).card * 1) ≤ 229
    omega)))
  clear * - hc hf ho hw hs hz' hu' hB hM
  omega

end Erdos699.Peaks.Eight.Quint.TwentyFive
