module

public import Erdos699.EightSixteenFree
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The extremal free support consists of four rows of four points. -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive
open Finset Solo ShortSpan Centered TwentyFour TwentyThree
set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 2000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
    (hc : (freeSet n j).card = 16)
include hij hj hbad hr hc

theorem triple_cap {A : Finset GridPt} (ha : A ⊆ freeSet n j) (he : A.card = 3) :
    massOf (score n j) A ≤ 974636 := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have hf := free_low hij hj hbad hp
  change 4000000 ≤ massOf (score n j) (freeSet n j) + 2000*(24-(freeSet n j).card) + 40 at hf
  have ho := occupiedPoints_le hij hj hbad
  have hw := mass_log (by omega : 1 < n) (occupiedPoints_weight hij hj hbad hp)
  change 1098870 < massOf (score n j) (occupiedPoints n j) + (occupiedPoints n j).card at hw
  have hR : (freeSet n j \ A).card = 13 := by rw [card_sdiff_of_subset ha,hc,he]
  have hs : massOf (score n j) (freeSet n j \ A) + massOf (score n j) A =
      massOf (score n j) (freeSet n j) := sum_sdiff ha
  have hP := (Pick.flat (score n j) 5 he).fill (Pick.flat (score n j) 3 hR) ha
  have hQ := hP.join (Pick.flat (score n j) 1 (rfl : (occupiedPoints n j).card = _))
    (free_rows_split n j)
  have hu := cap hij hj hbad hr (by decide : 15 ≤ 15) hQ (by
    change 3*15 + 13*6 + (occupiedPoints n j).card * 1 ≤ 135
    omega)
  clear * - hc ho hw hf hs hu
  omega

theorem four_lower {t : ℕ} (ht : t ∈ frees) : 4 ≤ (rowPoints n j t).card := by
  by_contra! h
  obtain ⟨A,ha,hb,he⟩ := exists_subsuperset_card_eq (part (n:=n) (j:=j) ht)
    (by omega : (rowPoints n j t).card ≤ 3) (by omega)
  have hm : massOf (score n j) (rowPoints n j t) ≤ massOf (score n j) A :=
    sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => Nat.zero_le _)
  have hl := row_low hij hj hbad (Or.inr (Or.inl hr)) ht
  change 999990 ≤ massOf (score n j) (rowPoints n j t) + 2000*((t+1)-(rowPoints n j t).card) at hl
  have hq := triple_cap hij hj hbad hr hc hb he
  simp [frees] at ht
  omega

theorem sixteen_shape {t : ℕ} (ht : t ∈ frees) : (rowPoints n j t).card = 4 := by
  have h := @four_lower n j hij hj hbad hr hc
  have h3 := @h 3 (by decide)
  have h4 := @h 4 (by decide)
  have h6 := @h 6 (by decide)
  have h7 := @h 7 (by decide)
  rw [f_card] at hc
  simp [frees] at ht
  rcases ht with rfl|rfl|rfl|rfl <;> omega

end Erdos699.Peaks.Eight.Quint.TwentyFive
