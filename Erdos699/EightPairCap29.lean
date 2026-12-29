module

public import Erdos699.EightSeventeenFree
public import Erdos699.EightSoloPrimeStrongHeavy
public import Erdos699.EightPeakTight5102
import all Erdos699.EightThirteenOccupied
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # An aggregate score lower bound and a two-point upper bound in placement 5102. -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem total_score :
    5049940 + 2000*strongCount n j ≤ massOf (score n j) (points n j) := by
  have hs := slot_pack hij hj hbad
  rw [hr] at hs
  have h0 := occupied_mass hij hj hbad hr (p:=5) (t:=0) (by decide) (congrArg Quad.c hs)
  have h1 := occupied_mass hij hj hbad hr (p:=3) (t:=1) (by decide) (congrArg Quad.b hs)
  have h2 := occupied_mass hij hj hbad hr (p:=7) (t:=2) (by decide) (congrArg Quad.d hs)
  have h5 := occupied_mass hij hj hbad hr (p:=2) (t:=5) (by decide) (congrArg Quad.a hs)
  have u0 := rowPoints_le hij hj hbad (by decide : 0 < 8)
  have u1 := rowPoints_le hij hj hbad (by decide : 1 < 8)
  have u2 := rowPoints_le hij hj hbad (by decide : 2 < 8)
  have u5 := rowPoints_le hij hj hbad (by decide : 5 < 8)
  have h := (PeakBoundary.tight5102 hij hj hbad hr).1
  simp only [Quad.sum,levels,Quad.pack] at h
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have hf := free_low hij hj hbad hp
  change 4000000 ≤ massOf (score n j) (freeSet n j) + 2000*(24-(freeSet n j).card) + 40 at hf
  have hF : (freeSet n j).card ≤ 24 := by
    rw [f_card]
    have h3 := rowPoints_le hij hj hbad (by decide : 3 < 8)
    have h4 := rowPoints_le hij hj hbad (by decide : 4 < 8)
    have h6 := rowPoints_le hij hj hbad (by decide : 6 < 8)
    have h7 := rowPoints_le hij hj hbad (by decide : 7 < 8)
    omega
  have hu : strongCount n j = (freeSet n j).card + (occupiedPoints n j).card := by
    rw [← card_union_of_disjoint (free_rows_split n j),free_rows_union,points_card]
  have ht : massOf (score n j) (points n j) =
      massOf (score n j) (freeSet n j) + massOf (score n j) (occupiedPoints n j) := by
    rw [← free_rows_union];exact sum_union (free_rows_split n j)
  rw [ht,o_total]
  rw [o_card] at hu
  clear * - h0 h1 h2 h5 u0 u1 u2 u5 h hf hF hu
  omega

theorem pair_cap (hc : strongCount n j ≤ 29)
    {A : Finset GridPt} (ha : A ⊆ points n j) (he : A.card = 2) :
    massOf (score n j) A ≤ 987350 := by
  have hp := total_score hij hj hbad hr
  have ht := points_card n j
  have hm := card_sdiff_of_subset ha
  have hs : massOf (score n j) (points n j \ A) + massOf (score n j) A =
      massOf (score n j) (points n j) := sum_sdiff ha
  have hc' {c z : ℕ} (h : Pick (score n j) (points n j) c z) (hw : c ≤ 135) :
      z ≤ 15000012 := by
    rw [← free_rows_union] at h
    exact cap hij hj hbad hr (by decide : 15 ≤ 15) h hw
  by_cases h : strongCount n j ≤ 28
  · have hz := (Pick.flat (score n j) 7 he).fill
      (Pick.flat (score n j) 2 (rfl : (points n j \ A).card = _)) ha
    have hx := hc' hz (by change 56 + (points n j \ A).card * 3 ≤ 135; omega)
    have hl := twenty_five_strong_5102 hij hj hbad hr
    clear * - hp ht hm hs h he hx hl
    omega
  have hR : (points n j \ A).card = 27 := by omega
  obtain ⟨z,hz,hz'⟩ := Pick.raise (score n j) 1 26 hR (by decide)
  have hx := hc' ((Pick.flat (score n j) 7 he).fill hz ha) (by decide)
  clear * - hx hz' hp hc hs h
  omega

theorem free_row_three (hc : strongCount n j ≤ 29) {t : ℕ} (ht : t ∈ frees) :
    3 ≤ (rowPoints n j t).card := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have hu : t < 8 := by simp [frees] at ht; omega
  have hl : 2 ≤ (rowPoints n j t).card := by
    rw [rowPoints_card];exact strong_two hij hj hbad hp ht
  by_contra! hh
  have hb := pair_cap hij hj hbad hr hc (rowPoints_subset hu) (by omega)
  have hw := row_low hij hj hbad hp ht
  change 999990 ≤ massOf (score n j) (rowPoints n j t) + 2000*((t+1)-(rowPoints n j t).card) at hw
  omega

end Erdos699.Peaks.Eight.Quint.TwentyFive
