module

public import Erdos699.EightTwentyFourFrame
public import Erdos699.EightTwentyFourCapacity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Two free rows of size four and two of size five -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFour
open Finset Slots Nine Solo ShortSpan Residual TwentyThree

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ}

theorem Step.weaken {S : Finset GridPt} {w : GridPt → ℕ} {c z y : ℕ}
    (h : Step S w c z) (hy : y ≤ z) : Step S w c y := by
  obtain ⟨m,hc,hw⟩ := h
  exact ⟨m,hc,hy.trans hw⟩

private theorem free18 (q : TestFrame n j)
    (hf : (freeSet n j).card = 18)
    (h3 : (rowPoints n j 3).card = 4)
    (ht : ∀ t ∈ ({4,6,7} : Finset ℕ), 4 ≤ (rowPoints n j t).card ∧
      (rowPoints n j t).card ≤ 5) :
    Step (freeSet n j) (score n j) 185 648073500 ∧
    Step (freeSet n j) (score n j) 180 638153600 ∧
    Step (freeSet n j) (score n j) 187 652105460 := by
  have hex : ∃ t ∈ ({4,6,7} : Finset ℕ), (rowPoints n j t).card = 4 := by
    by_contra! h
    have e4 := h 4 (by decide)
    have e6 := h 6 (by decide)
    have e7 := h 7 (by decide)
    have h4 := ht 4 (by decide)
    have h6 := ht 6 (by decide)
    have h7 := ht 7 (by decide)
    rw [f_card] at hf
    omega
  obtain ⟨t,hs,h4⟩ := hex
  have ht' : t ∈ frees := by simp [frees] at hs ⊢;omega
  have hd : Disjoint (rowPoints n j 3) (rowPoints n j t) :=
    row_disjoint (by simp at hs;omega)
  let U := rowPoints n j 3 ∪ rowPoints n j t
  let V := freeSet n j \ U
  have hu : U ⊆ freeSet n j := union_subset (part (by decide)) (part ht')
  have hc : V.card = 10 := by
    unfold V
    rw [card_sdiff_of_subset hu,hf,show U.card = 8 by
      unfold U;rw [card_union_of_disjoint hd,h3,h4]]
  have hd' : Disjoint U V := disjoint_sdiff_self_right
  have he : U ∪ V = freeSet n j := union_sdiff_of_subset hu
  have hw3 : 999990 ≤ massOf (score n j) (rowPoints n j 3) := by
    have h := q.row (by decide : 3 ∈ frees)
    rw [h3] at h
    exact h
  have hw4 : 991990 ≤ massOf (score n j) (rowPoints n j t) := by
    have h := q.row ht'
    change 999990 ≤ massOf (score n j) (rowPoints n j t) + _ at h
    rw [h4] at h
    simp at hs
    omega
  have hall : 3987960 ≤ massOf (score n j) (rowPoints n j 3) +
      massOf (score n j) (rowPoints n j t) + massOf (score n j) V := by
    have h := q.frei
    rw [hf,← he] at h
    unfold massOf at h ⊢
    unfold U at h
    rw [sum_union hd',sum_union hd] at h
    rw [Nat.add_assoc] at h
    exact Nat.le_of_add_le_add_right (show 3987960 + 12040 ≤ _ from h)
  have hA := Step.const (score n j) 5 h3
  have hB := Step.const (score n j) 4 h4
  have hA' := Step.raise (score n j) 4 3 30 h3 (by decide) (by decide) (by decide)
  have hB' := Step.raise (score n j) 4 1 10 h4 (by decide) (by decide) (by decide)
  have hC := Step.raise (score n j) 3 5 20 hc (by decide) (by decide) (by decide)
  have hC' := Step.raise (score n j) 3 8 32 hc (by decide) (by decide) (by decide)
  have h₀ := (hA.union hB' hd).union hC hd'
  have h₁ := (hA.union hB hd).union hC hd'
  have h₂ := (hA'.union hB hd).union hC' hd'
  rw [show rowPoints n j 3 ∪ rowPoints n j t ∪ V = freeSet n j from he] at h₀ h₁ h₂
  refine ⟨h₀.weaken ?_,h₁.weaken ?_,h₂.weaken ?_⟩ <;>
    clear * - hw3 hw4 hall <;> omega

theorem heavy_eighteen (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hc : (occupiedPoints n j).card = 6)
    (hf : (freeSet n j).card = 18)
    (h3 : (rowPoints n j 3).card = 4)
    (ht : ∀ t ∈ ({4,6,7} : Finset ℕ), 4 ≤ (rowPoints n j t).card ∧
      (rowPoints n j t).card ≤ 5) (hne : ¬Root20 n j) : False := by
  have q := testFrame hij hj hbad hr hne
  have peak := capacity hij hj hbad hr
  obtain ⟨hA,hB,hC⟩ := free18 q hf h3 ht
  have h0 := q.zero
  have h1 := q.pos (by decide : 1 < 8)
  have h2 := q.pos (by decide : 2 < 8)
  have h5 := q.pos (by decide : 5 < 8)
  have u1 := q.one
  have u2 := q.two
  have u5 := q.five
  have a := q.a
  have b := q.b
  have c := q.c
  have d := q.d
  unfold axisRow at a b c d
  rw [TestFrame.occCard,h0] at hc
  by_cases k1 : (rowPoints n j 1).card = 1
  · have h := q.combine (Step.const _ 5 h0) (Step.const _ 5 k1)
      (Step.const _ 2 (Eq.refl (rowPoints n j 2).card))
      (Step.const _ 2 (Eq.refl (rowPoints n j 5).card)) hC
      (by change 187+(1*15+1*15+_*3+_*3) ≤ 229; omega)
    apply peak.early
    clear * - a b c d h hc k1 u2 u5
    simp only [Quad.dot]
    omega
  have k1' : (rowPoints n j 1).card = 2 := by omega
  by_cases k2 : (rowPoints n j 2).card = 1
  · have k5 : (rowPoints n j 5).card = 2 := by omega
    have h := q.combine (Step.const _ 5 h0) (Step.const _ 2 k1')
      (Step.const _ 5 k2) (Step.const _ 2 k5) hC (by decide)
    apply peak.later
    clear * - a b c d h k1' k2 k5
    simp only [Quad.dot]
    omega
  have k2' : (rowPoints n j 2).card = 2 := by omega
  have k5 : (rowPoints n j 5).card = 1 := by omega
  have ha := q.combine (Step.const _ 4 h0) (Step.const _ 3 k1')
    (Step.const _ 3 k2') (Step.const _ 4 k5) hA (by decide)
  have hb := q.combine (Step.const _ 5 h0) (Step.const _ 3 k1')
    (Step.const _ 3 k2') (Step.const _ 4 k5) hB (by decide)
  apply peak.twins <;> clear * - a b c d ha hb k1' k2' k5 <;> simp only [Quad.dot] <;> omega

end Erdos699.Peaks.Eight.Quint.TwentyFour
