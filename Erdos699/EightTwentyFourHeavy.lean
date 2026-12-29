module

public import Erdos699.EightTwentyFourEighteen
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The three arrangements with nineteen free marks and no long row -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFour
open Finset Nine Solo ShortSpan TwentyThree

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ}

private abbrev lastRows (n j : ℕ) := rowPoints n j 6 ∪ rowPoints n j 7

private theorem lines {c3 c4 ct z3 z4 zt : ℕ}
    (hs : piece n j 3 c3 z3) (hu : piece n j 4 c4 z4)
    (hv : Step (lastRows n j) (score n j) ct zt) :
    Step (freeSet n j) (score n j) (c3+(c4+ct)) (z3+(z4+zt)) := by
  have h := hu.union hv (disjoint_union_right.mpr
    ⟨row_disjoint (by decide),row_disjoint (by decide)⟩)
  rw [show rowPoints n j 4 ∪ lastRows n j = axisOuter n j from
    (union_assoc _ _ _).symm] at h
  rw [← TestFrame.outerSet]
  exact hs.union h TestFrame.sep

theorem heavy_nineteen (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hc : (occupiedPoints n j).card = 5)
    (h3 : (rowPoints n j 3).card = 4)
    (ht : ∀ t ∈ ({4,6,7} : Finset ℕ), (rowPoints n j t).card = 5)
    (hne : ¬Root20 n j) : False := by
  have q := testFrame hij hj hbad hr hne
  have peak := capacity hij hj hbad hr
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have h0 := q.zero
  have h1 := q.pos (by decide : 1 < 8)
  have h2 := q.pos (by decide : 2 < 8)
  have h5 := q.pos (by decide : 5 < 8)
  have h4 := ht 4 (by decide)
  have h6 := ht 6 (by decide)
  have h7 := ht 7 (by decide)
  have hd : Disjoint (rowPoints n j 6) (rowPoints n j 7) := row_disjoint (by decide)
  have ht' : (lastRows n j).card = 10 := by
    unfold lastRows
    rw [card_union_of_disjoint hd,h6,h7]
  have ht'' : (axisOuter n j).card = 15 := by
    unfold axisOuter
    rw [union_assoc,card_union_of_disjoint (disjoint_union_right.mpr
      ⟨row_disjoint (by decide),row_disjoint (by decide)⟩),h4,card_union_of_disjoint hd,h6,h7]
  have h3w : 999990 ≤ massOf (score n j) (rowPoints n j 3) := by
    have h := q.row (by decide : 3 ∈ frees)
    rw [h3] at h
    exact h
  have h4w : 999990 ≤ massOf (score n j) (rowPoints n j 4) := by
    have h := q.row (by decide : 4 ∈ frees)
    rw [h4] at h
    exact h
  have htw : 1989980 ≤ massOf (score n j) (lastRows n j) := by
    have h := q.row (by decide : 6 ∈ frees)
    have h' := q.row (by decide : 7 ∈ frees)
    rw [h6] at h
    rw [h7] at h'
    unfold axisRow at h h'
    rw [show massOf (score n j) (lastRows n j) = massOf (score n j) (rowPoints n j 6) +
      massOf (score n j) (rowPoints n j 7) from sum_union hd]
    omega
  have a := q.a
  have b := q.b
  have c := q.c
  have d := q.d
  unfold axisRow at a b c d
  rw [TestFrame.occCard,h0] at hc
  rcases (show ((rowPoints n j 1).card = 1 ∧ (rowPoints n j 2).card = 1 ∧
        (rowPoints n j 5).card = 2) ∨
      ((rowPoints n j 1).card = 1 ∧ (rowPoints n j 2).card = 2 ∧
        (rowPoints n j 5).card = 1) ∨
      ((rowPoints n j 1).card = 2 ∧ (rowPoints n j 2).card = 1 ∧
        (rowPoints n j 5).card = 1) by omega) with ⟨k1,k2,k5⟩|⟨k1,k2,k5⟩|⟨k1,k2,k5⟩
  · have hf := lines (Step.raise _ 4 2 20 h3 (by decide) (by decide) (by decide))
      (Step.const _ 4 h4) (Step.raise _ 3 3 12 ht' (by decide) (by decide) (by decide))
    have hg := q.combine (Step.const _ 6 h0) (Step.const _ 5 k1) (Step.const _ 5 k2)
      (Step.const _ 2 k5) hf (by decide)
    apply peak.triple
    clear * - a b c d k1 k2 k5 h3w h4w htw hg
    simp only [Quad.dot]
    omega
  · obtain ⟨p3,hp3,p4,hp4,hs⟩ := axis11245 hij hj hbad hp k1 h3 h4
    have hf := lines (Step.drop _ 4 h3 hp3) (Step.drop _ 3 h4 hp4)
      (Step.raise _ 3 4 16 ht' (by decide) (by decide) (by decide))
    have hg := q.combine (Step.const _ 5 h0) (Step.const _ 5 k1) (Step.const _ 3 k2)
      (Step.const _ 4 k5) hf (by decide)
    apply peak.second
    unfold axisRow at hs
    clear * - a b c d k1 k2 k5 h3w h4w htw hg hs
    simp only [Quad.dot]
    omega
  rcases axis12145 hij hj hbad hp k1 k2 h3 h4 with ⟨I,hi,hk,hs⟩|⟨p1,hp1,p3,hp3,p4,hp4,hs⟩
  · have hf := (Step.const (score n j) 5 h3).union
      (Step.interior _ ht'' hi hk) TestFrame.sep
    rw [TestFrame.outerSet] at hf
    have hg := q.combine (Step.const _ 5 h0) (Step.const _ 2 k1) (Step.const _ 5 k2)
      (Step.const _ 5 k5) hf (by decide)
    have houter : 2989970 ≤ massOf (score n j) (axisOuter n j) := by
      rw [show axisOuter n j = rowPoints n j 4 ∪ lastRows n j from union_assoc _ _ _]
      rw [show massOf (score n j) (rowPoints n j 4 ∪ lastRows n j) =
          massOf (score n j) (rowPoints n j 4) + massOf (score n j) (lastRows n j) from
        sum_union (disjoint_union_right.mpr ⟨row_disjoint (by decide),row_disjoint (by decide)⟩)]
      omega
    apply peak.middle
    unfold axisRow at hs
    clear * - a b c d k1 k2 k5 h3w houter hg hs
    simp only [Quad.dot]
    omega
  have hf := lines (Step.drop _ 4 h3 hp3) (Step.drop _ 3 h4 hp4)
    (Step.raise _ 3 2 8 ht' (by decide) (by decide) (by decide))
  have hg := q.combine (Step.const _ 5 h0) (Step.drop _ 2 k1 hp1) (Step.const _ 6 k2)
    (Step.const _ 5 k5) hf (by decide)
  apply peak.endpt
  unfold axisRow at hs
  clear * - a b c d k1 k2 k5 h3w h4w htw hg hs
  simp only [Quad.dot]
  omega

end Erdos699.Peaks.Eight.Quint.TwentyFour
