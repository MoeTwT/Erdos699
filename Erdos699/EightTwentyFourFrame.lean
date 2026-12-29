module

public import Erdos699.EightTwentyFourStep
public import Erdos699.EightGeoSignedAxisMass
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Combining weights on the free and occupied parts of the grid -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFour
open Finset Slots Nine Solo ShortSpan Residual TwentyThree

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ}

abbrev piece (n j t c z : ℕ) := Step (rowPoints n j t) (score n j) c z

structure TestFrame (n j : ℕ) : Prop where
  test : ∀ {c z : ℕ}, Step (points n j) (score n j) c z → c ≤ 229 → z ≤ 800000480
  pos : ∀ {t : ℕ}, t < 8 → 1 ≤ (rowPoints n j t).card
  zero : (rowPoints n j 0).card = 1
  one : (rowPoints n j 1).card ≤ 2
  two : (rowPoints n j 2).card ≤ 3
  five : (rowPoints n j 5).card ≤ 6
  a : 999990 ≤ (levels n).a + axisRow n j 5 + 2000*(6-(rowPoints n j 5).card)
  b : 999990 ≤ (levels n).b + axisRow n j 1 + 2000*(2-(rowPoints n j 1).card)
  c : 999990 ≤ (levels n).c + axisRow n j 0
  d : 999990 ≤ (levels n).d + axisRow n j 2 + 2000*(3-(rowPoints n j 2).card)
  row : ∀ {t : ℕ}, t ∈ frees → 999990 ≤ axisRow n j t + 2000*(t+1-(rowPoints n j t).card)
  frei : 4000000 ≤ massOf (score n j) (freeSet n j) + 2000*(24-(freeSet n j).card)+40

theorem testFrame (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hne : ¬Root20 n j) : TestFrame n j := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have hs := (slot_pack hij hj hbad).trans hr
  have hpos {t : ℕ} (ht : t < 8) : 1 ≤ (rowPoints n j t).card := by
    rw [rowPoints_card]
    exact strong_one hij hj hbad hp ht
  have h0 := le_antisymm (rowPoints_le hij hj hbad (by decide : 0 < 8)) (hpos (by decide))
  have hl := fun {p t : ℕ} => occupied_low (p:=p) (t:=t) hij hj hbad hp
  refine ⟨?_,hpos,h0,rowPoints_le hij hj hbad (by decide), rowPoints_le hij hj hbad (by decide),
    rowPoints_le hij hj hbad (by decide), hl (p:=2) (by decide) (congrArg Quad.a hs),
    hl (p:=3) (by decide) (congrArg Quad.b hs), ?_,hl (p:=7) (by decide) (congrArg Quad.d hs),
    fun h => row_low hij hj hbad hp h, free_low hij hj hbad hp⟩
  · rintro c z ⟨m,hm,hz⟩ h
    exact hz.trans (Nat.mul_le_mul_left 40
      (equation_bound hij hj hbad hp hne (k:=20) le_rfl m (hm.trans h)))
  have h := hl (p:=5) (t:=0) (by decide) (congrArg Quad.c hs)
  rw [h0] at h
  exact h

namespace TestFrame
variable (q : TestFrame n j)

theorem occCard : (occupiedPoints n j).card =
    (rowPoints n j 0).card + (rowPoints n j 1).card + (rowPoints n j 2).card +
    (rowPoints n j 5).card := by
  have h := occupiedPoints_sum (fun _ => 1) n j
  simpa [rowPoints_card,add_assoc] using h

private theorem occSet :
    rowPoints n j 0 ∪ rowPoints n j 1 ∪ rowPoints n j 2 ∪ rowPoints n j 5 =
      occupiedPoints n j := by
  ext p
  simp only [mem_union,mem_occupiedPoints,mem_rowPoints,mem_insert,mem_singleton]
  constructor
  · rintro (((⟨h,hs⟩|⟨h,hs⟩)|⟨h,hs⟩)|⟨h,hs⟩) <;> rw [h] <;> exact ⟨by omega,hs⟩
  · rintro ⟨h,hs⟩
    rcases h with h|h|h|h <;> rw [h] at hs ⊢ <;> simp [hs]

theorem outerSet : rowPoints n j 3 ∪ axisOuter n j = freeSet n j := by
  ext p
  simp [axisOuter,freeSet,frees]

theorem sep : Disjoint (rowPoints n j 3) (axisOuter n j) :=
  disjoint_union_right.mpr ⟨disjoint_union_right.mpr
    ⟨row_disjoint (by decide),row_disjoint (by decide)⟩,row_disjoint (by decide)⟩

include q

theorem combine {c0 c1 c2 c5 cf z0 z1 z2 z5 zf : ℕ}
    (h0 : piece n j 0 c0 z0) (h1 : piece n j 1 c1 z1) (h2 : piece n j 2 c2 z2)
    (h5 : piece n j 5 c5 z5) (hf : Step (freeSet n j) (score n j) cf zf)
    (hcost : cf + (c0+c1+c2+c5) ≤ 229) :
    zf + (z0+z1+z2+z5) ≤ 800000480 := by
  have ho := (((h0.union h1 (row_disjoint (by decide))).union h2
    (disjoint_union_left.mpr ⟨row_disjoint (by decide),row_disjoint (by decide)⟩)).union h5
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨row_disjoint (by decide),row_disjoint (by decide)⟩,row_disjoint (by decide)⟩))
  rw [occSet] at ho
  have hh := hf.union ho (free_rows_split n j)
  rw [free_rows_union] at hh
  exact q.test hh hcost

end TestFrame
end Erdos699.Peaks.Eight.Quint.TwentyFour
