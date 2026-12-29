module

public import Erdos699.EightMoreWeight
public import Erdos699.EightSoloPrimeStrongHeavy

/-! # Grid-point sets for the free-row and occupied-row estimates -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open Finset Solo ShortSpan

set_option Elab.async false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1000000000

def rowPoints (n j t : ℕ) : Finset (ℕ × ℕ) :=
  (strongMarks n j t).image (fun s => (t,s))

def occupiedPoints (n j : ℕ) : Finset (ℕ × ℕ) :=
  ({0,1,2,5} : Finset ℕ).biUnion (rowPoints n j)

variable {n j t : ℕ} {p : ℕ × ℕ}

theorem mem_rowPoints :
    p ∈ rowPoints n j t ↔ p.1 = t ∧ p.2 ∈ strongMarks n j t := by
  obtain ⟨u,s⟩ := p
  simp [rowPoints, eq_comm, and_comm]

theorem mem_occupiedPoints :
    p ∈ occupiedPoints n j ↔ p.1 ∈ ({0,1,2,5} : Finset ℕ) ∧ p.2 ∈ strongMarks n j p.1 := by
  simp only [occupiedPoints, mem_biUnion, mem_rowPoints]
  constructor
  · rintro ⟨t,ht,he,hs⟩
    rw [he]
    exact ⟨ht,hs⟩
  exact fun h => ⟨p.1,h.1,rfl,h.2⟩

theorem rowPoints_subset (ht : t < 8) : rowPoints n j t ⊆ points n j := by
  intro p hp
  obtain ⟨h,hs⟩ := mem_rowPoints.mp hp
  exact mem_points.mpr ⟨h.trans_lt ht,h.symm ▸ hs⟩

theorem occupiedPoints_subset (n j : ℕ) : occupiedPoints n j ⊆ points n j := by
  intro p hp
  obtain ⟨ht,hs⟩ := mem_occupiedPoints.mp hp
  exact mem_points.mpr ⟨by simp at ht; omega,hs⟩

theorem rowPoints_card (n j t : ℕ) : (rowPoints n j t).card = (strongMarks n j t).card :=
  card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)

private theorem disjoint_rows (n j : ℕ) (R : Finset ℕ) :
    (R : Set ℕ).PairwiseDisjoint (rowPoints n j) := by
  intro t _ u _ h
  apply Finset.disjoint_left.mpr
  intro p ht hu
  exact h ((mem_rowPoints.mp ht).1.symm.trans (mem_rowPoints.mp hu).1)

theorem rowPoints_sum (f : ℕ × ℕ → ℕ) (n j t : ℕ) :
    ∑ p ∈ rowPoints n j t, f p = ∑ s ∈ strongMarks n j t, f (t,s) :=
  sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)

theorem occupiedPoints_sum (f : ℕ × ℕ → ℕ) (n j : ℕ) :
    ∑ p ∈ occupiedPoints n j, f p =
      ∑ t ∈ ({0,1,2,5} : Finset ℕ), ∑ s ∈ strongMarks n j t, f (t,s) := by
  rw [occupiedPoints,sum_biUnion (disjoint_rows n j _)]
  exact sum_congr rfl fun _ _ => rowPoints_sum f _ _ _

variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
include hij hj hbad

theorem rowPoints_le (ht : t < 8) : (rowPoints n j t).card ≤ t+1 := by
  rw [rowPoints_card]
  have h : strongMarks n j t ⊆ range (t+1) := fun _ hs => mem_range.mpr
    (Nat.lt_succ_of_le (Quartic025.mark_le hij hj hbad ht (mem_filter.mp hs).1))
  exact (card_le_card h).trans (card_range _).le

theorem occupiedPoints_le : (occupiedPoints n j).card ≤ 12 := by
  rw [occupiedPoints,card_biUnion (disjoint_rows n j _)]
  apply le_trans (b:=∑ t ∈ ({0,1,2,5} : Finset ℕ), (t+1)) _ (by decide +kernel)
  exact sum_le_sum fun _ ht => rowPoints_le hij hj hbad (by simp at ht; omega)

variable (hr : Three.placement (residues n 3))
include hr

theorem rowPoints_weight (ht : t ∈ ({3,4,6,7} : Finset ℕ)) :
    n^(984023 + 1997*(rowPoints n j t).card) <
      (∏ p ∈ rowPoints n j t, Nat.gcd (n-p.1) (j-p.2))^1000000 := by
  rw [rowPoints_card, rowPoints, prod_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
  exact strong_product_precise hij hj hbad hr ht

theorem occupiedPoints_weight :
    n^1098870 < (∏ p ∈ occupiedPoints n j, Nat.gcd (n-p.1) (j-p.2))^1000000 := by
  rw [occupiedPoints,prod_biUnion (disjoint_rows n j _)]
  simp only [rowPoints,prod_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
  exact occupied_weight hij hj hbad hr

end Erdos699.Peaks.Eight.Quint
