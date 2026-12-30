module

public import Erdos699.EightUniformCap29
public import Erdos699.EightBalance26A
public import Erdos699.EightBalance26B
public import Erdos699.EightBalance26C
public import Erdos699.EightBalance26D
public import Erdos699.EightJetExclude74
import all Erdos699.EightThirteenOccupied
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases

/-!
# The remaining row counts at twenty-six strong positions

The row bounds and total count give 161 possibilities for arbitrary n and j.
Balanced orders exclude 92 and the separate jet argument excludes 12145274.
The last two reductions take additional row estimates as explicit inputs.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 1000000000

def remaining26 : List Rows :=
  [⟨1,1,1,4,4,2,6,7⟩,
   ⟨1,1,1,4,4,2,7,6⟩,
   ⟨1,1,1,4,5,1,6,7⟩,
   ⟨1,1,1,4,5,1,7,6⟩,
   ⟨1,1,1,4,5,2,5,7⟩,
   ⟨1,1,1,4,5,2,6,6⟩,
   ⟨1,1,1,4,5,2,7,5⟩,
   ⟨1,1,1,4,5,3,5,6⟩,
   ⟨1,1,1,4,5,3,6,5⟩,
   ⟨1,1,2,4,4,1,6,7⟩,
   ⟨1,1,2,4,4,1,7,6⟩,
   ⟨1,1,2,4,4,2,5,7⟩,
   ⟨1,1,2,4,4,2,6,6⟩,
   ⟨1,1,2,4,4,2,7,5⟩,
   ⟨1,1,2,4,5,1,5,7⟩,
   ⟨1,1,2,4,5,1,6,6⟩,
   ⟨1,1,2,4,5,1,7,5⟩,
   ⟨1,1,2,4,5,2,4,7⟩,
   ⟨1,1,2,4,5,2,5,6⟩,
   ⟨1,1,2,4,5,2,6,5⟩,
   ⟨1,1,2,4,5,2,7,4⟩,
   ⟨1,1,2,4,5,3,5,5⟩,
   ⟨1,1,3,4,4,1,6,6⟩,
   ⟨1,1,3,4,5,1,5,6⟩,
   ⟨1,1,3,4,5,1,6,5⟩,
   ⟨1,1,3,4,5,2,5,5⟩,
   ⟨1,1,3,4,5,2,6,4⟩,
   ⟨1,2,1,4,4,1,6,7⟩,
   ⟨1,2,1,4,4,1,7,6⟩,
   ⟨1,2,1,4,4,2,5,7⟩,
   ⟨1,2,1,4,4,2,6,6⟩,
   ⟨1,2,1,4,4,2,7,5⟩,
   ⟨1,2,1,4,4,3,5,6⟩,
   ⟨1,2,1,4,4,3,6,5⟩,
   ⟨1,2,1,4,5,1,5,7⟩,
   ⟨1,2,1,4,5,1,6,6⟩,
   ⟨1,2,1,4,5,1,7,5⟩,
   ⟨1,2,1,4,5,2,4,7⟩,
   ⟨1,2,1,4,5,2,5,6⟩,
   ⟨1,2,1,4,5,2,6,5⟩,
   ⟨1,2,1,4,5,3,4,6⟩,
   ⟨1,2,1,4,5,3,5,5⟩,
   ⟨1,2,1,4,5,3,6,4⟩,
   ⟨1,2,2,4,4,1,5,7⟩,
   ⟨1,2,2,4,4,1,6,6⟩,
   ⟨1,2,2,4,4,1,7,5⟩,
   ⟨1,2,2,4,4,2,4,7⟩,
   ⟨1,2,2,4,4,2,5,6⟩,
   ⟨1,2,2,4,4,2,6,5⟩,
   ⟨1,2,2,4,4,2,7,4⟩,
   ⟨1,2,2,4,4,3,5,5⟩,
   ⟨1,2,2,4,5,1,4,7⟩,
   ⟨1,2,2,4,5,1,5,6⟩,
   ⟨1,2,2,4,5,1,6,5⟩,
   ⟨1,2,2,4,5,1,7,4⟩,
   ⟨1,2,2,4,5,2,4,6⟩,
   ⟨1,2,2,4,5,2,5,5⟩,
   ⟨1,2,2,4,5,2,6,4⟩,
   ⟨1,2,2,4,5,3,4,5⟩,
   ⟨1,2,2,4,5,3,5,4⟩,
   ⟨1,2,3,4,4,1,5,6⟩,
   ⟨1,2,3,4,4,1,6,5⟩,
   ⟨1,2,3,4,4,2,5,5⟩,
   ⟨1,2,3,4,5,1,4,6⟩,
   ⟨1,2,3,4,5,1,5,5⟩,
   ⟨1,2,3,4,5,1,6,4⟩,
   ⟨1,2,3,4,5,2,4,5⟩,
   ⟨1,2,3,4,5,2,5,4⟩]

def belongs26 (s : Rows) : Prop :=
  s ∈ group26A ∨ s ∈ group26B ∨ s ∈ group26C ∨ s ∈ group26D ∨
    s = ⟨1,2,1,4,5,2,7,4⟩ ∨ s ∈ remaining26

instance (s : Rows) : Decidable (belongs26 s) := by unfold belongs26; infer_instance

private theorem cover26 :
    ∀ a ∈ [1,2], ∀ b ∈ [1,2,3], ∀ c ∈ [4,5], ∀ d ∈ [1,2,3,4,5,6], ∀ e ∈ [4,5,6,7],
    13 ≤ a+b+c+d+e → a+b+c+d+e ≤ 17 →
    belongs26 ⟨1,a,b,4,c,d,e,21-(a+b+c+d+e)⟩ := by
  decide +kernel

def remaining39 : List Rows :=
  remaining26.filter fun q => decide (2 ≤ q.r5 ∧ (q.r6 ≤ 4 → 6 ≤ q.r7))

theorem remaining_sizes : remaining26.length = 68 ∧ remaining39.length = 39 := by
  decide +kernel

def finalFive (q : Rows) : Prop :=
  q = ⟨1,2,2,4,5,2,4,6⟩ ∨ q = ⟨1,2,2,4,5,2,5,5⟩ ∨ q = ⟨1,2,2,4,5,2,6,4⟩ ∨
  q = ⟨1,2,2,4,5,3,5,4⟩ ∨ q = ⟨1,2,3,4,5,2,5,4⟩

instance (q : Rows) : Decidable (finalFive q) := by unfold finalFive; infer_instance

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (ht : strongCount n j = 26)
include hij hj hbad hr ht

private theorem restrict26 : belongs26 (counts n j) := by
  have lo (i : ℕ) (hi : i < 8) : 1 ≤ (rowPoints n j i).card := by
    rw [rowPoints_card]
    exact strong_one hij hj hbad (Or.inr (Or.inl hr)) hi
  have h₀ := Nat.le_antisymm (rowPoints_le hij hj hbad (by decide : 0 < 8)) (lo 0 (by decide))
  have ho : (freeSet n j).card + (occupiedPoints n j).card = 26 := by
    rw [← card_union_of_disjoint (free_rows_split n j),free_rows_union,points_card,ht]
  rw [o_card] at ho
  have he := f_card n j
  have l1 := lo 1 (by decide)
  have u1 := rowPoints_le hij hj hbad (by decide : 1 < 8)
  have l2 := lo 2 (by decide)
  have u2 := rowPoints_le hij hj hbad (by decide : 2 < 8)
  have l3 := four_each hij hj hbad hr (by decide : 3 ∈ frees)
  have u3 := rowPoints_le hij hj hbad (by decide : 3 < 8)
  have l4 := four_each hij hj hbad hr (by decide : 4 ∈ frees)
  have u4 := rowPoints_le hij hj hbad (by decide : 4 < 8)
  have l5 := lo 5 (by decide)
  have u5 := rowPoints_le hij hj hbad (by decide : 5 < 8)
  have l6 := four_each hij hj hbad hr (by decide : 6 ∈ frees)
  have u6 := rowPoints_le hij hj hbad (by decide : 6 < 8)
  have l7 := four_each hij hj hbad hr (by decide : 7 ∈ frees)
  have u7 := rowPoints_le hij hj hbad (by decide : 7 < 8)
  clear * - h₀ ho he l1 l2 l3 l4 l5 l6 l7 u1 u2 u3 u4 u5 u6 u7
  have h₃ : (rowPoints n j 3).card = 4 := by omega
  have h₇ : (rowPoints n j 7).card = 21-((rowPoints n j 1).card + (rowPoints n j 2).card +
      (rowPoints n j 4).card + (rowPoints n j 5).card + (rowPoints n j 6).card) := by omega
  unfold counts
  rw [h₀,h₃,h₇]
  apply cover26
  all_goals first | omega | (simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)

theorem remaining_at_26 : counts n j ∈ remaining26 := by
  have hb := bounds26 hij hj hbad hr
  have ha := applies_uniform hij hj hbad hr
  rcases restrict26 hij hj hbad hr ht with h|h|h|h|h|h
  · exact ((exclude26A hb _ h) ha).elim
  · exact ((exclude26B hb _ h) ha).elim
  · exact ((exclude26C hb _ h) ha).elim
  · exact ((exclude26D hb _ h) ha).elim
  · exfalso
    apply Projected.no_12145274 hij hj hbad hr
    intro t ht'
    rw [← rowPoints_card]
    interval_cases t
    · exact congrArg Rows.r0 h
    · exact congrArg Rows.r1 h
    · exact congrArg Rows.r2 h
    · exact congrArg Rows.r3 h
    · exact congrArg Rows.r4 h
    · exact congrArg Rows.r5 h
    · exact congrArg Rows.r6 h
    · exact congrArg Rows.r7 h
  · exact h

theorem row_limits_at_26 :
    (strongMarks n j 5).card ≤ 3 ∧
    9 ≤ (strongMarks n j 6).card + (strongMarks n j 7).card ∧
    18 ≤ (freeSet n j).card := by
  have h : ∀ q ∈ remaining26, q.r5 ≤ 3 ∧ 9 ≤ q.r6 + q.r7 ∧
      18 ≤ q.r3 + q.r4 + q.r6 + q.r7 := by decide +kernel
  simp only [← rowPoints_card,f_card]
  exact h _ (remaining_at_26 hij hj hbad hr ht)

theorem reduced_at_26 (h5 : 2 ≤ (strongMarks n j 5).card)
    (h67 : (strongMarks n j 6).card ≤ 4 → 6 ≤ (strongMarks n j 7).card) :
    counts n j ∈ remaining39 := by
  simp only [← rowPoints_card] at h5 h67
  exact List.mem_filter.mpr ⟨remaining_at_26 hij hj hbad hr ht,decide_eq_true ⟨h5,h67⟩⟩

theorem five_at_26 (h1 : (strongMarks n j 1).card = 2)
    (h2 : 2 ≤ (strongMarks n j 2).card) (h4 : (strongMarks n j 4).card = 5)
    (h5 : 2 ≤ (strongMarks n j 5).card)
    (h67 : (strongMarks n j 6).card ≤ 4 → 6 ≤ (strongMarks n j 7).card) :
    finalFive (counts n j) := by
  have h : ∀ q ∈ remaining39, q.r1 = 2 → 2 ≤ q.r2 → q.r4 = 5 → finalFive q := by
    decide +kernel
  simp only [← rowPoints_card] at h1 h2 h4
  exact h _ (reduced_at_26 hij hj hbad hr ht h5 h67) h1 h2 h4

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
