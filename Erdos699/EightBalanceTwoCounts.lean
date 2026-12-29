module

public import Erdos699.EightBalanceGroupA
public import Erdos699.EightBalanceGroupB
public import Erdos699.EightBalanceGroupC
public import Erdos699.EightBalanceGroupLimits
import all Erdos699.EightThirteenOccupied
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Two possible row counts at twenty-five strong positions

The finite check is an enumeration of counts in bounded rows, after
proving the count restrictions for arbitrary n and j.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

set_option maxRecDepth 8000

def belongs (s : Rows) : Prop :=
  s ∈ groupA ∨ s ∈ groupB ∨ s ∈ groupC ∨ s ∈ groupLimits ∨
    s = ⟨1,2,1,4,5,2,5,5⟩ ∨ s = ⟨1,2,2,4,5,1,5,5⟩

instance (s : Rows) : Decidable (belongs s) := by unfold belongs; infer_instance

private theorem cover :
    ∀ a ∈ [1,2], ∀ b ∈ [1,2,3], ∀ c ∈ [4,5], ∀ d ∈ [1,2,3,4], ∀ e ∈ [4,5,6,7],
    a+b+d ≤ 6 → (a+b+d = 6 → a = 2 ∧ 2 ≤ b) →
    12 ≤ a+b+c+d+e → a+b+c+d+e ≤ 16 →
    belongs ⟨1,a,b,4,c,d,e,20-(a+b+c+d+e)⟩ := by
  decide +kernel

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (ht : strongCount n j = 25)
include hij hj hbad hr ht

theorem restrict : belongs (counts n j) := by
  have lo (i : ℕ) (hi : i < 8) : 1 ≤ (rowPoints n j i).card := by
    rw [rowPoints_card]
    exact strong_one hij hj hbad (Or.inr (Or.inl hr)) hi
  have h₀ := Nat.le_antisymm (rowPoints_le hij hj hbad (by decide : 0 < 8)) (lo 0 (by decide))
  have hf := eighteen_free_at_25 hij hj hbad hr ht
  have ho : (freeSet n j).card + (occupiedPoints n j).card = 25 := by
    rw [← card_union_of_disjoint (free_rows_split n j),free_rows_union,points_card,ht]
  have hv : (freeSet n j).card = 18 →
      (rowPoints n j 1).card = 2 ∧ 2 ≤ (rowPoints n j 2).card := by
    intro he
    obtain ⟨_,h,k,_⟩ := free18_shape hij hj hbad hr ht he
    exact ⟨h,k⟩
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
  clear * - h₀ hf ho hv he l1 l2 l3 l4 l5 l6 l7 u1 u2 u3 u4 u5 u6 u7
  have h₃ : (rowPoints n j 3).card = 4 := by omega
  have h₇ : (rowPoints n j 7).card = 20-((rowPoints n j 1).card + (rowPoints n j 2).card +
      (rowPoints n j 4).card + (rowPoints n j 5).card + (rowPoints n j 6).card) := by omega
  unfold counts
  rw [h₀,h₃,h₇]
  apply cover
  all_goals first | omega | (simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)

theorem two_counts :
    counts n j = ⟨1,2,1,4,5,2,5,5⟩ ∨ counts n j = ⟨1,2,2,4,5,1,5,5⟩ := by
  have hb := bounds hij hj hbad hr
  have ha := applies hij hj hbad hr ht
  rcases restrict hij hj hbad hr ht with h|h|h|h|h
  · exact ((excludeA hb _ h) ha).elim
  · exact ((excludeB hb _ h) ha).elim
  · exact ((excludeC hb _ h) ha).elim
  · exact ((excludeLimits hij hj hbad hr _ h) ha).elim
  · exact h

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
