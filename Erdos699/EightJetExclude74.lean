module

public import Erdos699.EightJetPrices74
public import Erdos699.EightRowProfile74
import Mathlib.Data.Finset.Powerset

/-! # Exclusion of twenty-six strong positions with row sizes 1 2 1 4 5 2 7 4 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
open Finset Slots Nine Solo ShortSpan TwentyThree Geo PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000

namespace FourSeven


open Twin (rowCost rowFee)

def fits (a b c : Finset ℕ) (u : Plan × ℕ) : Bool :=
  let w := u.1
  decide (Twin.fixed w + rowCost w 2 a + rowCost w 5 b + rowCost w 6 (range 7) +
    rowCost w 7 c ≤ 460) &&
  decide (rowFee w 2 a + rowFee w 5 b + rowFee w 7 c ≤ u.2)

def hits (a b c : Finset ℕ) : Bool :=
  terms.any (fits a b c) || decide (a = {1} ∧ b = {2,3} ∧ c = {2,3,4,5})

private theorem coverage : ∀ a ∈ powersetCard 1 (range 3), ∀ b ∈ powersetCard 2 (range 6),
    ∀ c ∈ powersetCard 4 (range 8), hits a b c = true := by
  decide +kernel

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem deny
    (hs : ∀ t < 8, (strongMarks n j t).card = RowProfile.shape74.getD t 0) :
    False := by
  have hq : RowProfile.bounded n j RowProfile.shape74 := fun t ht => (hs t ht).le
  have hd (t : ℕ) (ht : t < 8) (hc : RowProfile.shape74.getD t 0 = t+1) :
      strongMarks n j t = range (t+1) :=
    eq_of_subset_of_card_le (strong_sub_grid hij hj hbad ht)
      ((card_range _).le.trans ((hs t ht).trans hc).ge)
  have h0 := hd 0 (by decide) rfl
  have h1 := hd 1 (by decide) rfl
  have h3 := hd 3 (by decide) rfl
  have h4 := hd 4 (by decide) rfl
  have h6 := hd 6 (by decide) rfl
  have he := coverage _
    (mem_powersetCard.mpr ⟨strong_sub_grid hij hj hbad (by decide : 2 < 8),hs 2 (by decide)⟩) _
    (mem_powersetCard.mpr ⟨strong_sub_grid hij hj hbad (by decide : 5 < 8),hs 5 (by decide)⟩) _
    (mem_powersetCard.mpr ⟨strong_sub_grid hij hj hbad (by decide : 7 < 8),hs 7 (by decide)⟩)
  rcases Bool.or_eq_true_iff.mp he with ha|ha
  · obtain ⟨⟨w,L⟩,hw,hf⟩ := List.any_eq_true.mp ha
    have hprice := prices hij hj hbad hr (w,L) hw
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hf
    have hcost := of_decide_eq_true ha
    have hfee := of_decide_eq_true hb
    apply (Nat.not_le_of_lt hprice)
    apply projected_cap hij hj hbad hr w
    · apply RowProfile.cap29 hij hj hbad hr hq RowProfile.closed74
      rw [plan_points_sum]
      change ∑ t ∈ range 8, rowCost w t (strongMarks n j t) ≤ 460
      simp only [sum_range_succ,sum_range_zero,zero_add,h0,h1,h3,h4,h6]
      norm_num only [Nat.reduceAdd]
      dsimp only [Twin.fixed] at hcost
      omega
    · change ∑ t ∈ range 8, rowFee w t (strongMarks n j t) ≤ L
      simp only [sum_range_succ,sum_range_zero,zero_add,h0,h1,h3,h4,h6]
      have hz (t : ℕ) : rowFee w t (range (t+1)) = 0 := by simp [rowFee]
      simpa only [hz,zero_add,add_zero] using hfee
  obtain ⟨h2,h5,h7⟩ := of_decide_eq_true ha
  apply symmetric hij hj hbad hr
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

end FourSeven

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr in
theorem no_12145274
    (hs : ∀ t < 8, (strongMarks n j t).card = ([1,2,1,4,5,2,7,4] : List ℕ).getD t 0) :
    False :=
  FourSeven.deny hij hj hbad hr hs

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
