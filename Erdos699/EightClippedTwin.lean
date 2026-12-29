module

public import Erdos699.EightTwinCover
public import Erdos699.EightTwinPrices
public import Erdos699.EightTwinCenter

/-! # Exclusion of twenty-five strong marks with row sizes 12245155 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
open Finset Slots Nine Solo ShortSpan TwentyThree Geo
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hc : strongCount n j ≤ 25)
include hij hj hbad hr hc

namespace Twin

theorem reject
    (h0 : (strongMarks n j 0).card = 1)
    (h1 : (strongMarks n j 1).card = 2)
    (h2 : (strongMarks n j 2).card = 2)
    (h3 : (strongMarks n j 3).card = 4)
    (h4 : (strongMarks n j 4).card = 5)
    (h5 : (strongMarks n j 5).card = 1)
    (h6 : (strongMarks n j 6).card = 5)
    (h7 : (strongMarks n j 7).card = 5) : False := by
  have hd (t : ℕ) (ht : t < 8) (hs : (strongMarks n j t).card = t+1) :
      strongMarks n j t = range (t+1) :=
    eq_of_subset_of_card_le (strong_sub_grid hij hj hbad ht) ((card_range _).le.trans hs.ge)
  have he := coverage _
    (mem_powersetCard.mpr ⟨strong_sub_grid hij hj hbad (by decide : 2 < 8),h2⟩) _
    (mem_powersetCard.mpr ⟨strong_sub_grid hij hj hbad (by decide : 5 < 8),h5⟩) _
    (mem_powersetCard.mpr ⟨strong_sub_grid hij hj hbad (by decide : 6 < 8),h6⟩) _
    (mem_powersetCard.mpr ⟨strong_sub_grid hij hj hbad (by decide : 7 < 8),h7⟩)
  have e0 := hd 0 (by decide) h0
  have e1 := hd 1 (by decide) h1
  have e3 := hd 3 (by decide) h3
  have e4 := hd 4 (by decide) h4
  obtain ⟨e2,e6,hh⟩ := only_central hij hj hbad hr hc (prices hij hj hbad hr)
    e0 e1 e3 e4 he
  rcases hh with ⟨e5,e7⟩|⟨e5,e7⟩
  · apply deny hij hj hbad hr hc false
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
  · apply deny hij hj hbad hr hc true
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7

end Twin

theorem no_12245155
    (hs : ∀ t < 8, (strongMarks n j t).card = ([1,2,2,4,5,1,5,5] : List ℕ).getD t 0) :
    False :=
  Twin.reject hij hj hbad hr hc (hs 0 (by decide)) (hs 1 (by decide))
    (hs 2 (by decide)) (hs 3 (by decide)) (hs 4 (by decide)) (hs 5 (by decide))
    (hs 6 (by decide)) (hs 7 (by decide))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
