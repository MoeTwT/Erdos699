module

public import Erdos699.EightCentralSeven
public import Erdos699.EightCentralThree
public import Erdos699.EightCentralThreeRoot
public import Erdos699.EightExtendedCases
public import Erdos699.EightExtendedSections
public import Erdos699.EightSixFourth
public import Erdos699.EightProjectedFour

/-!
# All free rows have at least four strong marks in placement 5102

There is no upper bound on the total number of marks. In particular,
all four possible positions on row three are strong.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive
open Finset ShortSpan Solo Geo.High TwentyThree
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem seven_four : 4 ≤ (rowPoints n j 7).card := by
  by_contra! h
  have he : (rowPoints n j 7).card = 3 :=
    (Nat.le_of_lt_succ h).antisymm (three_each hij hj hbad hr (by decide))
  obtain ⟨F,hf,lo,hi,hb,hz⟩ := central_seven_root hij hj hbad hr he
  obtain ⟨hl,μ,hm,hs,hc,hp,_,_⟩ := Extended.sections hij hj hbad hr hf lo hi hb hz
  apply Geo.no_central_seven hij hf rfl hl hz hm hs (hp.half hl hi)
  rcases seven_triple hij hj hbad hr he with hu|hu
  · exact Or.inl (by simpa only [hu] using hc 7 (by decide))
  · exact Or.inr (by simpa only [hu] using hc 7 (by decide))

theorem three_four : 4 ≤ (rowPoints n j 3).card := by
  by_contra! h
  have he : (rowPoints n j 3).card = 3 :=
    (Nat.le_of_lt_succ h).antisymm (three_each hij hj hbad hr (by decide))
  obtain ⟨F,hf,lo,hi,hb,hz⟩ := central_three_root hij hj hbad hr he
  obtain ⟨hl,μ,hm,hs,hc,hp,h₁,h₂⟩ := Extended.sections hij hj hbad hr hf lo hi hb hz
  apply Geo.no_central_three hij hf rfl hl hi hz hm hs
    (Extended.orders hij hj hbad hr hl hi hp h₁ h₂)
  by_contra! hne
  have hsub : range 4 ⊆ strongMarks n j 3 := by
    intro s hs'
    by_contra hh
    exact hne s hs' (hc 3 (by decide) s hs' hh)
  rw [rowPoints_card] at he
  have hh := card_le_card hsub
  rw [card_range,he] at hh
  exact (by decide : ¬4 ≤ 3) hh

theorem four_each {t : ℕ} (ht : t ∈ frees) : 4 ≤ (rowPoints n j t).card := by
  simp only [frees,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact three_four hij hj hbad hr
  · exact row_four hij hj hbad hr
  · exact six_four hij hj hbad hr
  · exact seven_four hij hj hbad hr

theorem third_full : strongMarks n j 3 = range 4 := by
  have ht := three_four hij hj hbad hr
  rw [rowPoints_card] at ht
  exact eq_of_subset_of_card_le (fun _ hp => mem_range.mpr (Nat.lt_succ_of_le
    (Quartic025.mark_le hij hj hbad (by decide : 3 < 8) (mem_filter.mp hp).1)))
    (by rw [card_range]; exact ht)

end Erdos699.Peaks.Eight.Quint.TwentyFive
