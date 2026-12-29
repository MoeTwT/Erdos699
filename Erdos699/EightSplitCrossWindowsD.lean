module

public import Erdos699.EightSplitCrossFormsD
public import Erdos699.EightSpanCrossProfile

/-!
# Mixed placement windows, group D
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine Abs Polynomial

set_option Elab.async false
set_option maxHeartbeats 6500000

private theorem mixedWindow2015_0612_0 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 2310) :
    Blocked ⟨2,0,1,5⟩ ⟨0,6,1,2⟩ sums2015 sums0612 t := by
  exact block 1650 2310 1 ⟨true,false,true,true⟩ ⟨false,false,false,false⟩
    mixedForm2015_0612_0 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow2015_0612_1 {t : ℕ} (hl : 2311 ≤ t) (hr : t ≤ 3698) :
    Blocked ⟨2,0,1,5⟩ ⟨0,6,1,2⟩ sums2015 sums0612 t := by
  exact block 2311 3698 2 ⟨true,false,true,true⟩ ⟨false,false,false,false⟩
    mixedForm2015_0612_1 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow2015_0612_2 {t : ℕ} (hl : 3699 ≤ t) (hr : t ≤ 5069) :
    Blocked ⟨2,0,1,5⟩ ⟨0,6,1,2⟩ sums2015 sums0612 t := by
  exact block 3699 5069 3 ⟨true,true,true,false⟩ ⟨false,false,false,false⟩
    mixedForm2015_0612_2 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow2015_0612_3 {t : ℕ} (hl : 5070 ≤ t) (hr : t ≤ 7144) :
    Blocked ⟨2,0,1,5⟩ ⟨0,6,1,2⟩ sums2015 sums0612 t := by
  exact block 5070 7144 5 ⟨true,false,true,true⟩ ⟨false,false,false,false⟩
    mixedForm2015_0612_3 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow2015_0612_4 {t : ℕ} (hl : 7145 ≤ t) (hr : t ≤ 9202) :
    Blocked ⟨2,0,1,5⟩ ⟨0,6,1,2⟩ sums2015 sums0612 t := by
  exact block 7145 9202 7 ⟨true,false,true,false⟩ ⟨true,false,false,false⟩
    mixedForm2015_0612_4 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow2015_0612_5 {t : ℕ} (hl : 9203 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨2,0,1,5⟩ ⟨0,6,1,2⟩ sums2015 sums0612 t := by
  exact block 9203 10000 9 ⟨true,false,false,false⟩ ⟨true,false,false,false⟩
    mixedForm2015_0612_5 rfl (by decide) (by decide +kernel) hl hr

theorem mixedCover2015_0612 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨2,0,1,5⟩ ⟨0,6,1,2⟩ sums2015 sums0612 t := by
  by_cases h0 : t ≤ 2310
  · exact mixedWindow2015_0612_0 (by omega) h0
  by_cases h1 : t ≤ 3698
  · exact mixedWindow2015_0612_1 (by omega) h1
  by_cases h2 : t ≤ 5069
  · exact mixedWindow2015_0612_2 (by omega) h2
  by_cases h3 : t ≤ 7144
  · exact mixedWindow2015_0612_3 (by omega) h3
  by_cases h4 : t ≤ 9202
  · exact mixedWindow2015_0612_4 (by omega) h4
  exact mixedWindow2015_0612_5 (by omega) hr

private theorem mixedWindow5102_0216_0 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 2742) :
    Blocked ⟨5,1,0,2⟩ ⟨0,2,1,6⟩ sums5102 sums0216 t := by
  exact block 1650 2742 2 ⟨false,false,false,false⟩ ⟨false,false,false,false⟩
    mixedForm5102_0216_0 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow5102_0216_1 {t : ℕ} (hl : 2743 ≤ t) (hr : t ≤ 3999) :
    Blocked ⟨5,1,0,2⟩ ⟨0,2,1,6⟩ sums5102 sums0216 t := by
  exact block 2743 3999 3 ⟨true,false,false,false⟩ ⟨true,false,false,false⟩
    mixedForm5102_0216_1 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow5102_0216_2 {t : ℕ} (hl : 4000 ≤ t) (hr : t ≤ 6115) :
    Blocked ⟨5,1,0,2⟩ ⟨0,2,1,6⟩ sums5102 sums0216 t := by
  exact block 4000 6115 4 ⟨true,true,false,false⟩ ⟨false,false,false,false⟩
    mixedForm5102_0216_2 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow5102_0216_3 {t : ℕ} (hl : 6116 ≤ t) (hr : t ≤ 8445) :
    Blocked ⟨5,1,0,2⟩ ⟨0,2,1,6⟩ sums5102 sums0216 t := by
  exact block 6116 8445 6 ⟨true,false,true,true⟩ ⟨true,false,true,false⟩
    mixedForm5102_0216_3 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow5102_0216_4 {t : ℕ} (hl : 8446 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨5,1,0,2⟩ ⟨0,2,1,6⟩ sums5102 sums0216 t := by
  exact block 8446 10000 8 ⟨true,false,true,false⟩ ⟨true,false,false,false⟩
    mixedForm5102_0216_4 rfl (by decide) (by decide +kernel) hl hr

theorem mixedCover5102_0216 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨5,1,0,2⟩ ⟨0,2,1,6⟩ sums5102 sums0216 t := by
  by_cases h0 : t ≤ 2742
  · exact mixedWindow5102_0216_0 (by omega) h0
  by_cases h1 : t ≤ 3999
  · exact mixedWindow5102_0216_1 (by omega) h1
  by_cases h2 : t ≤ 6115
  · exact mixedWindow5102_0216_2 (by omega) h2
  by_cases h3 : t ≤ 8445
  · exact mixedWindow5102_0216_3 (by omega) h3
  exact mixedWindow5102_0216_4 (by omega) hr

private theorem mixedWindow5102_0612_0 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 2742) :
    Blocked ⟨5,1,0,2⟩ ⟨0,6,1,2⟩ sums5102 sums0612 t := by
  exact block 1650 2742 2 ⟨false,false,false,false⟩ ⟨false,false,false,false⟩
    mixedForm5102_0612_0 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow5102_0612_1 {t : ℕ} (hl : 2743 ≤ t) (hr : t ≤ 4409) :
    Blocked ⟨5,1,0,2⟩ ⟨0,6,1,2⟩ sums5102 sums0612 t := by
  exact block 2743 4409 3 ⟨true,false,false,false⟩ ⟨false,false,false,false⟩
    mixedForm5102_0612_1 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow5102_0612_2 {t : ℕ} (hl : 4410 ≤ t) (hr : t ≤ 6155) :
    Blocked ⟨5,1,0,2⟩ ⟨0,6,1,2⟩ sums5102 sums0612 t := by
  exact block 4410 6155 4 ⟨true,false,true,true⟩ ⟨true,false,false,false⟩
    mixedForm5102_0612_2 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow5102_0612_3 {t : ℕ} (hl : 6156 ≤ t) (hr : t ≤ 8320) :
    Blocked ⟨5,1,0,2⟩ ⟨0,6,1,2⟩ sums5102 sums0612 t := by
  exact block 6156 8320 6 ⟨true,false,false,false⟩ ⟨true,false,false,false⟩
    mixedForm5102_0612_3 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow5102_0612_4 {t : ℕ} (hl : 8321 ≤ t) (hr : t ≤ 9692) :
    Blocked ⟨5,1,0,2⟩ ⟨0,6,1,2⟩ sums5102 sums0612 t := by
  exact block 8321 9692 7 ⟨true,false,false,false⟩ ⟨true,false,false,false⟩
    mixedForm5102_0612_4 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow5102_0612_5 {t : ℕ} (hl : 9693 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨5,1,0,2⟩ ⟨0,6,1,2⟩ sums5102 sums0612 t := by
  exact block 9693 10000 9 ⟨true,false,true,false⟩ ⟨true,false,true,false⟩
    mixedForm5102_0612_5 rfl (by decide) (by decide +kernel) hl hr

theorem mixedCover5102_0612 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨5,1,0,2⟩ ⟨0,6,1,2⟩ sums5102 sums0612 t := by
  by_cases h0 : t ≤ 2742
  · exact mixedWindow5102_0612_0 (by omega) h0
  by_cases h1 : t ≤ 4409
  · exact mixedWindow5102_0612_1 (by omega) h1
  by_cases h2 : t ≤ 6155
  · exact mixedWindow5102_0612_2 (by omega) h2
  by_cases h3 : t ≤ 8320
  · exact mixedWindow5102_0612_3 (by omega) h3
  by_cases h4 : t ≤ 9692
  · exact mixedWindow5102_0612_4 (by omega) h4
  exact mixedWindow5102_0612_5 (by omega) hr

end Erdos699.Peaks.Eight.ShortSpan.Three
