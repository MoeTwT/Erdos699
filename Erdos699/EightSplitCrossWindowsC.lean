module

public import Erdos699.EightSplitCrossFormsC
public import Erdos699.EightSpanCrossProfile

/-!
# Mixed placement windows, group C
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine Abs Polynomial

set_option Elab.async false
set_option maxHeartbeats 6500000

private theorem mixedWindow1025_0216_0 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 2317) :
    Blocked ⟨1,0,2,5⟩ ⟨0,2,1,6⟩ sums1025 sums0216 t := by
  exact block 1650 2317 1 ⟨true,false,true,true⟩ ⟨false,false,false,false⟩
    mixedForm1025_0216_0 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow1025_0216_1 {t : ℕ} (hl : 2318 ≤ t) (hr : t ≤ 3438) :
    Blocked ⟨1,0,2,5⟩ ⟨0,2,1,6⟩ sums1025 sums0216 t := by
  exact block 2318 3438 3 ⟨false,false,false,false⟩ ⟨false,false,false,false⟩
    mixedForm1025_0216_1 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow1025_0216_2 {t : ℕ} (hl : 3439 ≤ t) (hr : t ≤ 5159) :
    Blocked ⟨1,0,2,5⟩ ⟨0,2,1,6⟩ sums1025 sums0216 t := by
  exact block 3439 5159 4 ⟨false,false,true,false⟩ ⟨false,false,false,false⟩
    mixedForm1025_0216_2 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow1025_0216_3 {t : ℕ} (hl : 5160 ≤ t) (hr : t ≤ 7309) :
    Blocked ⟨1,0,2,5⟩ ⟨0,2,1,6⟩ sums1025 sums0216 t := by
  exact block 5160 7309 5 ⟨true,false,true,true⟩ ⟨false,false,false,false⟩
    mixedForm1025_0216_3 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow1025_0216_4 {t : ℕ} (hl : 7310 ≤ t) (hr : t ≤ 9953) :
    Blocked ⟨1,0,2,5⟩ ⟨0,2,1,6⟩ sums1025 sums0216 t := by
  exact block 7310 9953 7 ⟨true,false,true,true⟩ ⟨true,false,true,false⟩
    mixedForm1025_0216_4 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow1025_0216_5 {t : ℕ} (hl : 9954 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨1,0,2,5⟩ ⟨0,2,1,6⟩ sums1025 sums0216 t := by
  exact block 9954 10000 9 ⟨true,true,true,false⟩ ⟨true,false,true,false⟩
    mixedForm1025_0216_5 rfl (by decide) (by decide +kernel) hl hr

theorem mixedCover1025_0216 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨1,0,2,5⟩ ⟨0,2,1,6⟩ sums1025 sums0216 t := by
  by_cases h0 : t ≤ 2317
  · exact mixedWindow1025_0216_0 (by omega) h0
  by_cases h1 : t ≤ 3438
  · exact mixedWindow1025_0216_1 (by omega) h1
  by_cases h2 : t ≤ 5159
  · exact mixedWindow1025_0216_2 (by omega) h2
  by_cases h3 : t ≤ 7309
  · exact mixedWindow1025_0216_3 (by omega) h3
  by_cases h4 : t ≤ 9953
  · exact mixedWindow1025_0216_4 (by omega) h4
  exact mixedWindow1025_0216_5 (by omega) hr

private theorem mixedWindow1025_0612_0 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 2724) :
    Blocked ⟨1,0,2,5⟩ ⟨0,6,1,2⟩ sums1025 sums0612 t := by
  exact block 1650 2724 2 ⟨false,false,false,false⟩ ⟨false,false,false,false⟩
    mixedForm1025_0612_0 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow1025_0612_1 {t : ℕ} (hl : 2725 ≤ t) (hr : t ≤ 3326) :
    Blocked ⟨1,0,2,5⟩ ⟨0,6,1,2⟩ sums1025 sums0612 t := by
  exact block 2725 3326 2 ⟨true,false,true,true⟩ ⟨true,false,false,false⟩
    mixedForm1025_0612_1 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow1025_0612_2 {t : ℕ} (hl : 3327 ≤ t) (hr : t ≤ 4716) :
    Blocked ⟨1,0,2,5⟩ ⟨0,6,1,2⟩ sums1025 sums0612 t := by
  exact block 3327 4716 2 ⟨true,false,true,true⟩ ⟨true,false,true,true⟩
    mixedForm1025_0612_2 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow1025_0612_3 {t : ℕ} (hl : 4717 ≤ t) (hr : t ≤ 6486) :
    Blocked ⟨1,0,2,5⟩ ⟨0,6,1,2⟩ sums1025 sums0612 t := by
  exact block 4717 6486 5 ⟨true,false,false,false⟩ ⟨false,false,false,false⟩
    mixedForm1025_0612_3 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow1025_0612_4 {t : ℕ} (hl : 6487 ≤ t) (hr : t ≤ 8672) :
    Blocked ⟨1,0,2,5⟩ ⟨0,6,1,2⟩ sums1025 sums0612 t := by
  exact block 6487 8672 6 ⟨true,false,true,true⟩ ⟨false,false,false,false⟩
    mixedForm1025_0612_4 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow1025_0612_5 {t : ℕ} (hl : 8673 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨1,0,2,5⟩ ⟨0,6,1,2⟩ sums1025 sums0612 t := by
  exact block 8673 10000 8 ⟨true,false,true,true⟩ ⟨true,false,true,false⟩
    mixedForm1025_0612_5 rfl (by decide) (by decide +kernel) hl hr

theorem mixedCover1025_0612 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨1,0,2,5⟩ ⟨0,6,1,2⟩ sums1025 sums0612 t := by
  by_cases h0 : t ≤ 2724
  · exact mixedWindow1025_0612_0 (by omega) h0
  by_cases h1 : t ≤ 3326
  · exact mixedWindow1025_0612_1 (by omega) h1
  by_cases h2 : t ≤ 4716
  · exact mixedWindow1025_0612_2 (by omega) h2
  by_cases h3 : t ≤ 6486
  · exact mixedWindow1025_0612_3 (by omega) h3
  by_cases h4 : t ≤ 8672
  · exact mixedWindow1025_0612_4 (by omega) h4
  exact mixedWindow1025_0612_5 (by omega) hr

private theorem mixedWindow2015_0216_0 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 1939) :
    Blocked ⟨2,0,1,5⟩ ⟨0,2,1,6⟩ sums2015 sums0216 t := by
  exact block 1650 1939 2 ⟨false,false,false,false⟩ ⟨false,false,false,false⟩
    mixedForm2015_0216_0 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow2015_0216_1 {t : ℕ} (hl : 1940 ≤ t) (hr : t ≤ 3038) :
    Blocked ⟨2,0,1,5⟩ ⟨0,2,1,6⟩ sums2015 sums0216 t := by
  exact block 1940 3038 2 ⟨true,false,false,false⟩ ⟨false,false,false,false⟩
    mixedForm2015_0216_1 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow2015_0216_2 {t : ℕ} (hl : 3039 ≤ t) (hr : t ≤ 5007) :
    Blocked ⟨2,0,1,5⟩ ⟨0,2,1,6⟩ sums2015 sums0216 t := by
  exact block 3039 5007 3 ⟨true,false,true,false⟩ ⟨true,false,false,false⟩
    mixedForm2015_0216_2 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow2015_0216_3 {t : ℕ} (hl : 5008 ≤ t) (hr : t ≤ 7383) :
    Blocked ⟨2,0,1,5⟩ ⟨0,2,1,6⟩ sums2015 sums0216 t := by
  exact block 5008 7383 5 ⟨true,true,true,false⟩ ⟨false,false,false,false⟩
    mixedForm2015_0216_3 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow2015_0216_4 {t : ℕ} (hl : 7384 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨2,0,1,5⟩ ⟨0,2,1,6⟩ sums2015 sums0216 t := by
  exact block 7384 10000 7 ⟨true,false,true,false⟩ ⟨true,false,false,false⟩
    mixedForm2015_0216_4 rfl (by decide) (by decide +kernel) hl hr

theorem mixedCover2015_0216 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨2,0,1,5⟩ ⟨0,2,1,6⟩ sums2015 sums0216 t := by
  by_cases h0 : t ≤ 1939
  · exact mixedWindow2015_0216_0 (by omega) h0
  by_cases h1 : t ≤ 3038
  · exact mixedWindow2015_0216_1 (by omega) h1
  by_cases h2 : t ≤ 5007
  · exact mixedWindow2015_0216_2 (by omega) h2
  by_cases h3 : t ≤ 7383
  · exact mixedWindow2015_0216_3 (by omega) h3
  exact mixedWindow2015_0216_4 (by omega) hr

end Erdos699.Peaks.Eight.ShortSpan.Three
