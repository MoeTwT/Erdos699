module

public import Erdos699.EightSplitCrossFormsA
public import Erdos699.EightSpanCrossProfile

/-!
# Mixed placement windows, group A
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine Abs Polynomial

set_option Elab.async false
set_option maxHeartbeats 6500000

private theorem mixedWindow0216_1025_0 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 2139) :
    Blocked ⟨0,2,1,6⟩ ⟨1,0,2,5⟩ sums0216 sums1025 t := by
  exact block 1650 2139 2 ⟨false,false,false,true⟩ ⟨false,false,false,false⟩
    mixedForm0216_1025_0 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0216_1025_1 {t : ℕ} (hl : 2140 ≤ t) (hr : t ≤ 3273) :
    Blocked ⟨0,2,1,6⟩ ⟨1,0,2,5⟩ sums0216 sums1025 t := by
  exact block 2140 3273 2 ⟨false,true,false,true⟩ ⟨false,false,false,false⟩
    mixedForm0216_1025_1 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0216_1025_2 {t : ℕ} (hl : 3274 ≤ t) (hr : t ≤ 4984) :
    Blocked ⟨0,2,1,6⟩ ⟨1,0,2,5⟩ sums0216 sums1025 t := by
  exact block 3274 4984 3 ⟨false,true,false,true⟩ ⟨false,true,false,false⟩
    mixedForm0216_1025_2 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0216_1025_3 {t : ℕ} (hl : 4985 ≤ t) (hr : t ≤ 7110) :
    Blocked ⟨0,2,1,6⟩ ⟨1,0,2,5⟩ sums0216 sums1025 t := by
  exact block 4985 7110 5 ⟨true,true,false,true⟩ ⟨false,false,false,false⟩
    mixedForm0216_1025_3 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0216_1025_4 {t : ℕ} (hl : 7111 ≤ t) (hr : t ≤ 9467) :
    Blocked ⟨0,2,1,6⟩ ⟨1,0,2,5⟩ sums0216 sums1025 t := by
  exact block 7111 9467 7 ⟨false,true,false,true⟩ ⟨false,true,false,false⟩
    mixedForm0216_1025_4 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0216_1025_5 {t : ℕ} (hl : 9468 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨0,2,1,6⟩ ⟨1,0,2,5⟩ sums0216 sums1025 t := by
  exact block 9468 10000 9 ⟨false,true,false,true⟩ ⟨false,true,false,false⟩
    mixedForm0216_1025_5 rfl (by decide) (by decide +kernel) hl hr

theorem mixedCover0216_1025 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨0,2,1,6⟩ ⟨1,0,2,5⟩ sums0216 sums1025 t := by
  by_cases h0 : t ≤ 2139
  · exact mixedWindow0216_1025_0 (by omega) h0
  by_cases h1 : t ≤ 3273
  · exact mixedWindow0216_1025_1 (by omega) h1
  by_cases h2 : t ≤ 4984
  · exact mixedWindow0216_1025_2 (by omega) h2
  by_cases h3 : t ≤ 7110
  · exact mixedWindow0216_1025_3 (by omega) h3
  by_cases h4 : t ≤ 9467
  · exact mixedWindow0216_1025_4 (by omega) h4
  exact mixedWindow0216_1025_5 (by omega) hr

private theorem mixedWindow0216_2015_0 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 2172) :
    Blocked ⟨0,2,1,6⟩ ⟨2,0,1,5⟩ sums0216 sums2015 t := by
  exact block 1650 2172 2 ⟨false,false,false,true⟩ ⟨false,false,false,false⟩
    mixedForm0216_2015_0 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0216_2015_1 {t : ℕ} (hl : 2173 ≤ t) (hr : t ≤ 3024) :
    Blocked ⟨0,2,1,6⟩ ⟨2,0,1,5⟩ sums0216 sums2015 t := by
  exact block 2173 3024 2 ⟨false,true,false,false⟩ ⟨false,false,false,false⟩
    mixedForm0216_2015_1 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0216_2015_2 {t : ℕ} (hl : 3025 ≤ t) (hr : t ≤ 5116) :
    Blocked ⟨0,2,1,6⟩ ⟨2,0,1,5⟩ sums0216 sums2015 t := by
  exact block 3025 5116 3 ⟨true,false,true,true⟩ ⟨false,false,false,false⟩
    mixedForm0216_2015_2 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0216_2015_3 {t : ℕ} (hl : 5117 ≤ t) (hr : t ≤ 7453) :
    Blocked ⟨0,2,1,6⟩ ⟨2,0,1,5⟩ sums0216 sums2015 t := by
  exact block 5117 7453 5 ⟨false,true,false,false⟩ ⟨false,true,false,false⟩
    mixedForm0216_2015_3 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0216_2015_4 {t : ℕ} (hl : 7454 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨0,2,1,6⟩ ⟨2,0,1,5⟩ sums0216 sums2015 t := by
  exact block 7454 10000 8 ⟨false,true,false,false⟩ ⟨false,false,false,false⟩
    mixedForm0216_2015_4 rfl (by decide) (by decide +kernel) hl hr

theorem mixedCover0216_2015 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨0,2,1,6⟩ ⟨2,0,1,5⟩ sums0216 sums2015 t := by
  by_cases h0 : t ≤ 2172
  · exact mixedWindow0216_2015_0 (by omega) h0
  by_cases h1 : t ≤ 3024
  · exact mixedWindow0216_2015_1 (by omega) h1
  by_cases h2 : t ≤ 5116
  · exact mixedWindow0216_2015_2 (by omega) h2
  by_cases h3 : t ≤ 7453
  · exact mixedWindow0216_2015_3 (by omega) h3
  exact mixedWindow0216_2015_4 (by omega) hr

private theorem mixedWindow0216_5102_0 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 2686) :
    Blocked ⟨0,2,1,6⟩ ⟨5,1,0,2⟩ sums0216 sums5102 t := by
  exact block 1650 2686 2 ⟨false,false,false,false⟩ ⟨false,false,false,false⟩
    mixedForm0216_5102_0 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0216_5102_1 {t : ℕ} (hl : 2687 ≤ t) (hr : t ≤ 4408) :
    Blocked ⟨0,2,1,6⟩ ⟨5,1,0,2⟩ sums0216 sums5102 t := by
  exact block 2687 4408 3 ⟨false,true,false,false⟩ ⟨false,false,false,false⟩
    mixedForm0216_5102_1 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0216_5102_2 {t : ℕ} (hl : 4409 ≤ t) (hr : t ≤ 6179) :
    Blocked ⟨0,2,1,6⟩ ⟨5,1,0,2⟩ sums0216 sums5102 t := by
  exact block 4409 6179 5 ⟨false,true,false,true⟩ ⟨false,false,false,false⟩
    mixedForm0216_5102_2 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0216_5102_3 {t : ℕ} (hl : 6180 ≤ t) (hr : t ≤ 8587) :
    Blocked ⟨0,2,1,6⟩ ⟨5,1,0,2⟩ sums0216 sums5102 t := by
  exact block 6180 8587 6 ⟨false,true,true,true⟩ ⟨false,true,false,true⟩
    mixedForm0216_5102_3 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0216_5102_4 {t : ℕ} (hl : 8588 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨0,2,1,6⟩ ⟨5,1,0,2⟩ sums0216 sums5102 t := by
  exact block 8588 10000 9 ⟨false,true,true,true⟩ ⟨false,true,false,true⟩
    mixedForm0216_5102_4 rfl (by decide) (by decide +kernel) hl hr

theorem mixedCover0216_5102 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨0,2,1,6⟩ ⟨5,1,0,2⟩ sums0216 sums5102 t := by
  by_cases h0 : t ≤ 2686
  · exact mixedWindow0216_5102_0 (by omega) h0
  by_cases h1 : t ≤ 4408
  · exact mixedWindow0216_5102_1 (by omega) h1
  by_cases h2 : t ≤ 6179
  · exact mixedWindow0216_5102_2 (by omega) h2
  by_cases h3 : t ≤ 8587
  · exact mixedWindow0216_5102_3 (by omega) h3
  exact mixedWindow0216_5102_4 (by omega) hr

end Erdos699.Peaks.Eight.ShortSpan.Three
