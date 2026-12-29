module

public import Erdos699.EightSplitCrossFormsB
public import Erdos699.EightSpanCrossProfile

/-!
# Mixed placement windows, group B
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine Abs Polynomial

set_option Elab.async false
set_option maxHeartbeats 6500000

private theorem mixedWindow0612_1025_0 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 2663) :
    Blocked ⟨0,6,1,2⟩ ⟨1,0,2,5⟩ sums0612 sums1025 t := by
  exact block 1650 2663 2 ⟨false,false,false,false⟩ ⟨false,false,false,false⟩
    mixedForm0612_1025_0 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0612_1025_1 {t : ℕ} (hl : 2664 ≤ t) (hr : t ≤ 3856) :
    Blocked ⟨0,6,1,2⟩ ⟨1,0,2,5⟩ sums0612 sums1025 t := by
  exact block 2664 3856 3 ⟨false,true,false,false⟩ ⟨false,true,false,false⟩
    mixedForm0612_1025_1 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0612_1025_2 {t : ℕ} (hl : 3857 ≤ t) (hr : t ≤ 5512) :
    Blocked ⟨0,6,1,2⟩ ⟨1,0,2,5⟩ sums0612 sums1025 t := by
  exact block 3857 5512 4 ⟨false,true,true,false⟩ ⟨false,true,false,false⟩
    mixedForm0612_1025_2 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0612_1025_3 {t : ℕ} (hl : 5513 ≤ t) (hr : t ≤ 7341) :
    Blocked ⟨0,6,1,2⟩ ⟨1,0,2,5⟩ sums0612 sums1025 t := by
  exact block 5513 7341 6 ⟨false,true,false,false⟩ ⟨false,true,false,false⟩
    mixedForm0612_1025_3 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0612_1025_4 {t : ℕ} (hl : 7342 ≤ t) (hr : t ≤ 9332) :
    Blocked ⟨0,6,1,2⟩ ⟨1,0,2,5⟩ sums0612 sums1025 t := by
  exact block 7342 9332 8 ⟨false,true,false,true⟩ ⟨false,false,false,false⟩
    mixedForm0612_1025_4 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0612_1025_5 {t : ℕ} (hl : 9333 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨0,6,1,2⟩ ⟨1,0,2,5⟩ sums0612 sums1025 t := by
  exact block 9333 10000 10 ⟨false,true,false,true⟩ ⟨false,false,false,false⟩
    mixedForm0612_1025_5 rfl (by decide) (by decide +kernel) hl hr

theorem mixedCover0612_1025 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨0,6,1,2⟩ ⟨1,0,2,5⟩ sums0612 sums1025 t := by
  by_cases h0 : t ≤ 2663
  · exact mixedWindow0612_1025_0 (by omega) h0
  by_cases h1 : t ≤ 3856
  · exact mixedWindow0612_1025_1 (by omega) h1
  by_cases h2 : t ≤ 5512
  · exact mixedWindow0612_1025_2 (by omega) h2
  by_cases h3 : t ≤ 7341
  · exact mixedWindow0612_1025_3 (by omega) h3
  by_cases h4 : t ≤ 9332
  · exact mixedWindow0612_1025_4 (by omega) h4
  exact mixedWindow0612_1025_5 (by omega) hr

private theorem mixedWindow0612_2015_0 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 2270) :
    Blocked ⟨0,6,1,2⟩ ⟨2,0,1,5⟩ sums0612 sums2015 t := by
  exact block 1650 2270 1 ⟨true,false,true,true⟩ ⟨false,false,false,false⟩
    mixedForm0612_2015_0 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0612_2015_1 {t : ℕ} (hl : 2271 ≤ t) (hr : t ≤ 2996) :
    Blocked ⟨0,6,1,2⟩ ⟨2,0,1,5⟩ sums0612 sums2015 t := by
  exact block 2271 2996 2 ⟨false,true,false,false⟩ ⟨false,false,false,false⟩
    mixedForm0612_2015_1 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0612_2015_2 {t : ℕ} (hl : 2997 ≤ t) (hr : t ≤ 4978) :
    Blocked ⟨0,6,1,2⟩ ⟨2,0,1,5⟩ sums0612 sums2015 t := by
  exact block 2997 4978 3 ⟨false,true,true,true⟩ ⟨false,false,false,false⟩
    mixedForm0612_2015_2 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0612_2015_3 {t : ℕ} (hl : 4979 ≤ t) (hr : t ≤ 7021) :
    Blocked ⟨0,6,1,2⟩ ⟨2,0,1,5⟩ sums0612 sums2015 t := by
  exact block 4979 7021 5 ⟨false,true,true,false⟩ ⟨false,true,false,false⟩
    mixedForm0612_2015_3 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0612_2015_4 {t : ℕ} (hl : 7022 ≤ t) (hr : t ≤ 9151) :
    Blocked ⟨0,6,1,2⟩ ⟨2,0,1,5⟩ sums0612 sums2015 t := by
  exact block 7022 9151 7 ⟨false,true,true,true⟩ ⟨false,false,false,false⟩
    mixedForm0612_2015_4 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0612_2015_5 {t : ℕ} (hl : 9152 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨0,6,1,2⟩ ⟨2,0,1,5⟩ sums0612 sums2015 t := by
  exact block 9152 10000 9 ⟨false,true,true,true⟩ ⟨false,true,true,true⟩
    mixedForm0612_2015_5 rfl (by decide) (by decide +kernel) hl hr

theorem mixedCover0612_2015 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨0,6,1,2⟩ ⟨2,0,1,5⟩ sums0612 sums2015 t := by
  by_cases h0 : t ≤ 2270
  · exact mixedWindow0612_2015_0 (by omega) h0
  by_cases h1 : t ≤ 2996
  · exact mixedWindow0612_2015_1 (by omega) h1
  by_cases h2 : t ≤ 4978
  · exact mixedWindow0612_2015_2 (by omega) h2
  by_cases h3 : t ≤ 7021
  · exact mixedWindow0612_2015_3 (by omega) h3
  by_cases h4 : t ≤ 9151
  · exact mixedWindow0612_2015_4 (by omega) h4
  exact mixedWindow0612_2015_5 (by omega) hr

private theorem mixedWindow0612_5102_0 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 2162) :
    Blocked ⟨0,6,1,2⟩ ⟨5,1,0,2⟩ sums0612 sums5102 t := by
  exact block 1650 2162 1 ⟨true,false,true,true⟩ ⟨false,false,false,false⟩
    mixedForm0612_5102_0 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0612_5102_1 {t : ℕ} (hl : 2163 ≤ t) (hr : t ≤ 3022) :
    Blocked ⟨0,6,1,2⟩ ⟨5,1,0,2⟩ sums0612 sums5102 t := by
  exact block 2163 3022 1 ⟨false,true,true,true⟩ ⟨false,true,true,true⟩
    mixedForm0612_5102_1 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0612_5102_2 {t : ℕ} (hl : 3023 ≤ t) (hr : t ≤ 4618) :
    Blocked ⟨0,6,1,2⟩ ⟨5,1,0,2⟩ sums0612 sums5102 t := by
  exact block 3023 4618 3 ⟨false,true,true,true⟩ ⟨false,true,false,false⟩
    mixedForm0612_5102_2 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0612_5102_3 {t : ℕ} (hl : 4619 ≤ t) (hr : t ≤ 5801) :
    Blocked ⟨0,6,1,2⟩ ⟨5,1,0,2⟩ sums0612 sums5102 t := by
  exact block 4619 5801 4 ⟨true,false,true,true⟩ ⟨false,false,false,true⟩
    mixedForm0612_5102_3 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0612_5102_4 {t : ℕ} (hl : 5802 ≤ t) (hr : t ≤ 7356) :
    Blocked ⟨0,6,1,2⟩ ⟨5,1,0,2⟩ sums0612 sums5102 t := by
  exact block 5802 7356 5 ⟨false,true,true,true⟩ ⟨false,false,false,true⟩
    mixedForm0612_5102_4 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0612_5102_5 {t : ℕ} (hl : 7357 ≤ t) (hr : t ≤ 9161) :
    Blocked ⟨0,6,1,2⟩ ⟨5,1,0,2⟩ sums0612 sums5102 t := by
  exact block 7357 9161 6 ⟨false,true,true,true⟩ ⟨false,true,false,true⟩
    mixedForm0612_5102_5 rfl (by decide) (by decide +kernel) hl hr

private theorem mixedWindow0612_5102_6 {t : ℕ} (hl : 9162 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨0,6,1,2⟩ ⟨5,1,0,2⟩ sums0612 sums5102 t := by
  exact block 9162 10000 8 ⟨false,true,true,true⟩ ⟨false,true,false,true⟩
    mixedForm0612_5102_6 rfl (by decide) (by decide +kernel) hl hr

theorem mixedCover0612_5102 {t : ℕ} (hl : 1650 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨0,6,1,2⟩ ⟨5,1,0,2⟩ sums0612 sums5102 t := by
  by_cases h0 : t ≤ 2162
  · exact mixedWindow0612_5102_0 (by omega) h0
  by_cases h1 : t ≤ 3022
  · exact mixedWindow0612_5102_1 (by omega) h1
  by_cases h2 : t ≤ 4618
  · exact mixedWindow0612_5102_2 (by omega) h2
  by_cases h3 : t ≤ 5801
  · exact mixedWindow0612_5102_3 (by omega) h3
  by_cases h4 : t ≤ 7356
  · exact mixedWindow0612_5102_4 (by omega) h4
  by_cases h5 : t ≤ 9161
  · exact mixedWindow0612_5102_5 (by omega) h5
  exact mixedWindow0612_5102_6 (by omega) hr

end Erdos699.Peaks.Eight.ShortSpan.Three
