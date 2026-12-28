module

public import Erdos699.EightTripleForms1025
public import Erdos699.EightTripleWindows

/-!
# Covering the interval of short spans beginning in 1025
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine Abs Polynomial

set_option Elab.async false
set_option maxHeartbeats 6500000

private theorem window1025_2015_0 {t : ℕ} (hl : 1900 ≤ t) (hr : t ≤ 2301) :
    Blocked ⟨1,0,2,5⟩ ⟨2,0,1,5⟩ sums1025 sums2015 t := by
  exact block 1900 2301 1 ⟨true,true,true,false⟩ ⟨false,false,false,false⟩
    form1025_2015_0 rfl (by decide) (by decide +kernel) hl hr

private theorem window1025_2015_1 {t : ℕ} (hl : 2301 ≤ t) (hr : t ≤ 3231) :
    Blocked ⟨1,0,2,5⟩ ⟨2,0,1,5⟩ sums1025 sums2015 t := by
  exact block 2301 3231 2 ⟨true,true,false,false⟩ ⟨false,false,false,false⟩
    form1025_2015_1 rfl (by decide) (by decide +kernel) hl hr

private theorem window1025_2015_2 {t : ℕ} (hl : 3231 ≤ t) (hr : t ≤ 4820) :
    Blocked ⟨1,0,2,5⟩ ⟨2,0,1,5⟩ sums1025 sums2015 t := by
  exact block 3231 4820 4 ⟨false,false,false,false⟩ ⟨false,false,false,false⟩
    form1025_2015_2 rfl (by decide) (by decide +kernel) hl hr

private theorem window1025_2015_3 {t : ℕ} (hl : 4820 ≤ t) (hr : t ≤ 6594) :
    Blocked ⟨1,0,2,5⟩ ⟨2,0,1,5⟩ sums1025 sums2015 t := by
  exact block 4820 6594 5 ⟨true,false,false,true⟩ ⟨false,false,false,false⟩
    form1025_2015_3 rfl (by decide) (by decide +kernel) hl hr

private theorem window1025_2015_4 {t : ℕ} (hl : 6594 ≤ t) (hr : t ≤ 8421) :
    Blocked ⟨1,0,2,5⟩ ⟨2,0,1,5⟩ sums1025 sums2015 t := by
  exact block 6594 8421 6 ⟨true,true,true,false⟩ ⟨false,true,true,false⟩
    form1025_2015_4 rfl (by decide) (by decide +kernel) hl hr

private theorem window1025_2015_5 {t : ℕ} (hl : 8421 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨1,0,2,5⟩ ⟨2,0,1,5⟩ sums1025 sums2015 t := by
  exact block 8421 10000 8 ⟨true,true,false,false⟩ ⟨false,false,false,false⟩
    form1025_2015_5 rfl (by decide) (by decide +kernel) hl hr

theorem cover1025_2015 {t : ℕ} (hl : 1900 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨1,0,2,5⟩ ⟨2,0,1,5⟩ sums1025 sums2015 t := by
  by_cases h0 : t ≤ 2301
  · exact window1025_2015_0 (by omega) h0
  by_cases h1 : t ≤ 3231
  · exact window1025_2015_1 (by omega) h1
  by_cases h2 : t ≤ 4820
  · exact window1025_2015_2 (by omega) h2
  by_cases h3 : t ≤ 6594
  · exact window1025_2015_3 (by omega) h3
  by_cases h4 : t ≤ 8421
  · exact window1025_2015_4 (by omega) h4
  exact window1025_2015_5 (by omega) hr

private theorem window1025_5102_0 {t : ℕ} (hl : 1900 ≤ t) (hr : t ≤ 3129) :
    Blocked ⟨1,0,2,5⟩ ⟨5,1,0,2⟩ sums1025 sums5102 t := by
  exact block 1900 3129 2 ⟨false,false,true,true⟩ ⟨false,false,false,false⟩
    form1025_5102_0 rfl (by decide) (by decide +kernel) hl hr

private theorem window1025_5102_1 {t : ℕ} (hl : 3129 ≤ t) (hr : t ≤ 4264) :
    Blocked ⟨1,0,2,5⟩ ⟨5,1,0,2⟩ sums1025 sums5102 t := by
  exact block 3129 4264 3 ⟨false,true,false,false⟩ ⟨false,false,false,false⟩
    form1025_5102_1 rfl (by decide) (by decide +kernel) hl hr

private theorem window1025_5102_2 {t : ℕ} (hl : 4264 ≤ t) (hr : t ≤ 5886) :
    Blocked ⟨1,0,2,5⟩ ⟨5,1,0,2⟩ sums1025 sums5102 t := by
  exact block 4264 5886 4 ⟨false,true,true,false⟩ ⟨false,false,false,false⟩
    form1025_5102_2 rfl (by decide) (by decide +kernel) hl hr

private theorem window1025_5102_3 {t : ℕ} (hl : 5886 ≤ t) (hr : t ≤ 7527) :
    Blocked ⟨1,0,2,5⟩ ⟨5,1,0,2⟩ sums1025 sums5102 t := by
  exact block 5886 7527 6 ⟨false,true,true,true⟩ ⟨false,false,false,false⟩
    form1025_5102_3 rfl (by decide) (by decide +kernel) hl hr

private theorem window1025_5102_4 {t : ℕ} (hl : 7527 ≤ t) (hr : t ≤ 8466) :
    Blocked ⟨1,0,2,5⟩ ⟨5,1,0,2⟩ sums1025 sums5102 t := by
  exact block 7527 8466 6 ⟨false,true,true,false⟩ ⟨false,true,true,false⟩
    form1025_5102_4 rfl (by decide) (by decide +kernel) hl hr

private theorem window1025_5102_5 {t : ℕ} (hl : 8466 ≤ t) (hr : t ≤ 9724) :
    Blocked ⟨1,0,2,5⟩ ⟨5,1,0,2⟩ sums1025 sums5102 t := by
  exact block 8466 9724 8 ⟨false,true,false,false⟩ ⟨false,false,false,false⟩
    form1025_5102_5 rfl (by decide) (by decide +kernel) hl hr

private theorem window1025_5102_6 {t : ℕ} (hl : 9724 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨1,0,2,5⟩ ⟨5,1,0,2⟩ sums1025 sums5102 t := by
  exact block 9724 10000 7 ⟨false,true,false,true⟩ ⟨false,false,false,false⟩
    form1025_5102_6 rfl (by decide) (by decide +kernel) hl hr

theorem cover1025_5102 {t : ℕ} (hl : 1900 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨1,0,2,5⟩ ⟨5,1,0,2⟩ sums1025 sums5102 t := by
  by_cases h0 : t ≤ 3129
  · exact window1025_5102_0 (by omega) h0
  by_cases h1 : t ≤ 4264
  · exact window1025_5102_1 (by omega) h1
  by_cases h2 : t ≤ 5886
  · exact window1025_5102_2 (by omega) h2
  by_cases h3 : t ≤ 7527
  · exact window1025_5102_3 (by omega) h3
  by_cases h4 : t ≤ 8466
  · exact window1025_5102_4 (by omega) h4
  by_cases h5 : t ≤ 9724
  · exact window1025_5102_5 (by omega) h5
  exact window1025_5102_6 (by omega) hr

private theorem window1025_1025_0 {t : ℕ} (hl : 2719 ≤ t) (hr : t ≤ 3794) :
    Blocked ⟨1,0,2,5⟩ ⟨1,0,2,5⟩ sums1025 sums1025 t := by
  exact block 2719 3794 3 ⟨false,false,true,true⟩ ⟨false,false,false,false⟩
    form1025_1025_0 rfl (by decide) (by decide +kernel) hl hr

private theorem window1025_1025_1 {t : ℕ} (hl : 3794 ≤ t) (hr : t ≤ 5015) :
    Blocked ⟨1,0,2,5⟩ ⟨1,0,2,5⟩ sums1025 sums1025 t := by
  exact block 3794 5015 3 ⟨true,true,false,true⟩ ⟨false,false,false,false⟩
    form1025_1025_1 rfl (by decide) (by decide +kernel) hl hr

private theorem window1025_1025_2 {t : ℕ} (hl : 5015 ≤ t) (hr : t ≤ 6813) :
    Blocked ⟨1,0,2,5⟩ ⟨1,0,2,5⟩ sums1025 sums1025 t := by
  exact block 5015 6813 5 ⟨false,false,false,false⟩ ⟨false,false,false,false⟩
    form1025_1025_2 rfl (by decide) (by decide +kernel) hl hr

private theorem window1025_1025_3 {t : ℕ} (hl : 6813 ≤ t) (hr : t ≤ 9573) :
    Blocked ⟨1,0,2,5⟩ ⟨1,0,2,5⟩ sums1025 sums1025 t := by
  exact block 6813 9573 8 ⟨false,false,false,false⟩ ⟨false,false,false,false⟩
    form1025_1025_3 rfl (by decide) (by decide +kernel) hl hr

private theorem window1025_1025_4 {t : ℕ} (hl : 9573 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨1,0,2,5⟩ ⟨1,0,2,5⟩ sums1025 sums1025 t := by
  exact block 9573 10000 8 ⟨false,false,false,false⟩ ⟨false,false,false,false⟩
    form1025_1025_4 rfl (by decide) (by decide +kernel) hl hr

theorem cover1025_1025 {t : ℕ} (hl : 2719 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨1,0,2,5⟩ ⟨1,0,2,5⟩ sums1025 sums1025 t := by
  by_cases h0 : t ≤ 3794
  · exact window1025_1025_0 (by omega) h0
  by_cases h1 : t ≤ 5015
  · exact window1025_1025_1 (by omega) h1
  by_cases h2 : t ≤ 6813
  · exact window1025_1025_2 (by omega) h2
  by_cases h3 : t ≤ 9573
  · exact window1025_1025_3 (by omega) h3
  exact window1025_1025_4 (by omega) hr

end Erdos699.Peaks.Eight.ShortSpan.Three
