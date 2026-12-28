module

public import Erdos699.EightTripleForms5102
public import Erdos699.EightTripleWindows

/-!
# Covering the interval of short spans beginning in 5102
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine Abs Polynomial

set_option Elab.async false
set_option maxHeartbeats 6500000

private theorem window5102_2015_0 {t : ℕ} (hl : 1900 ≤ t) (hr : t ≤ 2169) :
    Blocked ⟨5,1,0,2⟩ ⟨2,0,1,5⟩ sums5102 sums2015 t := by
  exact block 1900 2169 1 ⟨false,true,true,true⟩ ⟨false,false,false,false⟩
    form5102_2015_0 rfl (by decide) (by decide +kernel) hl hr

private theorem window5102_2015_1 {t : ℕ} (hl : 2169 ≤ t) (hr : t ≤ 3304) :
    Blocked ⟨5,1,0,2⟩ ⟨2,0,1,5⟩ sums5102 sums2015 t := by
  exact block 2169 3304 2 ⟨true,true,false,false⟩ ⟨false,false,false,false⟩
    form5102_2015_1 rfl (by decide) (by decide +kernel) hl hr

private theorem window5102_2015_2 {t : ℕ} (hl : 3304 ≤ t) (hr : t ≤ 4491) :
    Blocked ⟨5,1,0,2⟩ ⟨2,0,1,5⟩ sums5102 sums2015 t := by
  exact block 3304 4491 3 ⟨true,false,false,true⟩ ⟨false,false,false,false⟩
    form5102_2015_2 rfl (by decide) (by decide +kernel) hl hr

private theorem window5102_2015_3 {t : ℕ} (hl : 4491 ≤ t) (hr : t ≤ 5612) :
    Blocked ⟨5,1,0,2⟩ ⟨2,0,1,5⟩ sums5102 sums2015 t := by
  exact block 4491 5612 4 ⟨true,true,true,false⟩ ⟨false,false,false,false⟩
    form5102_2015_3 rfl (by decide) (by decide +kernel) hl hr

private theorem window5102_2015_4 {t : ℕ} (hl : 5612 ≤ t) (hr : t ≤ 6984) :
    Blocked ⟨5,1,0,2⟩ ⟨2,0,1,5⟩ sums5102 sums2015 t := by
  exact block 5612 6984 6 ⟨true,false,false,false⟩ ⟨false,false,false,false⟩
    form5102_2015_4 rfl (by decide) (by decide +kernel) hl hr

private theorem window5102_2015_5 {t : ℕ} (hl : 6984 ≤ t) (hr : t ≤ 8410) :
    Blocked ⟨5,1,0,2⟩ ⟨2,0,1,5⟩ sums5102 sums2015 t := by
  exact block 6984 8410 7 ⟨false,true,true,false⟩ ⟨false,false,false,false⟩
    form5102_2015_5 rfl (by decide) (by decide +kernel) hl hr

private theorem window5102_2015_6 {t : ℕ} (hl : 8410 ≤ t) (hr : t ≤ 9867) :
    Blocked ⟨5,1,0,2⟩ ⟨2,0,1,5⟩ sums5102 sums2015 t := by
  exact block 8410 9867 8 ⟨true,false,false,false⟩ ⟨false,false,false,false⟩
    form5102_2015_6 rfl (by decide) (by decide +kernel) hl hr

private theorem window5102_2015_7 {t : ℕ} (hl : 9867 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨5,1,0,2⟩ ⟨2,0,1,5⟩ sums5102 sums2015 t := by
  exact block 9867 10000 8 ⟨false,false,false,false⟩ ⟨false,false,false,false⟩
    form5102_2015_7 rfl (by decide) (by decide +kernel) hl hr

theorem cover5102_2015 {t : ℕ} (hl : 1900 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨5,1,0,2⟩ ⟨2,0,1,5⟩ sums5102 sums2015 t := by
  by_cases h0 : t ≤ 2169
  · exact window5102_2015_0 (by omega) h0
  by_cases h1 : t ≤ 3304
  · exact window5102_2015_1 (by omega) h1
  by_cases h2 : t ≤ 4491
  · exact window5102_2015_2 (by omega) h2
  by_cases h3 : t ≤ 5612
  · exact window5102_2015_3 (by omega) h3
  by_cases h4 : t ≤ 6984
  · exact window5102_2015_4 (by omega) h4
  by_cases h5 : t ≤ 8410
  · exact window5102_2015_5 (by omega) h5
  by_cases h6 : t ≤ 9867
  · exact window5102_2015_6 (by omega) h6
  exact window5102_2015_7 (by omega) hr

private theorem window5102_5102_0 {t : ℕ} (hl : 2719 ≤ t) (hr : t ≤ 3544) :
    Blocked ⟨5,1,0,2⟩ ⟨5,1,0,2⟩ sums5102 sums5102 t := by
  exact block 2719 3544 2 ⟨true,true,true,false⟩ ⟨false,false,false,false⟩
    form5102_5102_0 rfl (by decide) (by decide +kernel) hl hr

private theorem window5102_5102_1 {t : ℕ} (hl : 3544 ≤ t) (hr : t ≤ 3897) :
    Blocked ⟨5,1,0,2⟩ ⟨5,1,0,2⟩ sums5102 sums5102 t := by
  exact block 3544 3897 3 ⟨true,true,false,false⟩ ⟨false,false,false,false⟩
    form5102_5102_1 rfl (by decide) (by decide +kernel) hl hr

private theorem window5102_5102_2 {t : ℕ} (hl : 3897 ≤ t) (hr : t ≤ 5065) :
    Blocked ⟨5,1,0,2⟩ ⟨5,1,0,2⟩ sums5102 sums5102 t := by
  exact block 3897 5065 4 ⟨false,true,true,false⟩ ⟨false,false,false,false⟩
    form5102_5102_2 rfl (by decide) (by decide +kernel) hl hr

private theorem window5102_5102_3 {t : ℕ} (hl : 5065 ≤ t) (hr : t ≤ 6680) :
    Blocked ⟨5,1,0,2⟩ ⟨5,1,0,2⟩ sums5102 sums5102 t := by
  exact block 5065 6680 5 ⟨false,false,false,false⟩ ⟨false,false,false,false⟩
    form5102_5102_3 rfl (by decide) (by decide +kernel) hl hr

private theorem window5102_5102_4 {t : ℕ} (hl : 6680 ≤ t) (hr : t ≤ 8642) :
    Blocked ⟨5,1,0,2⟩ ⟨5,1,0,2⟩ sums5102 sums5102 t := by
  exact block 6680 8642 6 ⟨true,true,false,false⟩ ⟨false,false,false,false⟩
    form5102_5102_4 rfl (by decide) (by decide +kernel) hl hr

private theorem window5102_5102_5 {t : ℕ} (hl : 8642 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨5,1,0,2⟩ ⟨5,1,0,2⟩ sums5102 sums5102 t := by
  exact block 8642 10000 7 ⟨true,true,false,false⟩ ⟨false,false,false,false⟩
    form5102_5102_5 rfl (by decide) (by decide +kernel) hl hr

theorem cover5102_5102 {t : ℕ} (hl : 2719 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨5,1,0,2⟩ ⟨5,1,0,2⟩ sums5102 sums5102 t := by
  by_cases h0 : t ≤ 3544
  · exact window5102_5102_0 (by omega) h0
  by_cases h1 : t ≤ 3897
  · exact window5102_5102_1 (by omega) h1
  by_cases h2 : t ≤ 5065
  · exact window5102_5102_2 (by omega) h2
  by_cases h3 : t ≤ 6680
  · exact window5102_5102_3 (by omega) h3
  by_cases h4 : t ≤ 8642
  · exact window5102_5102_4 (by omega) h4
  exact window5102_5102_5 (by omega) hr

private theorem window5102_1025_0 {t : ℕ} (hl : 1900 ≤ t) (hr : t ≤ 2166) :
    Blocked ⟨5,1,0,2⟩ ⟨1,0,2,5⟩ sums5102 sums1025 t := by
  exact block 1900 2166 1 ⟨false,true,true,true⟩ ⟨false,false,false,false⟩
    form5102_1025_0 rfl (by decide) (by decide +kernel) hl hr

private theorem window5102_1025_1 {t : ℕ} (hl : 2166 ≤ t) (hr : t ≤ 3315) :
    Blocked ⟨5,1,0,2⟩ ⟨1,0,2,5⟩ sums5102 sums1025 t := by
  exact block 2166 3315 2 ⟨true,true,false,false⟩ ⟨false,false,false,false⟩
    form5102_1025_1 rfl (by decide) (by decide +kernel) hl hr

private theorem window5102_1025_2 {t : ℕ} (hl : 3315 ≤ t) (hr : t ≤ 4406) :
    Blocked ⟨5,1,0,2⟩ ⟨1,0,2,5⟩ sums5102 sums1025 t := by
  exact block 3315 4406 3 ⟨true,false,false,true⟩ ⟨false,false,false,false⟩
    form5102_1025_2 rfl (by decide) (by decide +kernel) hl hr

private theorem window5102_1025_3 {t : ℕ} (hl : 4406 ≤ t) (hr : t ≤ 5448) :
    Blocked ⟨5,1,0,2⟩ ⟨1,0,2,5⟩ sums5102 sums1025 t := by
  exact block 4406 5448 4 ⟨true,false,true,true⟩ ⟨false,false,false,false⟩
    form5102_1025_3 rfl (by decide) (by decide +kernel) hl hr

private theorem window5102_1025_4 {t : ℕ} (hl : 5448 ≤ t) (hr : t ≤ 6410) :
    Blocked ⟨5,1,0,2⟩ ⟨1,0,2,5⟩ sums5102 sums1025 t := by
  exact block 5448 6410 4 ⟨true,true,false,false⟩ ⟨true,false,false,false⟩
    form5102_1025_4 rfl (by decide) (by decide +kernel) hl hr

private theorem window5102_1025_5 {t : ℕ} (hl : 6410 ≤ t) (hr : t ≤ 7689) :
    Blocked ⟨5,1,0,2⟩ ⟨1,0,2,5⟩ sums5102 sums1025 t := by
  exact block 6410 7689 6 ⟨true,false,false,false⟩ ⟨false,false,false,false⟩
    form5102_1025_5 rfl (by decide) (by decide +kernel) hl hr

private theorem window5102_1025_6 {t : ℕ} (hl : 7689 ≤ t) (hr : t ≤ 8621) :
    Blocked ⟨5,1,0,2⟩ ⟨1,0,2,5⟩ sums5102 sums1025 t := by
  exact block 7689 8621 8 ⟨true,false,false,false⟩ ⟨false,false,false,false⟩
    form5102_1025_6 rfl (by decide) (by decide +kernel) hl hr

private theorem window5102_1025_7 {t : ℕ} (hl : 8621 ≤ t) (hr : t ≤ 9656) :
    Blocked ⟨5,1,0,2⟩ ⟨1,0,2,5⟩ sums5102 sums1025 t := by
  exact block 8621 9656 7 ⟨true,true,true,false⟩ ⟨true,true,false,false⟩
    form5102_1025_7 rfl (by decide) (by decide +kernel) hl hr

private theorem window5102_1025_8 {t : ℕ} (hl : 9656 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨5,1,0,2⟩ ⟨1,0,2,5⟩ sums5102 sums1025 t := by
  exact block 9656 10000 7 ⟨true,true,false,false⟩ ⟨false,false,false,false⟩
    form5102_1025_8 rfl (by decide) (by decide +kernel) hl hr

theorem cover5102_1025 {t : ℕ} (hl : 1900 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨5,1,0,2⟩ ⟨1,0,2,5⟩ sums5102 sums1025 t := by
  by_cases h0 : t ≤ 2166
  · exact window5102_1025_0 (by omega) h0
  by_cases h1 : t ≤ 3315
  · exact window5102_1025_1 (by omega) h1
  by_cases h2 : t ≤ 4406
  · exact window5102_1025_2 (by omega) h2
  by_cases h3 : t ≤ 5448
  · exact window5102_1025_3 (by omega) h3
  by_cases h4 : t ≤ 6410
  · exact window5102_1025_4 (by omega) h4
  by_cases h5 : t ≤ 7689
  · exact window5102_1025_5 (by omega) h5
  by_cases h6 : t ≤ 8621
  · exact window5102_1025_6 (by omega) h6
  by_cases h7 : t ≤ 9656
  · exact window5102_1025_7 (by omega) h7
  exact window5102_1025_8 (by omega) hr

end Erdos699.Peaks.Eight.ShortSpan.Three
