module

public import Erdos699.EightTripleForms2015
public import Erdos699.EightTripleWindows

/-!
# Covering the interval of short spans beginning in 2015
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine Abs Polynomial

set_option Elab.async false
set_option maxHeartbeats 6500000

private theorem window2015_2015_0 {t : ℕ} (hl : 2719 ≤ t) (hr : t ≤ 3769) :
    Blocked ⟨2,0,1,5⟩ ⟨2,0,1,5⟩ sums2015 sums2015 t := by
  exact block 2719 3769 3 ⟨false,false,true,true⟩ ⟨false,false,false,false⟩
    form2015_2015_0 rfl (by decide) (by decide +kernel) hl hr

private theorem window2015_2015_1 {t : ℕ} (hl : 3769 ≤ t) (hr : t ≤ 5176) :
    Blocked ⟨2,0,1,5⟩ ⟨2,0,1,5⟩ sums2015 sums2015 t := by
  exact block 3769 5176 4 ⟨false,true,true,false⟩ ⟨false,false,false,false⟩
    form2015_2015_1 rfl (by decide) (by decide +kernel) hl hr

private theorem window2015_2015_2 {t : ℕ} (hl : 5176 ≤ t) (hr : t ≤ 7050) :
    Blocked ⟨2,0,1,5⟩ ⟨2,0,1,5⟩ sums2015 sums2015 t := by
  exact block 5176 7050 5 ⟨false,false,false,true⟩ ⟨false,false,false,false⟩
    form2015_2015_2 rfl (by decide) (by decide +kernel) hl hr

private theorem window2015_2015_3 {t : ℕ} (hl : 7050 ≤ t) (hr : t ≤ 9490) :
    Blocked ⟨2,0,1,5⟩ ⟨2,0,1,5⟩ sums2015 sums2015 t := by
  exact block 7050 9490 8 ⟨false,false,false,false⟩ ⟨false,false,false,false⟩
    form2015_2015_3 rfl (by decide) (by decide +kernel) hl hr

private theorem window2015_2015_4 {t : ℕ} (hl : 9490 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨2,0,1,5⟩ ⟨2,0,1,5⟩ sums2015 sums2015 t := by
  exact block 9490 10000 7 ⟨true,true,false,true⟩ ⟨false,false,false,false⟩
    form2015_2015_4 rfl (by decide) (by decide +kernel) hl hr

theorem cover2015_2015 {t : ℕ} (hl : 2719 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨2,0,1,5⟩ ⟨2,0,1,5⟩ sums2015 sums2015 t := by
  by_cases h0 : t ≤ 3769
  · exact window2015_2015_0 (by omega) h0
  by_cases h1 : t ≤ 5176
  · exact window2015_2015_1 (by omega) h1
  by_cases h2 : t ≤ 7050
  · exact window2015_2015_2 (by omega) h2
  by_cases h3 : t ≤ 9490
  · exact window2015_2015_3 (by omega) h3
  exact window2015_2015_4 (by omega) hr

private theorem window2015_5102_0 {t : ℕ} (hl : 1900 ≤ t) (hr : t ≤ 3063) :
    Blocked ⟨2,0,1,5⟩ ⟨5,1,0,2⟩ sums2015 sums5102 t := by
  exact block 1900 3063 2 ⟨false,false,true,true⟩ ⟨false,false,false,false⟩
    form2015_5102_0 rfl (by decide) (by decide +kernel) hl hr

private theorem window2015_5102_1 {t : ℕ} (hl : 3063 ≤ t) (hr : t ≤ 4168) :
    Blocked ⟨2,0,1,5⟩ ⟨5,1,0,2⟩ sums2015 sums5102 t := by
  exact block 3063 4168 3 ⟨false,true,true,true⟩ ⟨false,false,false,false⟩
    form2015_5102_1 rfl (by decide) (by decide +kernel) hl hr

private theorem window2015_5102_2 {t : ℕ} (hl : 4168 ≤ t) (hr : t ≤ 5788) :
    Blocked ⟨2,0,1,5⟩ ⟨5,1,0,2⟩ sums2015 sums5102 t := by
  exact block 4168 5788 4 ⟨false,true,false,false⟩ ⟨false,false,false,false⟩
    form2015_5102_2 rfl (by decide) (by decide +kernel) hl hr

private theorem window2015_5102_3 {t : ℕ} (hl : 5788 ≤ t) (hr : t ≤ 7496) :
    Blocked ⟨2,0,1,5⟩ ⟨5,1,0,2⟩ sums2015 sums5102 t := by
  exact block 5788 7496 6 ⟨false,true,true,true⟩ ⟨false,false,false,false⟩
    form2015_5102_3 rfl (by decide) (by decide +kernel) hl hr

private theorem window2015_5102_4 {t : ℕ} (hl : 7496 ≤ t) (hr : t ≤ 9225) :
    Blocked ⟨2,0,1,5⟩ ⟨5,1,0,2⟩ sums2015 sums5102 t := by
  exact block 7496 9225 6 ⟨true,true,false,true⟩ ⟨false,false,false,false⟩
    form2015_5102_4 rfl (by decide) (by decide +kernel) hl hr

private theorem window2015_5102_5 {t : ℕ} (hl : 9225 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨2,0,1,5⟩ ⟨5,1,0,2⟩ sums2015 sums5102 t := by
  exact block 9225 10000 8 ⟨false,false,false,false⟩ ⟨false,false,false,false⟩
    form2015_5102_5 rfl (by decide) (by decide +kernel) hl hr

theorem cover2015_5102 {t : ℕ} (hl : 1900 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨2,0,1,5⟩ ⟨5,1,0,2⟩ sums2015 sums5102 t := by
  by_cases h0 : t ≤ 3063
  · exact window2015_5102_0 (by omega) h0
  by_cases h1 : t ≤ 4168
  · exact window2015_5102_1 (by omega) h1
  by_cases h2 : t ≤ 5788
  · exact window2015_5102_2 (by omega) h2
  by_cases h3 : t ≤ 7496
  · exact window2015_5102_3 (by omega) h3
  by_cases h4 : t ≤ 9225
  · exact window2015_5102_4 (by omega) h4
  exact window2015_5102_5 (by omega) hr

private theorem window2015_1025_0 {t : ℕ} (hl : 1900 ≤ t) (hr : t ≤ 2275) :
    Blocked ⟨2,0,1,5⟩ ⟨1,0,2,5⟩ sums2015 sums1025 t := by
  exact block 1900 2275 1 ⟨true,true,false,true⟩ ⟨false,false,false,false⟩
    form2015_1025_0 rfl (by decide) (by decide +kernel) hl hr

private theorem window2015_1025_1 {t : ℕ} (hl : 2275 ≤ t) (hr : t ≤ 3089) :
    Blocked ⟨2,0,1,5⟩ ⟨1,0,2,5⟩ sums2015 sums1025 t := by
  exact block 2275 3089 2 ⟨false,true,true,false⟩ ⟨false,false,false,false⟩
    form2015_1025_1 rfl (by decide) (by decide +kernel) hl hr

private theorem window2015_1025_2 {t : ℕ} (hl : 3089 ≤ t) (hr : t ≤ 4642) :
    Blocked ⟨2,0,1,5⟩ ⟨1,0,2,5⟩ sums2015 sums1025 t := by
  exact block 3089 4642 4 ⟨false,false,false,false⟩ ⟨false,false,false,false⟩
    form2015_1025_2 rfl (by decide) (by decide +kernel) hl hr

private theorem window2015_1025_3 {t : ℕ} (hl : 4642 ≤ t) (hr : t ≤ 6232) :
    Blocked ⟨2,0,1,5⟩ ⟨1,0,2,5⟩ sums2015 sums1025 t := by
  exact block 4642 6232 4 ⟨true,true,false,false⟩ ⟨true,false,false,false⟩
    form2015_1025_3 rfl (by decide) (by decide +kernel) hl hr

private theorem window2015_1025_4 {t : ℕ} (hl : 6232 ≤ t) (hr : t ≤ 8222) :
    Blocked ⟨2,0,1,5⟩ ⟨1,0,2,5⟩ sums2015 sums1025 t := by
  exact block 6232 8222 6 ⟨true,true,false,false⟩ ⟨false,false,false,false⟩
    form2015_1025_4 rfl (by decide) (by decide +kernel) hl hr

private theorem window2015_1025_5 {t : ℕ} (hl : 8222 ≤ t) (hr : t ≤ 9935) :
    Blocked ⟨2,0,1,5⟩ ⟨1,0,2,5⟩ sums2015 sums1025 t := by
  exact block 8222 9935 7 ⟨true,true,false,false⟩ ⟨false,true,false,false⟩
    form2015_1025_5 rfl (by decide) (by decide +kernel) hl hr

private theorem window2015_1025_6 {t : ℕ} (hl : 9935 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨2,0,1,5⟩ ⟨1,0,2,5⟩ sums2015 sums1025 t := by
  exact block 9935 10000 7 ⟨true,true,false,false⟩ ⟨false,false,false,false⟩
    form2015_1025_6 rfl (by decide) (by decide +kernel) hl hr

theorem cover2015_1025 {t : ℕ} (hl : 1900 ≤ t) (hr : t ≤ 10000) :
    Blocked ⟨2,0,1,5⟩ ⟨1,0,2,5⟩ sums2015 sums1025 t := by
  by_cases h0 : t ≤ 2275
  · exact window2015_1025_0 (by omega) h0
  by_cases h1 : t ≤ 3089
  · exact window2015_1025_1 (by omega) h1
  by_cases h2 : t ≤ 4642
  · exact window2015_1025_2 (by omega) h2
  by_cases h3 : t ≤ 6232
  · exact window2015_1025_3 (by omega) h3
  by_cases h4 : t ≤ 8222
  · exact window2015_1025_4 (by omega) h4
  by_cases h5 : t ≤ 9935
  · exact window2015_1025_5 (by omega) h5
  exact window2015_1025_6 (by omega) hr

end Erdos699.Peaks.Eight.ShortSpan.Three
