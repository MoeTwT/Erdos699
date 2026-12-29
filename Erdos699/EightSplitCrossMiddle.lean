module

public import Erdos699.EightSplitCrossWindowsA
public import Erdos699.EightSplitCrossWindowsB
public import Erdos699.EightSplitCrossWindowsC
public import Erdos699.EightSplitCrossWindowsD

/-!
# All twelve mixed orders in the middle interval
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine Abs Polynomial

set_option Elab.async false
set_option maxHeartbeats 6500000

theorem cross_middle {x y : Quad} {t : ℕ} (hc : Cross x y) (hl : 1650 ≤ t) (hu : t ≤ 10000) :
    Blocked x y (crossTable x) (crossTable y) t := by
  rcases hc with ⟨h1,h2⟩|⟨h1,h2⟩
  · rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl|rfl
    · exact mixedCover0612_2015 hl hu
    · exact mixedCover0612_5102 hl hu
    · exact mixedCover0612_1025 hl hu
    · exact mixedCover0216_2015 hl hu
    · exact mixedCover0216_5102 hl hu
    · exact mixedCover0216_1025 hl hu
  · rcases h1 with rfl|rfl|rfl <;> rcases h2 with rfl|rfl
    · exact mixedCover2015_0612 hl hu
    · exact mixedCover2015_0216 hl hu
    · exact mixedCover5102_0612 hl hu
    · exact mixedCover5102_0216 hl hu
    · exact mixedCover1025_0612 hl hu
    · exact mixedCover1025_0216 hl hu

end Erdos699.Peaks.Eight.ShortSpan.Three
