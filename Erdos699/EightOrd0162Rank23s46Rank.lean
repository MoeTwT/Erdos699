module

public import Erdos699.EightNext25RankFloor
public import Erdos699.EightOrd0162Rank23s46CellsData
public import Erdos699.EightOrd0162Rank23s46Packed
public import Erdos699.EightOrd0162Rank23s46Exact0
public import Erdos699.EightOrd0162Rank23s46Exact1
public import Erdos699.EightOrd0162Rank23s46Exact2
public import Erdos699.EightOrd0162Rank23s46Exact3
public import Erdos699.EightOrd0162Rank23s46Exact4
public import Erdos699.EightOrd0162Rank23s46Exact5
public import Erdos699.EightOrd0162Rank23s46Exact6
public import Erdos699.EightOrd0162Rank23s46Exact7
public import Erdos699.EightOrd0162Rank23s46Wide0
public import Erdos699.EightOrd0162Rank23s46Wide1
public import Erdos699.EightOrd0162Rank23s46Wide2
public import Erdos699.EightOrd0162Rank23s46Wide3
public import Erdos699.EightOrd0162Rank23s46Wide4
public import Erdos699.EightOrd0162Rank23s46Wide5
public import Erdos699.EightOrd0162Rank23s46Wide6
public import Erdos699.EightOrd0162Rank23s46Wide7
public import Erdos699.EightOrd0162Rank23s46Wide8
public import Erdos699.EightOrd0162Rank23s46Wide9
public import Erdos699.EightOrd0162Rank23s46Wide10
public import Erdos699.EightOrd0162Rank23s46Wide11

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s46Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

theorem plus_ones : ones plus4 = true := by decide +kernel
theorem minus_ones : ones minus4 = true := by decide +kernel

theorem start4 :
    RankSlice.Checked Cell.z plus4 minus4 fees4 0 cells := by
  unfold cells
  exact RankSlice.Checked.append Cell.z (a:=cells0) (b:=(cells1 ++ cells2)) (s:=0) (t:=1620)
      prefix0_sound cells0_length (RankSlice.Checked.append Cell.z (a:=cells1) (b:=cells2) (s:=1620) (t:=3072)
      prefix1_sound cells1_length (prefix2_sound))

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 603979776 := by
  rw [cells_length]
  exact Bands.join (exact_band plus_ones minus_ones
      (Packed.join
      (Packed.join
      (Packed.join
      windows0
      windows1)
      (Packed.join
      windows2
      windows3))
      (Packed.join
      (Packed.join
      windows4
      windows5)
      (Packed.join
      windows6
      windows7))))
      (Bands.join
      (Bands.join
      (Bands.join
      wide0
      (Bands.join
      wide1
      wide2))
      (Bands.join
      wide3
      (Bands.join
      wide4
      wide5)))
      (Bands.join
      (Bands.join
      wide6
      (Bands.join
      wide7
      wide8))
      (Bands.join
      wide9
      (Bands.join
      wide10
      wide11))))

theorem all_powers (r : ℕ) :
    Test pos neg fees4 (mult r) (10000*r) (574*r) (2400000*r) scale :=
  test_of_slices cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 2175 0 4273 3552 574 4321 82278 :=
  Erdos699.Peaks.Eight.Hk.pairRank_of_floor (F:=331) entropy all_powers (by decide)
    (by decide) (by decide +kernel) (by decide)

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s46Floor
