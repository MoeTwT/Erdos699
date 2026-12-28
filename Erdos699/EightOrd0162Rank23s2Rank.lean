module

public import Erdos699.EightNext25RankFloor
public import Erdos699.EightOrd0162Rank23s2CellsData
public import Erdos699.EightOrd0162Rank23s2Packed
public import Erdos699.EightOrd0162Rank23s2Exact0
public import Erdos699.EightOrd0162Rank23s2Exact1
public import Erdos699.EightOrd0162Rank23s2Exact2
public import Erdos699.EightOrd0162Rank23s2Exact3
public import Erdos699.EightOrd0162Rank23s2Exact4
public import Erdos699.EightOrd0162Rank23s2Exact5
public import Erdos699.EightOrd0162Rank23s2Exact6
public import Erdos699.EightOrd0162Rank23s2Exact7
public import Erdos699.EightOrd0162Rank23s2Exact8
public import Erdos699.EightOrd0162Rank23s2Exact9
public import Erdos699.EightOrd0162Rank23s2Wide0
public import Erdos699.EightOrd0162Rank23s2Wide1
public import Erdos699.EightOrd0162Rank23s2Wide2
public import Erdos699.EightOrd0162Rank23s2Wide3
public import Erdos699.EightOrd0162Rank23s2Wide4
public import Erdos699.EightOrd0162Rank23s2Wide5
public import Erdos699.EightOrd0162Rank23s2Wide6
public import Erdos699.EightOrd0162Rank23s2Wide7
public import Erdos699.EightOrd0162Rank23s2Wide8
public import Erdos699.EightOrd0162Rank23s2Wide9
public import Erdos699.EightOrd0162Rank23s2Wide10
public import Erdos699.EightOrd0162Rank23s2Wide11

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s2Floor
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
  exact RankSlice.Checked.append Cell.z (a:=cells0) (b:=(cells1 ++ (cells2 ++ (cells3 ++ cells4)))) (s:=0) (t:=1539)
      prefix0_sound cells0_length (RankSlice.Checked.append Cell.z (a:=cells1) (b:=(cells2 ++ (cells3 ++ cells4))) (s:=1539) (t:=3013)
      prefix1_sound cells1_length (RankSlice.Checked.append Cell.z (a:=cells2) (b:=(cells3 ++ cells4)) (s:=3013) (t:=4399)
      prefix2_sound cells2_length (RankSlice.Checked.append Cell.z (a:=cells3) (b:=cells4) (s:=4399) (t:=5847)
      prefix3_sound cells3_length (prefix4_sound))))

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 805306368 := by
  rw [cells_length]
  exact Bands.join (exact_band plus_ones minus_ones
      (Packed.join
      (Packed.join
      (Packed.join
      windows0
      windows1)
      (Packed.join
      windows2
      (Packed.join
      windows3
      windows4)))
      (Packed.join
      (Packed.join
      windows5
      windows6)
      (Packed.join
      windows7
      (Packed.join
      windows8
      windows9)))))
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
    Test pos neg fees4 (mult r) (10000*r) (408*r) (3020000*r) scale :=
  test_of_slices cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 2108 0 3798 4094 408 4158 118280 :=
  Erdos699.Peaks.Eight.Hk.pairRank_of_floor (F:=337) entropy all_powers (by decide)
    (by decide) (by decide +kernel) (by decide)

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s2Floor
