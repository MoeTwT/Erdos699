module

public import Erdos699.EightNext25RankFloor
public import Erdos699.EightOrd0162Rank23s49CellsData
public import Erdos699.EightOrd0162Rank23s49Packed
public import Erdos699.EightOrd0162Rank23s49Exact0
public import Erdos699.EightOrd0162Rank23s49Exact1
public import Erdos699.EightOrd0162Rank23s49Exact2
public import Erdos699.EightOrd0162Rank23s49Exact3
public import Erdos699.EightOrd0162Rank23s49Exact4
public import Erdos699.EightOrd0162Rank23s49Exact5
public import Erdos699.EightOrd0162Rank23s49Exact6
public import Erdos699.EightOrd0162Rank23s49Exact7
public import Erdos699.EightOrd0162Rank23s49Wide0
public import Erdos699.EightOrd0162Rank23s49Wide1
public import Erdos699.EightOrd0162Rank23s49Wide2
public import Erdos699.EightOrd0162Rank23s49Wide3
public import Erdos699.EightOrd0162Rank23s49Wide4
public import Erdos699.EightOrd0162Rank23s49Wide5
public import Erdos699.EightOrd0162Rank23s49Wide6
public import Erdos699.EightOrd0162Rank23s49Wide7
public import Erdos699.EightOrd0162Rank23s49Wide8
public import Erdos699.EightOrd0162Rank23s49Wide9
public import Erdos699.EightOrd0162Rank23s49Wide10
public import Erdos699.EightOrd0162Rank23s49Wide11

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s49Floor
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
  exact RankSlice.Checked.append Cell.z (a:=cells0) (b:=(cells1 ++ (cells2 ++ cells3))) (s:=0) (t:=1766)
      prefix0_sound cells0_length (RankSlice.Checked.append Cell.z (a:=cells1) (b:=(cells2 ++ cells3)) (s:=1766) (t:=3196)
      prefix1_sound cells1_length (RankSlice.Checked.append Cell.z (a:=cells2) (b:=cells3) (s:=3196) (t:=4482)
      prefix2_sound cells2_length (prefix3_sound)))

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
    Test pos neg fees4 (mult r) (10000*r) (434*r) (2400000*r) scale :=
  test_of_slices cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 2065 0 5138 2797 434 4272 59189 :=
  Erdos699.Peaks.Eight.Hk.pairRank_of_floor (F:=333) entropy all_powers (by decide)
    (by decide) (by decide +kernel) (by decide)

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s49Floor
