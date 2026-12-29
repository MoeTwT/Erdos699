module

public import Erdos699.EightNext25RankFloor
public import Erdos699.EightNeighbor35RankACellsData
public import Erdos699.EightNeighbor35RankAPacked
public import Erdos699.EightNeighbor35RankASamples
public import Erdos699.EightNeighbor35RankABandsLow
public import Erdos699.EightNeighbor35RankABandsHigh

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Neighbor35RankAFloor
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
  exact RankSlice.Checked.append Cell.z (a:=cells0) (b:=(cells1 ++ (cells2 ++ cells3))) (s:=0) (t:=2214)
      prefix0_sound cells0_length (RankSlice.Checked.append Cell.z (a:=cells1) (b:=(cells2 ++ cells3)) (s:=2214) (t:=4166)
      prefix1_sound cells1_length (RankSlice.Checked.append Cell.z (a:=cells2) (b:=cells3) (s:=4166) (t:=6372)
      prefix2_sound cells2_length (prefix3_sound)))

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 67108864 := by
  rw [cells_length]
  exact Bands.join (exact_band plus_ones minus_ones
      (Packed.join
      (Packed.join
      windows0
      windows1)
      (Packed.join
      windows2
      windows3)))
      (Bands.join
      (Bands.join
      (Bands.join
      wide0
      wide1)
      (Bands.join
      wide2
      (Bands.join
      wide3
      wide4)))
      (Bands.join
      (Bands.join
      wide5
      wide6)
      (Bands.join
      wide7
      (Bands.join
      wide8
      wide9))))

theorem all_powers (r : ℕ) :
    Test pos neg fees4 (mult r) (10000*r) (154*r) (1120000*r) scale :=
  test_of_slices cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 2619 2973 4408 0 154 5747 97280 :=
  Erdos699.Peaks.Eight.Hk.pairRank_of_floor (F:=288) entropy all_powers (by decide)
    (by decide) (by decide +kernel) (by decide)

end Erdos699.Peaks.Eight.FourPoint.Neighbor35RankAFloor
