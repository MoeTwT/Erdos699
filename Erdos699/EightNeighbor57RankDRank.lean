module

public import Erdos699.EightNext25RankFloor
public import Erdos699.EightNeighbor57RankDCellsData
public import Erdos699.EightNeighbor57RankDPacked
public import Erdos699.EightNeighbor57RankDSamples
public import Erdos699.EightNeighbor57RankDBandsLow
public import Erdos699.EightNeighbor57RankDBandsHigh

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Neighbor57RankDFloor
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
  exact RankSlice.Checked.append Cell.z (a:=cells0) (b:=(cells1 ++ (cells2 ++ cells3))) (s:=0) (t:=2174)
      prefix0_sound cells0_length (RankSlice.Checked.append Cell.z (a:=cells1) (b:=(cells2 ++ cells3)) (s:=2174) (t:=4174)
      prefix1_sound cells1_length (RankSlice.Checked.append Cell.z (a:=cells2) (b:=cells3) (s:=4174) (t:=6227)
      prefix2_sound cells2_length (prefix3_sound)))

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 100663296 := by
  rw [cells_length]
  exact Bands.join (exact_band plus_ones minus_ones
      (Packed.join
      (Packed.join
      windows0
      (Packed.join
      windows1
      windows2))
      (Packed.join
      windows3
      (Packed.join
      windows4
      windows5))))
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
    Test pos neg fees4 (mult r) (10000*r) (180*r) (1450000*r) scale :=
  test_of_slices cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 2326 3227 4447 0 180 11817 88360 :=
  Erdos699.Peaks.Eight.Hk.pairRank_of_floor (F:=201) entropy all_powers (by decide)
    (by decide) (by decide +kernel) (by decide)

end Erdos699.Peaks.Eight.FourPoint.Neighbor57RankDFloor
