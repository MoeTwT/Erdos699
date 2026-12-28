module

public import Erdos699.EightNext25RankFloor
public import Erdos699.EightNext25Rank25eCellsData
public import Erdos699.EightNext25Rank25ePacked
public import Erdos699.EightNext25Rank25eExact0
public import Erdos699.EightNext25Rank25eExact1
public import Erdos699.EightNext25Rank25eExact2
public import Erdos699.EightNext25Rank25eWide0
public import Erdos699.EightNext25Rank25eWide1
public import Erdos699.EightNext25Rank25eWide2
public import Erdos699.EightNext25Rank25eWide3
public import Erdos699.EightNext25Rank25eWide4
public import Erdos699.EightNext25Rank25eWide5
public import Erdos699.EightNext25Rank25eWide6
public import Erdos699.EightNext25Rank25eWide7
public import Erdos699.EightNext25Rank25eWide8
public import Erdos699.EightNext25Rank25eWide9

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25eFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

theorem plus_ones : ones plus4 = true := by decide +kernel
theorem minus_ones : ones minus4 = true := by decide +kernel

theorem start4 : prefixCheck plus4 minus4 fees4 cells 31 145600 = true := by
  decide +kernel

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 25165824 := by
  rw [cells_length]
  exact Bands.join (exact_band plus_ones minus_ones
      (Packed.join
      windows0
      (Packed.join
      windows1
      windows2)))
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
    Test pos neg fees4 (mult r) (10000*r) (127*r) (1120000*r) scale :=
  test_of_bands cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 1205 4352 4443 0 127 1972 89000 :=
  Erdos699.Peaks.Eight.Hk.pairRank_of_floor (F:=497) entropy all_powers (by decide)
    (by decide) (by decide +kernel) (by decide)

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25eFloor
