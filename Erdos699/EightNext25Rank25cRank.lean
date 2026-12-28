module

public import Erdos699.EightNext25RankFloor
public import Erdos699.EightNext25Rank25cCellsData
public import Erdos699.EightNext25Rank25cPacked
public import Erdos699.EightNext25Rank25cExact0
public import Erdos699.EightNext25Rank25cExact1
public import Erdos699.EightNext25Rank25cExact2
public import Erdos699.EightNext25Rank25cExact3
public import Erdos699.EightNext25Rank25cExact4
public import Erdos699.EightNext25Rank25cExact5
public import Erdos699.EightNext25Rank25cExact6
public import Erdos699.EightNext25Rank25cExact7
public import Erdos699.EightNext25Rank25cExact8
public import Erdos699.EightNext25Rank25cExact9
public import Erdos699.EightNext25Rank25cExact10
public import Erdos699.EightNext25Rank25cExact11
public import Erdos699.EightNext25Rank25cExact12
public import Erdos699.EightNext25Rank25cWide0
public import Erdos699.EightNext25Rank25cWide1
public import Erdos699.EightNext25Rank25cWide2
public import Erdos699.EightNext25Rank25cWide3
public import Erdos699.EightNext25Rank25cWide4
public import Erdos699.EightNext25Rank25cWide5
public import Erdos699.EightNext25Rank25cWide6
public import Erdos699.EightNext25Rank25cWide7
public import Erdos699.EightNext25Rank25cWide8
public import Erdos699.EightNext25Rank25cWide9
public import Erdos699.EightNext25Rank25cWide10
public import Erdos699.EightNext25Rank25cWide11

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25cFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

theorem plus_ones : ones plus4 = true := by decide +kernel
theorem minus_ones : ones minus4 = true := by decide +kernel

theorem start4 : prefixCheck plus4 minus4 fees4 cells 35 1176000 = true := by
  decide +kernel

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 402653184 := by
  rw [cells_length]
  exact Bands.join (exact_band plus_ones minus_ones
      (Packed.join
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
      windows5)))
      (Packed.join
      (Packed.join
      windows6
      (Packed.join
      windows7
      windows8))
      (Packed.join
      (Packed.join
      windows9
      windows10)
      (Packed.join
      windows11
      windows12)))))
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
    Test pos neg fees4 (mult r) (10000*r) (140*r) (2400000*r) scale :=
  test_of_bands cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 1272 3946 4782 0 140 1982 45000 :=
  Erdos699.Peaks.Eight.Hk.pairRank_of_floor (F:=494) entropy all_powers (by decide)
    (by decide) (by decide +kernel) (by decide)

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25cFloor
