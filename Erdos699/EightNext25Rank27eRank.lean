module

public import Erdos699.EightNext25RankFloor
public import Erdos699.EightNext25Rank27eCellsData
public import Erdos699.EightNext25Rank27ePacked
public import Erdos699.EightNext25Rank27eExact0
public import Erdos699.EightNext25Rank27eExact1
public import Erdos699.EightNext25Rank27eExact2
public import Erdos699.EightNext25Rank27eExact3
public import Erdos699.EightNext25Rank27eExact4
public import Erdos699.EightNext25Rank27eExact5
public import Erdos699.EightNext25Rank27eExact6
public import Erdos699.EightNext25Rank27eExact7
public import Erdos699.EightNext25Rank27eExact8
public import Erdos699.EightNext25Rank27eExact9
public import Erdos699.EightNext25Rank27eExact10
public import Erdos699.EightNext25Rank27eExact11
public import Erdos699.EightNext25Rank27eExact12
public import Erdos699.EightNext25Rank27eExact13
public import Erdos699.EightNext25Rank27eExact14
public import Erdos699.EightNext25Rank27eExact15
public import Erdos699.EightNext25Rank27eExact16
public import Erdos699.EightNext25Rank27eExact17
public import Erdos699.EightNext25Rank27eExact18
public import Erdos699.EightNext25Rank27eExact19
public import Erdos699.EightNext25Rank27eExact20
public import Erdos699.EightNext25Rank27eExact21
public import Erdos699.EightNext25Rank27eExact22
public import Erdos699.EightNext25Rank27eExact23
public import Erdos699.EightNext25Rank27eExact24
public import Erdos699.EightNext25Rank27eExact25
public import Erdos699.EightNext25Rank27eExact26
public import Erdos699.EightNext25Rank27eExact27
public import Erdos699.EightNext25Rank27eExact28
public import Erdos699.EightNext25Rank27eWide0
public import Erdos699.EightNext25Rank27eWide1
public import Erdos699.EightNext25Rank27eWide2
public import Erdos699.EightNext25Rank27eWide3
public import Erdos699.EightNext25Rank27eWide4
public import Erdos699.EightNext25Rank27eWide5
public import Erdos699.EightNext25Rank27eWide6
public import Erdos699.EightNext25Rank27eWide7
public import Erdos699.EightNext25Rank27eWide8
public import Erdos699.EightNext25Rank27eWide9
public import Erdos699.EightNext25Rank27eWide10
public import Erdos699.EightNext25Rank27eWide11

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

theorem plus_ones : ones plus4 = true := by decide +kernel
theorem minus_ones : ones minus4 = true := by decide +kernel

theorem start4 : prefixCheck plus4 minus4 fees4 cells 32 1176000 = true := by
  decide +kernel

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 805306368 := by
  rw [cells_length]
  exact Bands.join (exact_band plus_ones minus_ones
      (Packed.join
      (Packed.join
      (Packed.join
      (Packed.join
      windows0
      (Packed.join
      windows1
      windows2))
      (Packed.join
      (Packed.join
      windows3
      windows4)
      (Packed.join
      windows5
      windows6)))
      (Packed.join
      (Packed.join
      windows7
      (Packed.join
      windows8
      windows9))
      (Packed.join
      (Packed.join
      windows10
      windows11)
      (Packed.join
      windows12
      windows13))))
      (Packed.join
      (Packed.join
      (Packed.join
      windows14
      (Packed.join
      windows15
      windows16))
      (Packed.join
      (Packed.join
      windows17
      windows18)
      (Packed.join
      windows19
      windows20)))
      (Packed.join
      (Packed.join
      (Packed.join
      windows21
      windows22)
      (Packed.join
      windows23
      windows24))
      (Packed.join
      (Packed.join
      windows25
      windows26)
      (Packed.join
      windows27
      windows28))))))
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
    Test pos neg fees4 (mult r) (10000*r) (545*r) (2400000*r) scale :=
  test_of_bands cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 2206 3687 4107 0 545 4563 102500 :=
  Erdos699.Peaks.Eight.Hk.pairRank_of_floor (F:=322) entropy all_powers (by decide)
    (by decide) (by decide +kernel) (by decide)

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
