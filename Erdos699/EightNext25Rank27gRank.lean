module

public import Erdos699.EightNext25RankFloor
public import Erdos699.EightNext25Rank27gCellsData
public import Erdos699.EightNext25Rank27gPacked
public import Erdos699.EightNext25Rank27gExact0
public import Erdos699.EightNext25Rank27gExact1
public import Erdos699.EightNext25Rank27gExact2
public import Erdos699.EightNext25Rank27gExact3
public import Erdos699.EightNext25Rank27gExact4
public import Erdos699.EightNext25Rank27gExact5
public import Erdos699.EightNext25Rank27gExact6
public import Erdos699.EightNext25Rank27gExact7
public import Erdos699.EightNext25Rank27gExact8
public import Erdos699.EightNext25Rank27gExact9
public import Erdos699.EightNext25Rank27gExact10
public import Erdos699.EightNext25Rank27gExact11
public import Erdos699.EightNext25Rank27gExact12
public import Erdos699.EightNext25Rank27gExact13
public import Erdos699.EightNext25Rank27gExact14
public import Erdos699.EightNext25Rank27gExact15
public import Erdos699.EightNext25Rank27gExact16
public import Erdos699.EightNext25Rank27gExact17
public import Erdos699.EightNext25Rank27gExact18
public import Erdos699.EightNext25Rank27gExact19
public import Erdos699.EightNext25Rank27gExact20
public import Erdos699.EightNext25Rank27gExact21
public import Erdos699.EightNext25Rank27gExact22
public import Erdos699.EightNext25Rank27gExact23
public import Erdos699.EightNext25Rank27gExact24
public import Erdos699.EightNext25Rank27gExact25
public import Erdos699.EightNext25Rank27gExact26
public import Erdos699.EightNext25Rank27gExact27
public import Erdos699.EightNext25Rank27gExact28
public import Erdos699.EightNext25Rank27gExact29
public import Erdos699.EightNext25Rank27gExact30
public import Erdos699.EightNext25Rank27gExact31
public import Erdos699.EightNext25Rank27gExact32
public import Erdos699.EightNext25Rank27gExact33
public import Erdos699.EightNext25Rank27gExact34
public import Erdos699.EightNext25Rank27gExact35
public import Erdos699.EightNext25Rank27gExact36
public import Erdos699.EightNext25Rank27gExact37
public import Erdos699.EightNext25Rank27gExact38
public import Erdos699.EightNext25Rank27gExact39
public import Erdos699.EightNext25Rank27gExact40
public import Erdos699.EightNext25Rank27gExact41
public import Erdos699.EightNext25Rank27gExact42
public import Erdos699.EightNext25Rank27gWide0
public import Erdos699.EightNext25Rank27gWide1
public import Erdos699.EightNext25Rank27gWide2
public import Erdos699.EightNext25Rank27gWide3
public import Erdos699.EightNext25Rank27gWide4
public import Erdos699.EightNext25Rank27gWide5
public import Erdos699.EightNext25Rank27gWide6
public import Erdos699.EightNext25Rank27gWide7
public import Erdos699.EightNext25Rank27gWide8
public import Erdos699.EightNext25Rank27gWide9
public import Erdos699.EightNext25Rank27gWide10

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

theorem plus_ones : ones plus4 = true := by decide +kernel
theorem minus_ones : ones minus4 = true := by decide +kernel

theorem start4 : prefixCheck plus4 minus4 fees4 cells 34 2560000 = true := by
  decide +kernel

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 603979776 := by
  rw [cells_length]
  exact Bands.join (exact_band plus_ones minus_ones
      (Packed.join
      (Packed.join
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
      windows9))))
      (Packed.join
      (Packed.join
      (Packed.join
      windows10
      windows11)
      (Packed.join
      windows12
      (Packed.join
      windows13
      windows14)))
      (Packed.join
      (Packed.join
      windows15
      (Packed.join
      windows16
      windows17))
      (Packed.join
      windows18
      (Packed.join
      windows19
      windows20)))))
      (Packed.join
      (Packed.join
      (Packed.join
      (Packed.join
      windows21
      windows22)
      (Packed.join
      windows23
      (Packed.join
      windows24
      windows25)))
      (Packed.join
      (Packed.join
      windows26
      (Packed.join
      windows27
      windows28))
      (Packed.join
      windows29
      (Packed.join
      windows30
      windows31))))
      (Packed.join
      (Packed.join
      (Packed.join
      windows32
      windows33)
      (Packed.join
      windows34
      (Packed.join
      windows35
      windows36)))
      (Packed.join
      (Packed.join
      windows37
      (Packed.join
      windows38
      windows39))
      (Packed.join
      windows40
      (Packed.join
      windows41
      windows42)))))))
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
      (Bands.join
      wide6
      wide7))
      (Bands.join
      wide8
      (Bands.join
      wide9
      wide10))))

theorem all_powers (r : ℕ) :
    Test pos neg fees4 (mult r) (10000*r) (455*r) (3200000*r) scale :=
  test_of_bands cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 2155 3765 4080 0 455 4477 114450 :=
  Erdos699.Peaks.Eight.Hk.pairRank_of_floor (F:=325) entropy all_powers (by decide)
    (by decide) (by decide +kernel) (by decide)

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
