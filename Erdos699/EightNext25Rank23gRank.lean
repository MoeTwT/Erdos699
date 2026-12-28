module

public import Erdos699.EightNext25RankFloor
public import Erdos699.EightNext25Rank23gCellsData
public import Erdos699.EightNext25Rank23gPacked
public import Erdos699.EightNext25Rank23gExact0
public import Erdos699.EightNext25Rank23gExact1
public import Erdos699.EightNext25Rank23gExact2
public import Erdos699.EightNext25Rank23gExact3
public import Erdos699.EightNext25Rank23gExact4
public import Erdos699.EightNext25Rank23gExact5
public import Erdos699.EightNext25Rank23gExact6
public import Erdos699.EightNext25Rank23gExact7
public import Erdos699.EightNext25Rank23gExact8
public import Erdos699.EightNext25Rank23gExact9
public import Erdos699.EightNext25Rank23gExact10
public import Erdos699.EightNext25Rank23gExact11
public import Erdos699.EightNext25Rank23gExact12
public import Erdos699.EightNext25Rank23gExact13
public import Erdos699.EightNext25Rank23gExact14
public import Erdos699.EightNext25Rank23gExact15
public import Erdos699.EightNext25Rank23gExact16
public import Erdos699.EightNext25Rank23gExact17
public import Erdos699.EightNext25Rank23gExact18
public import Erdos699.EightNext25Rank23gExact19
public import Erdos699.EightNext25Rank23gExact20
public import Erdos699.EightNext25Rank23gExact21
public import Erdos699.EightNext25Rank23gExact22
public import Erdos699.EightNext25Rank23gExact23
public import Erdos699.EightNext25Rank23gExact24
public import Erdos699.EightNext25Rank23gExact25
public import Erdos699.EightNext25Rank23gExact26
public import Erdos699.EightNext25Rank23gExact27
public import Erdos699.EightNext25Rank23gExact28
public import Erdos699.EightNext25Rank23gExact29
public import Erdos699.EightNext25Rank23gExact30
public import Erdos699.EightNext25Rank23gExact31
public import Erdos699.EightNext25Rank23gExact32
public import Erdos699.EightNext25Rank23gExact33
public import Erdos699.EightNext25Rank23gExact34
public import Erdos699.EightNext25Rank23gExact35
public import Erdos699.EightNext25Rank23gExact36
public import Erdos699.EightNext25Rank23gExact37
public import Erdos699.EightNext25Rank23gExact38
public import Erdos699.EightNext25Rank23gExact39
public import Erdos699.EightNext25Rank23gExact40
public import Erdos699.EightNext25Rank23gExact41
public import Erdos699.EightNext25Rank23gExact42
public import Erdos699.EightNext25Rank23gExact43
public import Erdos699.EightNext25Rank23gExact44
public import Erdos699.EightNext25Rank23gExact45
public import Erdos699.EightNext25Rank23gExact46
public import Erdos699.EightNext25Rank23gExact47
public import Erdos699.EightNext25Rank23gExact48
public import Erdos699.EightNext25Rank23gExact49
public import Erdos699.EightNext25Rank23gExact50
public import Erdos699.EightNext25Rank23gExact51
public import Erdos699.EightNext25Rank23gExact52
public import Erdos699.EightNext25Rank23gExact53
public import Erdos699.EightNext25Rank23gExact54
public import Erdos699.EightNext25Rank23gExact55
public import Erdos699.EightNext25Rank23gExact56
public import Erdos699.EightNext25Rank23gWide0
public import Erdos699.EightNext25Rank23gWide1
public import Erdos699.EightNext25Rank23gWide2
public import Erdos699.EightNext25Rank23gWide3
public import Erdos699.EightNext25Rank23gWide4
public import Erdos699.EightNext25Rank23gWide5
public import Erdos699.EightNext25Rank23gWide6
public import Erdos699.EightNext25Rank23gWide7
public import Erdos699.EightNext25Rank23gWide8
public import Erdos699.EightNext25Rank23gWide9
public import Erdos699.EightNext25Rank23gWide10
public import Erdos699.EightNext25Rank23gWide11
public import Erdos699.EightNext25Rank23gWide12
public import Erdos699.EightNext25Rank23gWide13
public import Erdos699.EightNext25Rank23gWide14
public import Erdos699.EightNext25Rank23gWide15
public import Erdos699.EightNext25Rank23gWide16
public import Erdos699.EightNext25Rank23gWide17
public import Erdos699.EightNext25Rank23gWide18
public import Erdos699.EightNext25Rank23gWide19
public import Erdos699.EightNext25Rank23gWide20
public import Erdos699.EightNext25Rank23gWide21

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

theorem plus_ones : ones plus4 = true := by decide +kernel
theorem minus_ones : ones minus4 = true := by decide +kernel

theorem start4 : prefixCheck plus4 minus4 fees4 cells 36 3600000 = true := by
  decide +kernel

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 805306368 := by
  rw [cells_length]
  exact Bands.join (exact_band plus_ones minus_ones
      (Packed.join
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
      windows21
      (Packed.join
      windows22
      windows23))
      (Packed.join
      (Packed.join
      windows24
      windows25)
      (Packed.join
      windows26
      windows27)))))
      (Packed.join
      (Packed.join
      (Packed.join
      (Packed.join
      windows28
      (Packed.join
      windows29
      windows30))
      (Packed.join
      (Packed.join
      windows31
      windows32)
      (Packed.join
      windows33
      windows34)))
      (Packed.join
      (Packed.join
      windows35
      (Packed.join
      windows36
      windows37))
      (Packed.join
      (Packed.join
      windows38
      windows39)
      (Packed.join
      windows40
      windows41))))
      (Packed.join
      (Packed.join
      (Packed.join
      windows42
      (Packed.join
      windows43
      windows44))
      (Packed.join
      (Packed.join
      windows45
      windows46)
      (Packed.join
      windows47
      windows48)))
      (Packed.join
      (Packed.join
      (Packed.join
      windows49
      windows50)
      (Packed.join
      windows51
      windows52))
      (Packed.join
      (Packed.join
      windows53
      windows54)
      (Packed.join
      windows55
      windows56)))))))
      (Bands.join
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
      (Bands.join
      (Bands.join
      (Bands.join
      wide11
      wide12)
      (Bands.join
      wide13
      (Bands.join
      wide14
      wide15)))
      (Bands.join
      (Bands.join
      wide16
      (Bands.join
      wide17
      wide18))
      (Bands.join
      wide19
      (Bands.join
      wide20
      wide21)))))

theorem all_powers (r : ℕ) :
    Test pos neg fees4 (mult r) (10000*r) (346*r) (3600000*r) scale :=
  test_of_bands cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 2296 0 4648 3056 346 4226 78400 :=
  Erdos699.Peaks.Eight.Hk.pairRank_of_floor (F:=335) entropy all_powers (by decide)
    (by decide) (by decide +kernel) (by decide)

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
