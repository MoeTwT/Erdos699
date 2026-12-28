module

public import Erdos699.EightNext25RankFloor
public import Erdos699.EightNext25Rank27fCellsData
public import Erdos699.EightNext25Rank27fPacked
public import Erdos699.EightNext25Rank27fExact0
public import Erdos699.EightNext25Rank27fExact1
public import Erdos699.EightNext25Rank27fExact2
public import Erdos699.EightNext25Rank27fExact3
public import Erdos699.EightNext25Rank27fExact4
public import Erdos699.EightNext25Rank27fExact5
public import Erdos699.EightNext25Rank27fExact6
public import Erdos699.EightNext25Rank27fExact7
public import Erdos699.EightNext25Rank27fExact8
public import Erdos699.EightNext25Rank27fExact9
public import Erdos699.EightNext25Rank27fExact10
public import Erdos699.EightNext25Rank27fExact11
public import Erdos699.EightNext25Rank27fExact12
public import Erdos699.EightNext25Rank27fExact13
public import Erdos699.EightNext25Rank27fExact14
public import Erdos699.EightNext25Rank27fExact15
public import Erdos699.EightNext25Rank27fExact16
public import Erdos699.EightNext25Rank27fExact17
public import Erdos699.EightNext25Rank27fExact18
public import Erdos699.EightNext25Rank27fExact19
public import Erdos699.EightNext25Rank27fExact20
public import Erdos699.EightNext25Rank27fExact21
public import Erdos699.EightNext25Rank27fExact22
public import Erdos699.EightNext25Rank27fExact23
public import Erdos699.EightNext25Rank27fExact24
public import Erdos699.EightNext25Rank27fExact25
public import Erdos699.EightNext25Rank27fExact26
public import Erdos699.EightNext25Rank27fExact27
public import Erdos699.EightNext25Rank27fExact28
public import Erdos699.EightNext25Rank27fExact29
public import Erdos699.EightNext25Rank27fExact30
public import Erdos699.EightNext25Rank27fExact31
public import Erdos699.EightNext25Rank27fExact32
public import Erdos699.EightNext25Rank27fExact33
public import Erdos699.EightNext25Rank27fExact34
public import Erdos699.EightNext25Rank27fExact35
public import Erdos699.EightNext25Rank27fExact36
public import Erdos699.EightNext25Rank27fExact37
public import Erdos699.EightNext25Rank27fExact38
public import Erdos699.EightNext25Rank27fExact39
public import Erdos699.EightNext25Rank27fExact40
public import Erdos699.EightNext25Rank27fExact41
public import Erdos699.EightNext25Rank27fExact42
public import Erdos699.EightNext25Rank27fExact43
public import Erdos699.EightNext25Rank27fExact44
public import Erdos699.EightNext25Rank27fExact45
public import Erdos699.EightNext25Rank27fExact46
public import Erdos699.EightNext25Rank27fExact47
public import Erdos699.EightNext25Rank27fExact48
public import Erdos699.EightNext25Rank27fExact49
public import Erdos699.EightNext25Rank27fExact50
public import Erdos699.EightNext25Rank27fExact51
public import Erdos699.EightNext25Rank27fExact52
public import Erdos699.EightNext25Rank27fExact53
public import Erdos699.EightNext25Rank27fExact54
public import Erdos699.EightNext25Rank27fExact55
public import Erdos699.EightNext25Rank27fExact56
public import Erdos699.EightNext25Rank27fWide0
public import Erdos699.EightNext25Rank27fWide1
public import Erdos699.EightNext25Rank27fWide2
public import Erdos699.EightNext25Rank27fWide3
public import Erdos699.EightNext25Rank27fWide4
public import Erdos699.EightNext25Rank27fWide5
public import Erdos699.EightNext25Rank27fWide6
public import Erdos699.EightNext25Rank27fWide7
public import Erdos699.EightNext25Rank27fWide8
public import Erdos699.EightNext25Rank27fWide9
public import Erdos699.EightNext25Rank27fWide10
public import Erdos699.EightNext25Rank27fWide11
public import Erdos699.EightNext25Rank27fWide12
public import Erdos699.EightNext25Rank27fWide13
public import Erdos699.EightNext25Rank27fWide14
public import Erdos699.EightNext25Rank27fWide15
public import Erdos699.EightNext25Rank27fWide16
public import Erdos699.EightNext25Rank27fWide17
public import Erdos699.EightNext25Rank27fWide18
public import Erdos699.EightNext25Rank27fWide19
public import Erdos699.EightNext25Rank27fWide20
public import Erdos699.EightNext25Rank27fWide21

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

theorem plus_ones : ones plus4 = true := by decide +kernel
theorem minus_ones : ones minus4 = true := by decide +kernel

theorem start4 : prefixCheck plus4 minus4 fees4 cells 35 3600000 = true := by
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
    Test pos neg fees4 (mult r) (10000*r) (347*r) (3600000*r) scale :=
  test_of_bands cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 2121 3828 4051 0 347 4411 129000 :=
  Erdos699.Peaks.Eight.Hk.pairRank_of_floor (F:=328) entropy all_powers (by decide)
    (by decide) (by decide +kernel) (by decide)

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
