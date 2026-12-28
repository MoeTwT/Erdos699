module

public import Erdos699.EightNext25RankFloor
public import Erdos699.EightNext25Rank23hCellsData
public import Erdos699.EightNext25Rank23hPacked
public import Erdos699.EightNext25Rank23hExact0
public import Erdos699.EightNext25Rank23hExact1
public import Erdos699.EightNext25Rank23hExact2
public import Erdos699.EightNext25Rank23hExact3
public import Erdos699.EightNext25Rank23hExact4
public import Erdos699.EightNext25Rank23hExact5
public import Erdos699.EightNext25Rank23hExact6
public import Erdos699.EightNext25Rank23hExact7
public import Erdos699.EightNext25Rank23hExact8
public import Erdos699.EightNext25Rank23hExact9
public import Erdos699.EightNext25Rank23hExact10
public import Erdos699.EightNext25Rank23hExact11
public import Erdos699.EightNext25Rank23hExact12
public import Erdos699.EightNext25Rank23hExact13
public import Erdos699.EightNext25Rank23hExact14
public import Erdos699.EightNext25Rank23hExact15
public import Erdos699.EightNext25Rank23hExact16
public import Erdos699.EightNext25Rank23hExact17
public import Erdos699.EightNext25Rank23hExact18
public import Erdos699.EightNext25Rank23hExact19
public import Erdos699.EightNext25Rank23hExact20
public import Erdos699.EightNext25Rank23hExact21
public import Erdos699.EightNext25Rank23hExact22
public import Erdos699.EightNext25Rank23hExact23
public import Erdos699.EightNext25Rank23hExact24
public import Erdos699.EightNext25Rank23hExact25
public import Erdos699.EightNext25Rank23hExact26
public import Erdos699.EightNext25Rank23hExact27
public import Erdos699.EightNext25Rank23hExact28
public import Erdos699.EightNext25Rank23hExact29
public import Erdos699.EightNext25Rank23hExact30
public import Erdos699.EightNext25Rank23hExact31
public import Erdos699.EightNext25Rank23hExact32
public import Erdos699.EightNext25Rank23hExact33
public import Erdos699.EightNext25Rank23hExact34
public import Erdos699.EightNext25Rank23hExact35
public import Erdos699.EightNext25Rank23hExact36
public import Erdos699.EightNext25Rank23hExact37
public import Erdos699.EightNext25Rank23hExact38
public import Erdos699.EightNext25Rank23hExact39
public import Erdos699.EightNext25Rank23hExact40
public import Erdos699.EightNext25Rank23hExact41
public import Erdos699.EightNext25Rank23hExact42
public import Erdos699.EightNext25Rank23hExact43
public import Erdos699.EightNext25Rank23hExact44
public import Erdos699.EightNext25Rank23hExact45
public import Erdos699.EightNext25Rank23hExact46
public import Erdos699.EightNext25Rank23hExact47
public import Erdos699.EightNext25Rank23hExact48
public import Erdos699.EightNext25Rank23hExact49
public import Erdos699.EightNext25Rank23hExact50
public import Erdos699.EightNext25Rank23hExact51
public import Erdos699.EightNext25Rank23hExact52
public import Erdos699.EightNext25Rank23hExact53
public import Erdos699.EightNext25Rank23hExact54
public import Erdos699.EightNext25Rank23hExact55
public import Erdos699.EightNext25Rank23hExact56
public import Erdos699.EightNext25Rank23hExact57
public import Erdos699.EightNext25Rank23hExact58
public import Erdos699.EightNext25Rank23hExact59
public import Erdos699.EightNext25Rank23hExact60
public import Erdos699.EightNext25Rank23hExact61
public import Erdos699.EightNext25Rank23hExact62
public import Erdos699.EightNext25Rank23hExact63
public import Erdos699.EightNext25Rank23hExact64
public import Erdos699.EightNext25Rank23hExact65
public import Erdos699.EightNext25Rank23hWide0
public import Erdos699.EightNext25Rank23hWide1
public import Erdos699.EightNext25Rank23hWide2
public import Erdos699.EightNext25Rank23hWide3
public import Erdos699.EightNext25Rank23hWide4
public import Erdos699.EightNext25Rank23hWide5
public import Erdos699.EightNext25Rank23hWide6
public import Erdos699.EightNext25Rank23hWide7
public import Erdos699.EightNext25Rank23hWide8
public import Erdos699.EightNext25Rank23hWide9
public import Erdos699.EightNext25Rank23hWide10
public import Erdos699.EightNext25Rank23hWide11
public import Erdos699.EightNext25Rank23hWide12
public import Erdos699.EightNext25Rank23hWide13
public import Erdos699.EightNext25Rank23hWide14
public import Erdos699.EightNext25Rank23hWide15
public import Erdos699.EightNext25Rank23hWide16
public import Erdos699.EightNext25Rank23hWide17
public import Erdos699.EightNext25Rank23hWide18
public import Erdos699.EightNext25Rank23hWide19
public import Erdos699.EightNext25Rank23hWide20
public import Erdos699.EightNext25Rank23hWide21

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

theorem plus_ones : ones plus4 = true := by decide +kernel
theorem minus_ones : ones minus4 = true := by decide +kernel

theorem start4 : prefixCheck plus4 minus4 fees4 cells 36 3586198 = true := by
  decide +kernel

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 939524096 := by
  rw [cells_length]
  exact Bands.join (exact_band plus_ones minus_ones
      (Packed.join
      (Packed.join
      (Packed.join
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
      windows7)))
      (Packed.join
      (Packed.join
      (Packed.join
      windows8
      windows9)
      (Packed.join
      windows10
      windows11))
      (Packed.join
      (Packed.join
      windows12
      windows13)
      (Packed.join
      windows14
      windows15))))
      (Packed.join
      (Packed.join
      (Packed.join
      (Packed.join
      windows16
      windows17)
      (Packed.join
      windows18
      windows19))
      (Packed.join
      (Packed.join
      windows20
      windows21)
      (Packed.join
      windows22
      windows23)))
      (Packed.join
      (Packed.join
      (Packed.join
      windows24
      windows25)
      (Packed.join
      windows26
      windows27))
      (Packed.join
      (Packed.join
      windows28
      windows29)
      (Packed.join
      windows30
      (Packed.join
      windows31
      windows32))))))
      (Packed.join
      (Packed.join
      (Packed.join
      (Packed.join
      (Packed.join
      windows33
      windows34)
      (Packed.join
      windows35
      windows36))
      (Packed.join
      (Packed.join
      windows37
      windows38)
      (Packed.join
      windows39
      windows40)))
      (Packed.join
      (Packed.join
      (Packed.join
      windows41
      windows42)
      (Packed.join
      windows43
      windows44))
      (Packed.join
      (Packed.join
      windows45
      windows46)
      (Packed.join
      windows47
      windows48))))
      (Packed.join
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
      windows56)))
      (Packed.join
      (Packed.join
      (Packed.join
      windows57
      windows58)
      (Packed.join
      windows59
      windows60))
      (Packed.join
      (Packed.join
      windows61
      windows62)
      (Packed.join
      windows63
      (Packed.join
      windows64
      windows65))))))))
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
    Test pos neg fees4 (mult r) (10000*r) (267*r) (3600000*r) scale :=
  test_of_bands cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 2262 0 4568 3170 267 4168 85700 :=
  Erdos699.Peaks.Eight.Hk.pairRank_of_floor (F:=338) entropy all_powers (by decide)
    (by decide) (by decide +kernel) (by decide)

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
