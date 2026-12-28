module

public import Erdos699.EightNext25RankFloor
public import Erdos699.EightOrd0162Rank23s52CellsData
public import Erdos699.EightOrd0162Rank23s52Packed
public import Erdos699.EightOrd0162Rank23s52Exact0
public import Erdos699.EightOrd0162Rank23s52Exact1
public import Erdos699.EightOrd0162Rank23s52Exact2
public import Erdos699.EightOrd0162Rank23s52Exact3
public import Erdos699.EightOrd0162Rank23s52Exact4
public import Erdos699.EightOrd0162Rank23s52Exact5
public import Erdos699.EightOrd0162Rank23s52Exact6
public import Erdos699.EightOrd0162Rank23s52Exact7
public import Erdos699.EightOrd0162Rank23s52Exact8
public import Erdos699.EightOrd0162Rank23s52Exact9
public import Erdos699.EightOrd0162Rank23s52Exact10
public import Erdos699.EightOrd0162Rank23s52Exact11
public import Erdos699.EightOrd0162Rank23s52Exact12
public import Erdos699.EightOrd0162Rank23s52Wide0
public import Erdos699.EightOrd0162Rank23s52Wide1
public import Erdos699.EightOrd0162Rank23s52Wide2
public import Erdos699.EightOrd0162Rank23s52Wide3
public import Erdos699.EightOrd0162Rank23s52Wide4
public import Erdos699.EightOrd0162Rank23s52Wide5
public import Erdos699.EightOrd0162Rank23s52Wide6
public import Erdos699.EightOrd0162Rank23s52Wide7
public import Erdos699.EightOrd0162Rank23s52Wide8
public import Erdos699.EightOrd0162Rank23s52Wide9
public import Erdos699.EightOrd0162Rank23s52Wide10
public import Erdos699.EightOrd0162Rank23s52Wide11

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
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
  exact RankSlice.Checked.append Cell.z (a:=cells0) (b:=(cells1 ++ (cells2 ++ (cells3 ++ (cells4 ++ cells5))))) (s:=0) (t:=1680)
      prefix0_sound cells0_length (RankSlice.Checked.append Cell.z (a:=cells1) (b:=(cells2 ++ (cells3 ++ (cells4 ++ cells5)))) (s:=1680) (t:=3024)
      prefix1_sound cells1_length (RankSlice.Checked.append Cell.z (a:=cells2) (b:=(cells3 ++ (cells4 ++ cells5))) (s:=3024) (t:=4394)
      prefix2_sound cells2_length (RankSlice.Checked.append Cell.z (a:=cells3) (b:=(cells4 ++ cells5)) (s:=4394) (t:=5966)
      prefix3_sound cells3_length (RankSlice.Checked.append Cell.z (a:=cells4) (b:=cells5) (s:=5966) (t:=7622)
      prefix4_sound cells4_length (prefix5_sound)))))

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 1006632960 := by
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
    Test pos neg fees4 (mult r) (10000*r) (367*r) (3020000*r) scale :=
  test_of_slices cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 2315 0 4693 2992 367 4240 74848 :=
  Erdos699.Peaks.Eight.Hk.pairRank_of_floor (F:=334) entropy all_powers (by decide)
    (by decide) (by decide +kernel) (by decide)

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
