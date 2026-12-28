module

public import Erdos699.EightNext25RankFloor
public import Erdos699.EightOrd0162Rank23s5CellsData
public import Erdos699.EightOrd0162Rank23s5Packed
public import Erdos699.EightOrd0162Rank23s5Exact0
public import Erdos699.EightOrd0162Rank23s5Exact1
public import Erdos699.EightOrd0162Rank23s5Exact2
public import Erdos699.EightOrd0162Rank23s5Exact3
public import Erdos699.EightOrd0162Rank23s5Exact4
public import Erdos699.EightOrd0162Rank23s5Exact5
public import Erdos699.EightOrd0162Rank23s5Exact6
public import Erdos699.EightOrd0162Rank23s5Exact7
public import Erdos699.EightOrd0162Rank23s5Exact8
public import Erdos699.EightOrd0162Rank23s5Exact9
public import Erdos699.EightOrd0162Rank23s5Exact10
public import Erdos699.EightOrd0162Rank23s5Exact11
public import Erdos699.EightOrd0162Rank23s5Exact12
public import Erdos699.EightOrd0162Rank23s5Exact13
public import Erdos699.EightOrd0162Rank23s5Exact14
public import Erdos699.EightOrd0162Rank23s5Exact15
public import Erdos699.EightOrd0162Rank23s5Exact16
public import Erdos699.EightOrd0162Rank23s5Wide0
public import Erdos699.EightOrd0162Rank23s5Wide1
public import Erdos699.EightOrd0162Rank23s5Wide2
public import Erdos699.EightOrd0162Rank23s5Wide3
public import Erdos699.EightOrd0162Rank23s5Wide4
public import Erdos699.EightOrd0162Rank23s5Wide5
public import Erdos699.EightOrd0162Rank23s5Wide6
public import Erdos699.EightOrd0162Rank23s5Wide7
public import Erdos699.EightOrd0162Rank23s5Wide8
public import Erdos699.EightOrd0162Rank23s5Wide9
public import Erdos699.EightOrd0162Rank23s5Wide10
public import Erdos699.EightOrd0162Rank23s5Wide11

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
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
  exact RankSlice.Checked.append Cell.z (a:=cells0) (b:=(cells1 ++ (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ cells7))))))) (s:=0) (t:=1646)
      prefix0_sound cells0_length (RankSlice.Checked.append Cell.z (a:=cells1) (b:=(cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ cells7)))))) (s:=1646) (t:=3216)
      prefix1_sound cells1_length (RankSlice.Checked.append Cell.z (a:=cells2) (b:=(cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ cells7))))) (s:=3216) (t:=4718)
      prefix2_sound cells2_length (RankSlice.Checked.append Cell.z (a:=cells3) (b:=(cells4 ++ (cells5 ++ (cells6 ++ cells7)))) (s:=4718) (t:=6144)
      prefix3_sound cells3_length (RankSlice.Checked.append Cell.z (a:=cells4) (b:=(cells5 ++ (cells6 ++ cells7))) (s:=6144) (t:=7422)
      prefix4_sound cells4_length (RankSlice.Checked.append Cell.z (a:=cells5) (b:=(cells6 ++ cells7)) (s:=7422) (t:=8826)
      prefix5_sound cells5_length (RankSlice.Checked.append Cell.z (a:=cells6) (b:=cells7) (s:=8826) (t:=10327)
      prefix6_sound cells6_length (prefix7_sound)))))))

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 1342177280 := by
  rw [cells_length]
  exact Bands.join (exact_band plus_ones minus_ones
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
      (Packed.join
      windows15
      windows16))))))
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
    Test pos neg fees4 (mult r) (10000*r) (290*r) (3600000*r) scale :=
  test_of_slices cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 2265 0 4619 3116 290 4177 82141 :=
  Erdos699.Peaks.Eight.Hk.pairRank_of_floor (F:=337) entropy all_powers (by decide)
    (by decide) (by decide +kernel) (by decide)

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
