module

public import Erdos699.EightNext25RankFloor
public import Erdos699.EightOrd0162Rank23s42CellsData
public import Erdos699.EightOrd0162Rank23s42Packed
public import Erdos699.EightOrd0162Rank23s42Exact0
public import Erdos699.EightOrd0162Rank23s42Exact1
public import Erdos699.EightOrd0162Rank23s42Exact2
public import Erdos699.EightOrd0162Rank23s42Exact3
public import Erdos699.EightOrd0162Rank23s42Exact4
public import Erdos699.EightOrd0162Rank23s42Exact5
public import Erdos699.EightOrd0162Rank23s42Exact6
public import Erdos699.EightOrd0162Rank23s42Exact7
public import Erdos699.EightOrd0162Rank23s42Exact8
public import Erdos699.EightOrd0162Rank23s42Exact9
public import Erdos699.EightOrd0162Rank23s42Wide0
public import Erdos699.EightOrd0162Rank23s42Wide1
public import Erdos699.EightOrd0162Rank23s42Wide2
public import Erdos699.EightOrd0162Rank23s42Wide3
public import Erdos699.EightOrd0162Rank23s42Wide4
public import Erdos699.EightOrd0162Rank23s42Wide5
public import Erdos699.EightOrd0162Rank23s42Wide6
public import Erdos699.EightOrd0162Rank23s42Wide7
public import Erdos699.EightOrd0162Rank23s42Wide8
public import Erdos699.EightOrd0162Rank23s42Wide9
public import Erdos699.EightOrd0162Rank23s42Wide10
public import Erdos699.EightOrd0162Rank23s42Wide11

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s42Floor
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
  exact RankSlice.Checked.append Cell.z (a:=cells0) (b:=(cells1 ++ (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ cells8)))))))) (s:=0) (t:=1675)
      prefix0_sound cells0_length (RankSlice.Checked.append Cell.z (a:=cells1) (b:=(cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ cells8))))))) (s:=1675) (t:=3329)
      prefix1_sound cells1_length (RankSlice.Checked.append Cell.z (a:=cells2) (b:=(cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ cells8)))))) (s:=3329) (t:=4653)
      prefix2_sound cells2_length (RankSlice.Checked.append Cell.z (a:=cells3) (b:=(cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ cells8))))) (s:=4653) (t:=6141)
      prefix3_sound cells3_length (RankSlice.Checked.append Cell.z (a:=cells4) (b:=(cells5 ++ (cells6 ++ (cells7 ++ cells8)))) (s:=6141) (t:=7316)
      prefix4_sound cells4_length (RankSlice.Checked.append Cell.z (a:=cells5) (b:=(cells6 ++ (cells7 ++ cells8))) (s:=7316) (t:=8819)
      prefix5_sound cells5_length (RankSlice.Checked.append Cell.z (a:=cells6) (b:=(cells7 ++ cells8)) (s:=8819) (t:=10429)
      prefix6_sound cells6_length (RankSlice.Checked.append Cell.z (a:=cells7) (b:=cells8) (s:=10429) (t:=12131)
      prefix7_sound cells7_length (prefix8_sound))))))))

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 805306368 := by
  rw [cells_length]
  exact Bands.join (exact_band plus_ones minus_ones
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
      windows9)))))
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
    Test pos neg fees4 (mult r) (10000*r) (286*r) (3600000*r) scale :=
  test_of_slices cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 2042 0 3896 4062 286 4027 136845 :=
  Erdos699.Peaks.Eight.Hk.pairRank_of_floor (F:=343) entropy all_powers (by decide)
    (by decide) (by decide +kernel) (by decide)

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s42Floor
