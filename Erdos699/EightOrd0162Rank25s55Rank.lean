module

public import Erdos699.EightNext25RankFloor
public import Erdos699.EightOrd0162Rank25s55CellsData
public import Erdos699.EightOrd0162Rank25s55Packed
public import Erdos699.EightOrd0162Rank25s55Exact0
public import Erdos699.EightOrd0162Rank25s55Exact1
public import Erdos699.EightOrd0162Rank25s55Exact2
public import Erdos699.EightOrd0162Rank25s55Exact3
public import Erdos699.EightOrd0162Rank25s55Exact4
public import Erdos699.EightOrd0162Rank25s55Exact5
public import Erdos699.EightOrd0162Rank25s55Wide0
public import Erdos699.EightOrd0162Rank25s55Wide1
public import Erdos699.EightOrd0162Rank25s55Wide2
public import Erdos699.EightOrd0162Rank25s55Wide3
public import Erdos699.EightOrd0162Rank25s55Wide4
public import Erdos699.EightOrd0162Rank25s55Wide5
public import Erdos699.EightOrd0162Rank25s55Wide6
public import Erdos699.EightOrd0162Rank25s55Wide7
public import Erdos699.EightOrd0162Rank25s55Wide8
public import Erdos699.EightOrd0162Rank25s55Wide9
public import Erdos699.EightOrd0162Rank25s55Wide10
public import Erdos699.EightOrd0162Rank25s55Wide11

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s55Floor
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
  exact RankSlice.Checked.append Cell.z (a:=cells0) (b:=(cells1 ++ (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ cells12)))))))))))) (s:=0) (t:=1878)
      prefix0_sound cells0_length (RankSlice.Checked.append Cell.z (a:=cells1) (b:=(cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ cells12))))))))))) (s:=1878) (t:=3713)
      prefix1_sound cells1_length (RankSlice.Checked.append Cell.z (a:=cells2) (b:=(cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ cells12)))))))))) (s:=3713) (t:=5228)
      prefix2_sound cells2_length (RankSlice.Checked.append Cell.z (a:=cells3) (b:=(cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ cells12))))))))) (s:=5228) (t:=6624)
      prefix3_sound cells3_length (RankSlice.Checked.append Cell.z (a:=cells4) (b:=(cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ cells12)))))))) (s:=6624) (t:=8075)
      prefix4_sound cells4_length (RankSlice.Checked.append Cell.z (a:=cells5) (b:=(cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ cells12))))))) (s:=8075) (t:=9579)
      prefix5_sound cells5_length (RankSlice.Checked.append Cell.z (a:=cells6) (b:=(cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ cells12)))))) (s:=9579) (t:=10984)
      prefix6_sound cells6_length (RankSlice.Checked.append Cell.z (a:=cells7) (b:=(cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ cells12))))) (s:=10984) (t:=12136)
      prefix7_sound cells7_length (RankSlice.Checked.append Cell.z (a:=cells8) (b:=(cells9 ++ (cells10 ++ (cells11 ++ cells12)))) (s:=12136) (t:=13680)
      prefix8_sound cells8_length (RankSlice.Checked.append Cell.z (a:=cells9) (b:=(cells10 ++ (cells11 ++ cells12))) (s:=13680) (t:=15218)
      prefix9_sound cells9_length (RankSlice.Checked.append Cell.z (a:=cells10) (b:=(cells11 ++ cells12)) (s:=15218) (t:=16684)
      prefix10_sound cells10_length (RankSlice.Checked.append Cell.z (a:=cells11) (b:=cells12) (s:=16684) (t:=18234)
      prefix11_sound cells11_length (prefix12_sound))))))))))))

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 503316480 := by
  rw [cells_length]
  exact Bands.join (exact_band plus_ones minus_ones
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
      windows5))))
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
    Test pos neg fees4 (mult r) (10000*r) (126*r) (2400000*r) scale :=
  test_of_slices cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 1234 3740 5026 0 126 1981 30152 :=
  Erdos699.Peaks.Eight.Hk.pairRank_of_floor (F:=495) entropy all_powers (by decide)
    (by decide) (by decide +kernel) (by decide)

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s55Floor
