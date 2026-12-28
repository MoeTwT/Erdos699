module

public import Erdos699.EightNext25Rank25fPrefix0
public import Erdos699.EightNext25Rank25fPrefix1
public import Erdos699.EightNext25Rank25fPrefix2
public import Erdos699.EightNext25Rank25fPrefix3
public import Erdos699.EightNext25Rank25fPrefix4
public import Erdos699.EightNext25Rank25fPrefix5
public import Erdos699.EightNext25Rank25fPrefix6
public import Erdos699.EightNext25Rank25fPrefix7
public import Erdos699.EightNext25Rank25fPrefix8
public import Erdos699.EightNext25Rank25fPrefix9
public import Erdos699.EightNext25Rank25fPrefix10
public import Erdos699.EightNext25Rank25fPrefix11
public import Erdos699.EightNext25Rank25fPrefix12
public import Erdos699.EightNext25Rank25fPrefix13
public import Erdos699.EightNext25Rank25fPrefix14
public import Erdos699.EightNext25Rank25fPrefix15
public import Erdos699.EightNext25RankFloor
public import Erdos699.EightNext25Rank25fCellsData
public import Erdos699.EightNext25Rank25fPacked
public import Erdos699.EightNext25Rank25fExact0
public import Erdos699.EightNext25Rank25fExact1
public import Erdos699.EightNext25Rank25fExact2
public import Erdos699.EightNext25Rank25fExact3
public import Erdos699.EightNext25Rank25fExact4
public import Erdos699.EightNext25Rank25fExact5
public import Erdos699.EightNext25Rank25fExact6
public import Erdos699.EightNext25Rank25fExact7
public import Erdos699.EightNext25Rank25fExact8
public import Erdos699.EightNext25Rank25fExact9
public import Erdos699.EightNext25Rank25fExact10
public import Erdos699.EightNext25Rank25fExact11
public import Erdos699.EightNext25Rank25fExact12
public import Erdos699.EightNext25Rank25fExact13
public import Erdos699.EightNext25Rank25fExact14
public import Erdos699.EightNext25Rank25fExact15
public import Erdos699.EightNext25Rank25fExact16
public import Erdos699.EightNext25Rank25fExact17
public import Erdos699.EightNext25Rank25fExact18
public import Erdos699.EightNext25Rank25fExact19
public import Erdos699.EightNext25Rank25fWide0
public import Erdos699.EightNext25Rank25fWide1
public import Erdos699.EightNext25Rank25fWide2
public import Erdos699.EightNext25Rank25fWide3
public import Erdos699.EightNext25Rank25fWide4
public import Erdos699.EightNext25Rank25fWide5
public import Erdos699.EightNext25Rank25fWide6
public import Erdos699.EightNext25Rank25fWide7
public import Erdos699.EightNext25Rank25fWide8
public import Erdos699.EightNext25Rank25fWide9
public import Erdos699.EightNext25Rank25fWide10
public import Erdos699.EightNext25Rank25fWide11

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25fFloor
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
  exact RankSlice.Checked.append Cell.z (a:=cells0) (b:=(cells1 ++ (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15))))))))))))))) (s:=0) (t:=1523)
      prefix0_sound cells0_length (RankSlice.Checked.append Cell.z (a:=cells1) (b:=(cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15)))))))))))))) (s:=1523) (t:=2749)
      prefix1_sound cells1_length (RankSlice.Checked.append Cell.z (a:=cells2) (b:=(cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15))))))))))))) (s:=2749) (t:=3794)
      prefix2_sound cells2_length (RankSlice.Checked.append Cell.z (a:=cells3) (b:=(cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15)))))))))))) (s:=3794) (t:=5008)
      prefix3_sound cells3_length (RankSlice.Checked.append Cell.z (a:=cells4) (b:=(cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15))))))))))) (s:=5008) (t:=5973)
      prefix4_sound cells4_length (RankSlice.Checked.append Cell.z (a:=cells5) (b:=(cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15)))))))))) (s:=5973) (t:=7315)
      prefix5_sound cells5_length (RankSlice.Checked.append Cell.z (a:=cells6) (b:=(cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15))))))))) (s:=7315) (t:=8365)
      prefix6_sound cells6_length (RankSlice.Checked.append Cell.z (a:=cells7) (b:=(cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15)))))))) (s:=8365) (t:=9428)
      prefix7_sound cells7_length (RankSlice.Checked.append Cell.z (a:=cells8) (b:=(cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15))))))) (s:=9428) (t:=10552)
      prefix8_sound cells8_length (RankSlice.Checked.append Cell.z (a:=cells9) (b:=(cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15)))))) (s:=10552) (t:=11545)
      prefix9_sound cells9_length (RankSlice.Checked.append Cell.z (a:=cells10) (b:=(cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15))))) (s:=11545) (t:=12683)
      prefix10_sound cells10_length (RankSlice.Checked.append Cell.z (a:=cells11) (b:=(cells12 ++ (cells13 ++ (cells14 ++ cells15)))) (s:=12683) (t:=13590)
      prefix11_sound cells11_length (RankSlice.Checked.append Cell.z (a:=cells12) (b:=(cells13 ++ (cells14 ++ cells15))) (s:=13590) (t:=14916)
      prefix12_sound cells12_length (RankSlice.Checked.append Cell.z (a:=cells13) (b:=(cells14 ++ cells15)) (s:=14916) (t:=16019)
      prefix13_sound cells13_length (RankSlice.Checked.append Cell.z (a:=cells14) (b:=cells15) (s:=16019) (t:=17409)
      prefix14_sound cells14_length (prefix15_sound)))))))))))))))

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 603979776 := by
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
      windows16)
      (Packed.join
      windows17
      (Packed.join
      windows18
      windows19))))))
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
    Test pos neg fees4 (mult r) (10000*r) (127*r) (2400000*r) scale :=
  test_of_slices cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 1268 3884 4848 0 127 1980 41000 :=
  Erdos699.Peaks.Eight.Hk.pairRank_of_floor (F:=496) entropy all_powers (by decide)
    (by decide) (by decide +kernel) (by decide)

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25fFloor
