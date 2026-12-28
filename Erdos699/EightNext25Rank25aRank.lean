module

public import Erdos699.EightNext25Rank25aPrefix0
public import Erdos699.EightNext25Rank25aPrefix1
public import Erdos699.EightNext25Rank25aPrefix2
public import Erdos699.EightNext25Rank25aPrefix3
public import Erdos699.EightNext25Rank25aPrefix4
public import Erdos699.EightNext25Rank25aPrefix5
public import Erdos699.EightNext25Rank25aPrefix6
public import Erdos699.EightNext25Rank25aPrefix7
public import Erdos699.EightNext25Rank25aPrefix8
public import Erdos699.EightNext25Rank25aPrefix9
public import Erdos699.EightNext25Rank25aPrefix10
public import Erdos699.EightNext25Rank25aPrefix11
public import Erdos699.EightNext25Rank25aPrefix12
public import Erdos699.EightNext25Rank25aPrefix13
public import Erdos699.EightNext25Rank25aPrefix14
public import Erdos699.EightNext25Rank25aPrefix15
public import Erdos699.EightNext25RankFloor
public import Erdos699.EightNext25Rank25aCellsData
public import Erdos699.EightNext25Rank25aPacked
public import Erdos699.EightNext25Rank25aExact0
public import Erdos699.EightNext25Rank25aExact1
public import Erdos699.EightNext25Rank25aExact2
public import Erdos699.EightNext25Rank25aExact3
public import Erdos699.EightNext25Rank25aExact4
public import Erdos699.EightNext25Rank25aExact5
public import Erdos699.EightNext25Rank25aExact6
public import Erdos699.EightNext25Rank25aExact7
public import Erdos699.EightNext25Rank25aExact8
public import Erdos699.EightNext25Rank25aExact9
public import Erdos699.EightNext25Rank25aExact10
public import Erdos699.EightNext25Rank25aExact11
public import Erdos699.EightNext25Rank25aExact12
public import Erdos699.EightNext25Rank25aExact13
public import Erdos699.EightNext25Rank25aExact14
public import Erdos699.EightNext25Rank25aExact15
public import Erdos699.EightNext25Rank25aExact16
public import Erdos699.EightNext25Rank25aExact17
public import Erdos699.EightNext25Rank25aExact18
public import Erdos699.EightNext25Rank25aWide0
public import Erdos699.EightNext25Rank25aWide1
public import Erdos699.EightNext25Rank25aWide2
public import Erdos699.EightNext25Rank25aWide3
public import Erdos699.EightNext25Rank25aWide4
public import Erdos699.EightNext25Rank25aWide5
public import Erdos699.EightNext25Rank25aWide6
public import Erdos699.EightNext25Rank25aWide7
public import Erdos699.EightNext25Rank25aWide8
public import Erdos699.EightNext25Rank25aWide9
public import Erdos699.EightNext25Rank25aWide10
public import Erdos699.EightNext25Rank25aWide11

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25aFloor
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
  exact RankSlice.Checked.append Cell.z (a:=cells0) (b:=(cells1 ++ (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15))))))))))))))) (s:=0) (t:=1536)
      prefix0_sound cells0_length (RankSlice.Checked.append Cell.z (a:=cells1) (b:=(cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15)))))))))))))) (s:=1536) (t:=2774)
      prefix1_sound cells1_length (RankSlice.Checked.append Cell.z (a:=cells2) (b:=(cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15))))))))))))) (s:=2774) (t:=3794)
      prefix2_sound cells2_length (RankSlice.Checked.append Cell.z (a:=cells3) (b:=(cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15)))))))))))) (s:=3794) (t:=5007)
      prefix3_sound cells3_length (RankSlice.Checked.append Cell.z (a:=cells4) (b:=(cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15))))))))))) (s:=5007) (t:=5933)
      prefix4_sound cells4_length (RankSlice.Checked.append Cell.z (a:=cells5) (b:=(cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15)))))))))) (s:=5933) (t:=7201)
      prefix5_sound cells5_length (RankSlice.Checked.append Cell.z (a:=cells6) (b:=(cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15))))))))) (s:=7201) (t:=8121)
      prefix6_sound cells6_length (RankSlice.Checked.append Cell.z (a:=cells7) (b:=(cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15)))))))) (s:=8121) (t:=9303)
      prefix7_sound cells7_length (RankSlice.Checked.append Cell.z (a:=cells8) (b:=(cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15))))))) (s:=9303) (t:=10461)
      prefix8_sound cells8_length (RankSlice.Checked.append Cell.z (a:=cells9) (b:=(cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15)))))) (s:=10461) (t:=11505)
      prefix9_sound cells9_length (RankSlice.Checked.append Cell.z (a:=cells10) (b:=(cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15))))) (s:=11505) (t:=12801)
      prefix10_sound cells10_length (RankSlice.Checked.append Cell.z (a:=cells11) (b:=(cells12 ++ (cells13 ++ (cells14 ++ cells15)))) (s:=12801) (t:=13807)
      prefix11_sound cells11_length (RankSlice.Checked.append Cell.z (a:=cells12) (b:=(cells13 ++ (cells14 ++ cells15))) (s:=13807) (t:=15040)
      prefix12_sound cells12_length (RankSlice.Checked.append Cell.z (a:=cells13) (b:=(cells14 ++ cells15)) (s:=15040) (t:=16242)
      prefix13_sound cells13_length (RankSlice.Checked.append Cell.z (a:=cells14) (b:=cells15) (s:=16242) (t:=17460)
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
      windows3))
      (Packed.join
      (Packed.join
      windows4
      windows5)
      (Packed.join
      windows6
      (Packed.join
      windows7
      windows8))))
      (Packed.join
      (Packed.join
      (Packed.join
      windows9
      windows10)
      (Packed.join
      windows11
      (Packed.join
      windows12
      windows13)))
      (Packed.join
      (Packed.join
      windows14
      windows15)
      (Packed.join
      windows16
      (Packed.join
      windows17
      windows18))))))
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
    Test pos neg fees4 (mult r) (10000*r) (125*r) (2400000*r) scale :=
  test_of_slices cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 1287 3823 4890 0 125 1988 38500 :=
  Erdos699.Peaks.Eight.Hk.pairRank_of_floor (F:=495) entropy all_powers (by decide)
    (by decide) (by decide +kernel) (by decide)

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25aFloor
