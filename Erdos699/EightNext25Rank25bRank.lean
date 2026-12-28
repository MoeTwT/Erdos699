module

public import Erdos699.EightNext25Rank25bPrefix0
public import Erdos699.EightNext25Rank25bPrefix1
public import Erdos699.EightNext25Rank25bPrefix2
public import Erdos699.EightNext25Rank25bPrefix3
public import Erdos699.EightNext25Rank25bPrefix4
public import Erdos699.EightNext25Rank25bPrefix5
public import Erdos699.EightNext25Rank25bPrefix6
public import Erdos699.EightNext25Rank25bPrefix7
public import Erdos699.EightNext25Rank25bPrefix8
public import Erdos699.EightNext25Rank25bPrefix9
public import Erdos699.EightNext25Rank25bPrefix10
public import Erdos699.EightNext25Rank25bPrefix11
public import Erdos699.EightNext25Rank25bPrefix12
public import Erdos699.EightNext25Rank25bPrefix13
public import Erdos699.EightNext25Rank25bPrefix14
public import Erdos699.EightNext25Rank25bPrefix15
public import Erdos699.EightNext25Rank25bPrefix16
public import Erdos699.EightNext25Rank25bPrefix17
public import Erdos699.EightNext25Rank25bPrefix18
public import Erdos699.EightNext25Rank25bPrefix19
public import Erdos699.EightNext25Rank25bPrefix20
public import Erdos699.EightNext25Rank25bPrefix21
public import Erdos699.EightNext25Rank25bPrefix22
public import Erdos699.EightNext25Rank25bPrefix23
public import Erdos699.EightNext25Rank25bPrefix24
public import Erdos699.EightNext25Rank25bPrefix25
public import Erdos699.EightNext25Rank25bPrefix26
public import Erdos699.EightNext25Rank25bPrefix27
public import Erdos699.EightNext25Rank25bPrefix28
public import Erdos699.EightNext25Rank25bPrefix29
public import Erdos699.EightNext25Rank25bPrefix30
public import Erdos699.EightNext25Rank25bPrefix31
public import Erdos699.EightNext25RankFloor
public import Erdos699.EightNext25Rank25bCellsData
public import Erdos699.EightNext25Rank25bPacked
public import Erdos699.EightNext25Rank25bExact0
public import Erdos699.EightNext25Rank25bExact1
public import Erdos699.EightNext25Rank25bExact2
public import Erdos699.EightNext25Rank25bExact3
public import Erdos699.EightNext25Rank25bExact4
public import Erdos699.EightNext25Rank25bExact5
public import Erdos699.EightNext25Rank25bExact6
public import Erdos699.EightNext25Rank25bExact7
public import Erdos699.EightNext25Rank25bExact8
public import Erdos699.EightNext25Rank25bWide0
public import Erdos699.EightNext25Rank25bWide1
public import Erdos699.EightNext25Rank25bWide2
public import Erdos699.EightNext25Rank25bWide3
public import Erdos699.EightNext25Rank25bWide4
public import Erdos699.EightNext25Rank25bWide5
public import Erdos699.EightNext25Rank25bWide6
public import Erdos699.EightNext25Rank25bWide7
public import Erdos699.EightNext25Rank25bWide8
public import Erdos699.EightNext25Rank25bWide9
public import Erdos699.EightNext25Rank25bWide10
public import Erdos699.EightNext25Rank25bWide11

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25bFloor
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
  exact RankSlice.Checked.append Cell.z (a:=cells0) (b:=(cells1 ++ (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))))))))))))))))))))))))) (s:=0) (t:=1540)
      prefix0_sound cells0_length (RankSlice.Checked.append Cell.z (a:=cells1) (b:=(cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))))))))))))))))))))))) (s:=1540) (t:=2934)
      prefix1_sound cells1_length (RankSlice.Checked.append Cell.z (a:=cells2) (b:=(cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))))))))))))))))))))))) (s:=2934) (t:=4024)
      prefix2_sound cells2_length (RankSlice.Checked.append Cell.z (a:=cells3) (b:=(cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))))))))))))))))))))) (s:=4024) (t:=5440)
      prefix3_sound cells3_length (RankSlice.Checked.append Cell.z (a:=cells4) (b:=(cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))))))))))))))))))))) (s:=5440) (t:=6559)
      prefix4_sound cells4_length (RankSlice.Checked.append Cell.z (a:=cells5) (b:=(cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))))))))))))))))))) (s:=6559) (t:=7739)
      prefix5_sound cells5_length (RankSlice.Checked.append Cell.z (a:=cells6) (b:=(cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))))))))))))))))))) (s:=7739) (t:=9119)
      prefix6_sound cells6_length (RankSlice.Checked.append Cell.z (a:=cells7) (b:=(cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))))))))))))))))) (s:=9119) (t:=10097)
      prefix7_sound cells7_length (RankSlice.Checked.append Cell.z (a:=cells8) (b:=(cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))))))))))))))))) (s:=10097) (t:=11249)
      prefix8_sound cells8_length (RankSlice.Checked.append Cell.z (a:=cells9) (b:=(cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))))))))))))))) (s:=11249) (t:=12224)
      prefix9_sound cells9_length (RankSlice.Checked.append Cell.z (a:=cells10) (b:=(cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))))))))))))))) (s:=12224) (t:=13603)
      prefix10_sound cells10_length (RankSlice.Checked.append Cell.z (a:=cells11) (b:=(cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))))))))))))) (s:=13603) (t:=14599)
      prefix11_sound cells11_length (RankSlice.Checked.append Cell.z (a:=cells12) (b:=(cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))))))))))))) (s:=14599) (t:=15741)
      prefix12_sound cells12_length (RankSlice.Checked.append Cell.z (a:=cells13) (b:=(cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))))))))))) (s:=15741) (t:=16546)
      prefix13_sound cells13_length (RankSlice.Checked.append Cell.z (a:=cells14) (b:=(cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))))))))))) (s:=16546) (t:=17808)
      prefix14_sound cells14_length (RankSlice.Checked.append Cell.z (a:=cells15) (b:=(cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))))))))) (s:=17808) (t:=18960)
      prefix15_sound cells15_length (RankSlice.Checked.append Cell.z (a:=cells16) (b:=(cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))))))))) (s:=18960) (t:=20011)
      prefix16_sound cells16_length (RankSlice.Checked.append Cell.z (a:=cells17) (b:=(cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))))))) (s:=20011) (t:=21069)
      prefix17_sound cells17_length (RankSlice.Checked.append Cell.z (a:=cells18) (b:=(cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))))))) (s:=21069) (t:=22253)
      prefix18_sound cells18_length (RankSlice.Checked.append Cell.z (a:=cells19) (b:=(cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))))) (s:=22253) (t:=23523)
      prefix19_sound cells19_length (RankSlice.Checked.append Cell.z (a:=cells20) (b:=(cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))))) (s:=23523) (t:=24340)
      prefix20_sound cells20_length (RankSlice.Checked.append Cell.z (a:=cells21) (b:=(cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))) (s:=24340) (t:=25534)
      prefix21_sound cells21_length (RankSlice.Checked.append Cell.z (a:=cells22) (b:=(cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))) (s:=25534) (t:=26578)
      prefix22_sound cells22_length (RankSlice.Checked.append Cell.z (a:=cells23) (b:=(cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))) (s:=26578) (t:=27982)
      prefix23_sound cells23_length (RankSlice.Checked.append Cell.z (a:=cells24) (b:=(cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))) (s:=27982) (t:=29066)
      prefix24_sound cells24_length (RankSlice.Checked.append Cell.z (a:=cells25) (b:=(cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))) (s:=29066) (t:=30182)
      prefix25_sound cells25_length (RankSlice.Checked.append Cell.z (a:=cells26) (b:=(cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))) (s:=30182) (t:=31754)
      prefix26_sound cells26_length (RankSlice.Checked.append Cell.z (a:=cells27) (b:=(cells28 ++ (cells29 ++ (cells30 ++ cells31)))) (s:=31754) (t:=32856)
      prefix27_sound cells27_length (RankSlice.Checked.append Cell.z (a:=cells28) (b:=(cells29 ++ (cells30 ++ cells31))) (s:=32856) (t:=34227)
      prefix28_sound cells28_length (RankSlice.Checked.append Cell.z (a:=cells29) (b:=(cells30 ++ cells31)) (s:=34227) (t:=35837)
      prefix29_sound cells29_length (RankSlice.Checked.append Cell.z (a:=cells30) (b:=cells31) (s:=35837) (t:=37037)
      prefix30_sound cells30_length (prefix31_sound)))))))))))))))))))))))))))))))

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 402653184 := by
  rw [cells_length]
  exact Bands.join (exact_band plus_ones minus_ones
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
      windows8)))))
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
    Test pos neg fees4 (mult r) (10000*r) (62*r) (2400000*r) scale :=
  test_of_slices cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 1200 4070 4730 0 62 1962 56000 :=
  Erdos699.Peaks.Eight.Hk.pairRank_of_floor (F:=507) entropy all_powers (by decide)
    (by decide) (by decide +kernel) (by decide)

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25bFloor
