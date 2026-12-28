module

public import Erdos699.EightNext25RankFloor
public import Erdos699.EightOrd0162Rank25s48CellsData
public import Erdos699.EightOrd0162Rank25s48Packed
public import Erdos699.EightOrd0162Rank25s48Exact0
public import Erdos699.EightOrd0162Rank25s48Exact1
public import Erdos699.EightOrd0162Rank25s48Exact2
public import Erdos699.EightOrd0162Rank25s48Exact3
public import Erdos699.EightOrd0162Rank25s48Exact4
public import Erdos699.EightOrd0162Rank25s48Exact5
public import Erdos699.EightOrd0162Rank25s48Exact6
public import Erdos699.EightOrd0162Rank25s48Exact7
public import Erdos699.EightOrd0162Rank25s48Exact8
public import Erdos699.EightOrd0162Rank25s48Exact9
public import Erdos699.EightOrd0162Rank25s48Exact10
public import Erdos699.EightOrd0162Rank25s48Exact11
public import Erdos699.EightOrd0162Rank25s48Exact12
public import Erdos699.EightOrd0162Rank25s48Exact13
public import Erdos699.EightOrd0162Rank25s48Wide0
public import Erdos699.EightOrd0162Rank25s48Wide1
public import Erdos699.EightOrd0162Rank25s48Wide2
public import Erdos699.EightOrd0162Rank25s48Wide3
public import Erdos699.EightOrd0162Rank25s48Wide4
public import Erdos699.EightOrd0162Rank25s48Wide5
public import Erdos699.EightOrd0162Rank25s48Wide6
public import Erdos699.EightOrd0162Rank25s48Wide7
public import Erdos699.EightOrd0162Rank25s48Wide8
public import Erdos699.EightOrd0162Rank25s48Wide9
public import Erdos699.EightOrd0162Rank25s48Wide10
public import Erdos699.EightOrd0162Rank25s48Wide11

/-!
# Explicit lower bound for the numerator of a nonzero three-pole minor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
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
  exact RankSlice.Checked.append Cell.z (a:=cells0) (b:=(cells1 ++ (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18)))))))))))))))))) (s:=0) (t:=2150)
      prefix0_sound cells0_length (RankSlice.Checked.append Cell.z (a:=cells1) (b:=(cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18))))))))))))))))) (s:=2150) (t:=3556)
      prefix1_sound cells1_length (RankSlice.Checked.append Cell.z (a:=cells2) (b:=(cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18)))))))))))))))) (s:=3556) (t:=5270)
      prefix2_sound cells2_length (RankSlice.Checked.append Cell.z (a:=cells3) (b:=(cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18))))))))))))))) (s:=5270) (t:=6660)
      prefix3_sound cells3_length (RankSlice.Checked.append Cell.z (a:=cells4) (b:=(cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18)))))))))))))) (s:=6660) (t:=8424)
      prefix4_sound cells4_length (RankSlice.Checked.append Cell.z (a:=cells5) (b:=(cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18))))))))))))) (s:=8424) (t:=9652)
      prefix5_sound cells5_length (RankSlice.Checked.append Cell.z (a:=cells6) (b:=(cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18)))))))))))) (s:=9652) (t:=11080)
      prefix6_sound cells6_length (RankSlice.Checked.append Cell.z (a:=cells7) (b:=(cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18))))))))))) (s:=11080) (t:=12190)
      prefix7_sound cells7_length (RankSlice.Checked.append Cell.z (a:=cells8) (b:=(cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18)))))))))) (s:=12190) (t:=13730)
      prefix8_sound cells8_length (RankSlice.Checked.append Cell.z (a:=cells9) (b:=(cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18))))))))) (s:=13730) (t:=15129)
      prefix9_sound cells9_length (RankSlice.Checked.append Cell.z (a:=cells10) (b:=(cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18)))))))) (s:=15129) (t:=16839)
      prefix10_sound cells10_length (RankSlice.Checked.append Cell.z (a:=cells11) (b:=(cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18))))))) (s:=16839) (t:=17835)
      prefix11_sound cells11_length (RankSlice.Checked.append Cell.z (a:=cells12) (b:=(cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18)))))) (s:=17835) (t:=19161)
      prefix12_sound cells12_length (RankSlice.Checked.append Cell.z (a:=cells13) (b:=(cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18))))) (s:=19161) (t:=20630)
      prefix13_sound cells13_length (RankSlice.Checked.append Cell.z (a:=cells14) (b:=(cells15 ++ (cells16 ++ (cells17 ++ cells18)))) (s:=20630) (t:=22157)
      prefix14_sound cells14_length (RankSlice.Checked.append Cell.z (a:=cells15) (b:=(cells16 ++ (cells17 ++ cells18))) (s:=22157) (t:=23757)
      prefix15_sound cells15_length (RankSlice.Checked.append Cell.z (a:=cells16) (b:=(cells17 ++ cells18)) (s:=23757) (t:=25229)
      prefix16_sound cells16_length (RankSlice.Checked.append Cell.z (a:=cells17) (b:=cells18) (s:=25229) (t:=26942)
      prefix17_sound cells17_length (prefix18_sound))))))))))))))))))

theorem all_intervals : Bands.Band plus4 minus4 fees4 0 cells.length 1207959552 := by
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
      windows13)))))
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
    Test pos neg fees4 (mult r) (10000*r) (123*r) (3600000*r) scale :=
  test_of_slices cells_checked plus_ones minus_ones rates4 coverCost lastCost start4 all_intervals r

theorem uniform_rank : Erdos699.Peaks.Eight.Hk.PairRank 1224 4033 4743 0 123 1971 56772 :=
  Erdos699.Peaks.Eight.Hk.pairRank_of_floor (F:=497) entropy all_powers (by decide)
    (by decide) (by decide +kernel) (by decide)

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
