module

public import Erdos699.EightNext25Rank25bCellsDataPart0
public import Erdos699.EightNext25Rank25bCellsDataPart1
public import Erdos699.EightNext25Rank25bCellsDataPart2
public import Erdos699.EightNext25Rank25bCellsDataPart3
public import Erdos699.EightNext25Rank25bCellsDataPart4
public import Erdos699.EightNext25Rank25bCellsDataPart5
public import Erdos699.EightNext25Rank25bCellsDataPart6
public import Erdos699.EightNext25Rank25bCellsDataPart7
public import Erdos699.EightNext25Rank25bCellsDataPart8
public import Erdos699.EightNext25Rank25bCellsDataPart9
public import Erdos699.EightNext25Rank25bCellsDataPart10
public import Erdos699.EightNext25Rank25bCellsDataPart11
public import Erdos699.EightNext25Rank25bCellsDataPart12
public import Erdos699.EightNext25Rank25bCellsDataPart13
public import Erdos699.EightNext25Rank25bCellsDataPart14
public import Erdos699.EightNext25Rank25bCellsDataPart15
public import Erdos699.EightNext25Rank25bCellsDataPart16
public import Erdos699.EightNext25Rank25bCellsDataPart17
public import Erdos699.EightNext25Rank25bCellsDataPart18
public import Erdos699.EightNext25Rank25bCellsDataPart19
public import Erdos699.EightNext25Rank25bCellsDataPart20
public import Erdos699.EightNext25Rank25bCellsDataPart21
public import Erdos699.EightNext25Rank25bCellsDataPart22
public import Erdos699.EightNext25Rank25bCellsDataPart23
public import Erdos699.EightNext25Rank25bCellsDataPart24
public import Erdos699.EightNext25Rank25bCellsDataPart25
public import Erdos699.EightNext25Rank25bCellsDataPart26
public import Erdos699.EightNext25Rank25bCellsDataPart27
public import Erdos699.EightNext25Rank25bCellsDataPart28
public import Erdos699.EightNext25Rank25bCellsDataPart29
public import Erdos699.EightNext25Rank25bCellsDataPart30
public import Erdos699.EightNext25Rank25bCellsDataPart31

/-!
# Rank lower bounds on the initial intervals
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25bFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem append_checked {a b : List Cell} {i j : ℕ}
    (ha : table i a = true) (hl : i + a.length = j) (hb : table j b = true) :
    table i (a ++ b) = true := by
  induction a generalizing i with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hl
    subst j
    exact hb
  | cons x xs ih =>
    simp only [List.cons_append, table, Bool.and_eq_true] at ha ⊢
    apply And.intro ha.1
    apply ih ha.2
    rw [List.length_cons] at hl
    omega

def cells : List Cell := (cells0 ++ (cells1 ++ (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))))))))))))))))))))))))

theorem cells_checked : table 0 cells = true := by
  unfold cells
  exact append_checked (a := cells0) (b := (cells1 ++ (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))))))))))))))))))))))))
      (i := 0) (j := 1540) cells0_check cells0_length
      (append_checked (a := cells1) (b := (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))))))))))))))))))))))))
      (i := 1540) (j := 2934) cells1_check cells1_length
      (append_checked (a := cells2) (b := (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))))))))))))))))))))))
      (i := 2934) (j := 4024) cells2_check cells2_length
      (append_checked (a := cells3) (b := (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))))))))))))))))))))))
      (i := 4024) (j := 5440) cells3_check cells3_length
      (append_checked (a := cells4) (b := (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))))))))))))))))))))
      (i := 5440) (j := 6559) cells4_check cells4_length
      (append_checked (a := cells5) (b := (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))))))))))))))))))))
      (i := 6559) (j := 7739) cells5_check cells5_length
      (append_checked (a := cells6) (b := (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))))))))))))))))))
      (i := 7739) (j := 9119) cells6_check cells6_length
      (append_checked (a := cells7) (b := (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))))))))))))))))))
      (i := 9119) (j := 10097) cells7_check cells7_length
      (append_checked (a := cells8) (b := (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))))))))))))))))
      (i := 10097) (j := 11249) cells8_check cells8_length
      (append_checked (a := cells9) (b := (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))))))))))))))))
      (i := 11249) (j := 12224) cells9_check cells9_length
      (append_checked (a := cells10) (b := (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))))))))))))))
      (i := 12224) (j := 13603) cells10_check cells10_length
      (append_checked (a := cells11) (b := (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))))))))))))))
      (i := 13603) (j := 14599) cells11_check cells11_length
      (append_checked (a := cells12) (b := (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))))))))))))
      (i := 14599) (j := 15741) cells12_check cells12_length
      (append_checked (a := cells13) (b := (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))))))))))))
      (i := 15741) (j := 16546) cells13_check cells13_length
      (append_checked (a := cells14) (b := (cells15 ++ (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))))))))))
      (i := 16546) (j := 17808) cells14_check cells14_length
      (append_checked (a := cells15) (b := (cells16 ++ (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))))))))))
      (i := 17808) (j := 18960) cells15_check cells15_length
      (append_checked (a := cells16) (b := (cells17 ++ (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))))))))
      (i := 18960) (j := 20011) cells16_check cells16_length
      (append_checked (a := cells17) (b := (cells18 ++ (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))))))))
      (i := 20011) (j := 21069) cells17_check cells17_length
      (append_checked (a := cells18) (b := (cells19 ++ (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))))))
      (i := 21069) (j := 22253) cells18_check cells18_length
      (append_checked (a := cells19) (b := (cells20 ++ (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))))))
      (i := 22253) (j := 23523) cells19_check cells19_length
      (append_checked (a := cells20) (b := (cells21 ++ (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))))
      (i := 23523) (j := 24340) cells20_check cells20_length
      (append_checked (a := cells21) (b := (cells22 ++ (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))))
      (i := 24340) (j := 25534) cells21_check cells21_length
      (append_checked (a := cells22) (b := (cells23 ++ (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))))
      (i := 25534) (j := 26578) cells22_check cells22_length
      (append_checked (a := cells23) (b := (cells24 ++ (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))))
      (i := 26578) (j := 27982) cells23_check cells23_length
      (append_checked (a := cells24) (b := (cells25 ++ (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))))
      (i := 27982) (j := 29066) cells24_check cells24_length
      (append_checked (a := cells25) (b := (cells26 ++ (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31))))))
      (i := 29066) (j := 30182) cells25_check cells25_length
      (append_checked (a := cells26) (b := (cells27 ++ (cells28 ++ (cells29 ++ (cells30 ++ cells31)))))
      (i := 30182) (j := 31754) cells26_check cells26_length
      (append_checked (a := cells27) (b := (cells28 ++ (cells29 ++ (cells30 ++ cells31))))
      (i := 31754) (j := 32856) cells27_check cells27_length
      (append_checked (a := cells28) (b := (cells29 ++ (cells30 ++ cells31)))
      (i := 32856) (j := 34227) cells28_check cells28_length
      (append_checked (a := cells29) (b := (cells30 ++ cells31))
      (i := 34227) (j := 35837) cells29_check cells29_length
      (append_checked (a := cells30) (b := cells31)
      (i := 35837) (j := 37037) cells30_check cells30_length
      (cells31_check)))))))))))))))))))))))))))))))

theorem cells_length : cells.length = 38380 := by
  unfold cells
  simp only [List.length_append]
  have h0 := cells0_length
  have h1 := cells1_length
  have h2 := cells2_length
  have h3 := cells3_length
  have h4 := cells4_length
  have h5 := cells5_length
  have h6 := cells6_length
  have h7 := cells7_length
  have h8 := cells8_length
  have h9 := cells9_length
  have h10 := cells10_length
  have h11 := cells11_length
  have h12 := cells12_length
  have h13 := cells13_length
  have h14 := cells14_length
  have h15 := cells15_length
  have h16 := cells16_length
  have h17 := cells17_length
  have h18 := cells18_length
  have h19 := cells19_length
  have h20 := cells20_length
  have h21 := cells21_length
  have h22 := cells22_length
  have h23 := cells23_length
  have h24 := cells24_length
  have h25 := cells25_length
  have h26 := cells26_length
  have h27 := cells27_length
  have h28 := cells28_length
  have h29 := cells29_length
  have h30 := cells30_length
  have h31 := cells31_length
  omega

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25bFloor
