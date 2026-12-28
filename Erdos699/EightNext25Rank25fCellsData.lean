module

public import Erdos699.EightNext25Rank25fCellsDataPart0
public import Erdos699.EightNext25Rank25fCellsDataPart1
public import Erdos699.EightNext25Rank25fCellsDataPart2
public import Erdos699.EightNext25Rank25fCellsDataPart3
public import Erdos699.EightNext25Rank25fCellsDataPart4
public import Erdos699.EightNext25Rank25fCellsDataPart5
public import Erdos699.EightNext25Rank25fCellsDataPart6
public import Erdos699.EightNext25Rank25fCellsDataPart7
public import Erdos699.EightNext25Rank25fCellsDataPart8
public import Erdos699.EightNext25Rank25fCellsDataPart9
public import Erdos699.EightNext25Rank25fCellsDataPart10
public import Erdos699.EightNext25Rank25fCellsDataPart11
public import Erdos699.EightNext25Rank25fCellsDataPart12
public import Erdos699.EightNext25Rank25fCellsDataPart13
public import Erdos699.EightNext25Rank25fCellsDataPart14
public import Erdos699.EightNext25Rank25fCellsDataPart15

/-!
# Rank lower bounds on the initial intervals
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25fFloor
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

def cells : List Cell := (cells0 ++ (cells1 ++ (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15)))))))))))))))

theorem cells_checked : table 0 cells = true := by
  unfold cells
  exact append_checked (a := cells0) (b := (cells1 ++ (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15)))))))))))))))
      (i := 0) (j := 1523) cells0_check cells0_length
      (append_checked (a := cells1) (b := (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15))))))))))))))
      (i := 1523) (j := 2749) cells1_check cells1_length
      (append_checked (a := cells2) (b := (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15)))))))))))))
      (i := 2749) (j := 3794) cells2_check cells2_length
      (append_checked (a := cells3) (b := (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15))))))))))))
      (i := 3794) (j := 5008) cells3_check cells3_length
      (append_checked (a := cells4) (b := (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15)))))))))))
      (i := 5008) (j := 5973) cells4_check cells4_length
      (append_checked (a := cells5) (b := (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15))))))))))
      (i := 5973) (j := 7315) cells5_check cells5_length
      (append_checked (a := cells6) (b := (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15)))))))))
      (i := 7315) (j := 8365) cells6_check cells6_length
      (append_checked (a := cells7) (b := (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15))))))))
      (i := 8365) (j := 9428) cells7_check cells7_length
      (append_checked (a := cells8) (b := (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15)))))))
      (i := 9428) (j := 10552) cells8_check cells8_length
      (append_checked (a := cells9) (b := (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15))))))
      (i := 10552) (j := 11545) cells9_check cells9_length
      (append_checked (a := cells10) (b := (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15)))))
      (i := 11545) (j := 12683) cells10_check cells10_length
      (append_checked (a := cells11) (b := (cells12 ++ (cells13 ++ (cells14 ++ cells15))))
      (i := 12683) (j := 13590) cells11_check cells11_length
      (append_checked (a := cells12) (b := (cells13 ++ (cells14 ++ cells15)))
      (i := 13590) (j := 14916) cells12_check cells12_length
      (append_checked (a := cells13) (b := (cells14 ++ cells15))
      (i := 14916) (j := 16019) cells13_check cells13_length
      (append_checked (a := cells14) (b := cells15)
      (i := 16019) (j := 17409) cells14_check cells14_length
      (cells15_check)))))))))))))))

theorem cells_length : cells.length = 17980 := by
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
  omega

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25fFloor
