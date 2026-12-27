module

public import Erdos699.EightP27cCellsDataPart0
public import Erdos699.EightP27cCellsDataPart1
public import Erdos699.EightP27cCellsDataPart2
public import Erdos699.EightP27cCellsDataPart3
public import Erdos699.EightP27cCellsDataPart4
public import Erdos699.EightP27cCellsDataPart5
public import Erdos699.EightP27cCellsDataPart6
public import Erdos699.EightP27cCellsDataPart7
public import Erdos699.EightP27cCellsDataPart8
public import Erdos699.EightP27cCellsDataPart9
public import Erdos699.EightP27cCellsDataPart10
public import Erdos699.EightP27cCellsDataPart11

/-!
# Rank lower bounds on the initial intervals
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27cFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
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

def cells : List Cell := (cells0 ++ (cells1 ++ (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ cells11)))))))))))

theorem cells_checked : table 0 cells = true := by
  unfold cells
  exact append_checked (a := cells0) (b := (cells1 ++ (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ cells11)))))))))))
      (i := 0) (j := 1442) cells0_check cells0_length
      (append_checked (a := cells1) (b := (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ cells11))))))))))
      (i := 1442) (j := 2576) cells1_check cells1_length
      (append_checked (a := cells2) (b := (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ cells11)))))))))
      (i := 2576) (j := 3764) cells2_check cells2_length
      (append_checked (a := cells3) (b := (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ cells11))))))))
      (i := 3764) (j := 4756) cells3_check cells3_length
      (append_checked (a := cells4) (b := (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ cells11)))))))
      (i := 4756) (j := 6006) cells4_check cells4_length
      (append_checked (a := cells5) (b := (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ cells11))))))
      (i := 6006) (j := 6928) cells5_check cells5_length
      (append_checked (a := cells6) (b := (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ cells11)))))
      (i := 6928) (j := 7976) cells6_check cells6_length
      (append_checked (a := cells7) (b := (cells8 ++ (cells9 ++ (cells10 ++ cells11))))
      (i := 7976) (j := 9172) cells7_check cells7_length
      (append_checked (a := cells8) (b := (cells9 ++ (cells10 ++ cells11)))
      (i := 9172) (j := 10254) cells8_check cells8_length
      (append_checked (a := cells9) (b := (cells10 ++ cells11))
      (i := 10254) (j := 11576) cells9_check cells9_length
      (append_checked (a := cells10) (b := cells11)
      (i := 11576) (j := 12780) cells10_check cells10_length
      (cells11_check)))))))))))

theorem cells_length : cells.length = 13192 := by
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
  omega

end Erdos699.Peaks.Eight.FourPoint.P27cFloor
