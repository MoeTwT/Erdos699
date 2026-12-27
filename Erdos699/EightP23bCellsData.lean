module

public import Erdos699.EightP23bCellsDataPart0
public import Erdos699.EightP23bCellsDataPart1
public import Erdos699.EightP23bCellsDataPart2
public import Erdos699.EightP23bCellsDataPart3
public import Erdos699.EightP23bCellsDataPart4
public import Erdos699.EightP23bCellsDataPart5
public import Erdos699.EightP23bCellsDataPart6
public import Erdos699.EightP23bCellsDataPart7
public import Erdos699.EightP23bCellsDataPart8
public import Erdos699.EightP23bCellsDataPart9
public import Erdos699.EightP23bCellsDataPart10
public import Erdos699.EightP23bCellsDataPart11

/-!
# Rank lower bounds on the initial intervals
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23bFloor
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
      (i := 0) (j := 1203) cells0_check cells0_length
      (append_checked (a := cells1) (b := (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ cells11))))))))))
      (i := 1203) (j := 2399) cells1_check cells1_length
      (append_checked (a := cells2) (b := (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ cells11)))))))))
      (i := 2399) (j := 3589) cells2_check cells2_length
      (append_checked (a := cells3) (b := (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ cells11))))))))
      (i := 3589) (j := 4773) cells3_check cells3_length
      (append_checked (a := cells4) (b := (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ cells11)))))))
      (i := 4773) (j := 5940) cells4_check cells4_length
      (append_checked (a := cells5) (b := (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ cells11))))))
      (i := 5940) (j := 7038) cells5_check cells5_length
      (append_checked (a := cells6) (b := (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ cells11)))))
      (i := 7038) (j := 8058) cells6_check cells6_length
      (append_checked (a := cells7) (b := (cells8 ++ (cells9 ++ (cells10 ++ cells11))))
      (i := 8058) (j := 9088) cells7_check cells7_length
      (append_checked (a := cells8) (b := (cells9 ++ (cells10 ++ cells11)))
      (i := 9088) (j := 10198) cells8_check cells8_length
      (append_checked (a := cells9) (b := (cells10 ++ cells11))
      (i := 10198) (j := 11421) cells9_check cells9_length
      (append_checked (a := cells10) (b := cells11)
      (i := 11421) (j := 12703) cells10_check cells10_length
      (cells11_check)))))))))))

theorem cells_length : cells.length = 13662 := by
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

end Erdos699.Peaks.Eight.FourPoint.P23bFloor
