module

public import Erdos699.EightNext25Rank25cCellsDataPart0
public import Erdos699.EightNext25Rank25cCellsDataPart1
public import Erdos699.EightNext25Rank25cCellsDataPart2
public import Erdos699.EightNext25Rank25cCellsDataPart3
public import Erdos699.EightNext25Rank25cCellsDataPart4
public import Erdos699.EightNext25Rank25cCellsDataPart5
public import Erdos699.EightNext25Rank25cCellsDataPart6
public import Erdos699.EightNext25Rank25cCellsDataPart7
public import Erdos699.EightNext25Rank25cCellsDataPart8
public import Erdos699.EightNext25Rank25cCellsDataPart9
public import Erdos699.EightNext25Rank25cCellsDataPart10
public import Erdos699.EightNext25Rank25cCellsDataPart11
public import Erdos699.EightNext25Rank25cCellsDataPart12
public import Erdos699.EightNext25Rank25cCellsDataPart13

/-!
# Rank lower bounds on the initial intervals
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25cFloor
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

def cells : List Cell := (cells0 ++ (cells1 ++ (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ cells13)))))))))))))

theorem cells_checked : table 0 cells = true := by
  unfold cells
  exact append_checked (a := cells0) (b := (cells1 ++ (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ cells13)))))))))))))
      (i := 0) (j := 1520) cells0_check cells0_length
      (append_checked (a := cells1) (b := (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ cells13))))))))))))
      (i := 1520) (j := 2690) cells1_check cells1_length
      (append_checked (a := cells2) (b := (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ cells13)))))))))))
      (i := 2690) (j := 3726) cells2_check cells2_length
      (append_checked (a := cells3) (b := (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ cells13))))))))))
      (i := 3726) (j := 4964) cells3_check cells3_length
      (append_checked (a := cells4) (b := (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ cells13)))))))))
      (i := 4964) (j := 6005) cells4_check cells4_length
      (append_checked (a := cells5) (b := (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ cells13))))))))
      (i := 6005) (j := 7234) cells5_check cells5_length
      (append_checked (a := cells6) (b := (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ cells13)))))))
      (i := 7234) (j := 8014) cells6_check cells6_length
      (append_checked (a := cells7) (b := (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ cells13))))))
      (i := 8014) (j := 9158) cells7_check cells7_length
      (append_checked (a := cells8) (b := (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ cells13)))))
      (i := 9158) (j := 10080) cells8_check cells8_length
      (append_checked (a := cells9) (b := (cells10 ++ (cells11 ++ (cells12 ++ cells13))))
      (i := 10080) (j := 11368) cells9_check cells9_length
      (append_checked (a := cells10) (b := (cells11 ++ (cells12 ++ cells13)))
      (i := 11368) (j := 12550) cells10_check cells10_length
      (append_checked (a := cells11) (b := (cells12 ++ cells13))
      (i := 12550) (j := 13545) cells11_check cells11_length
      (append_checked (a := cells12) (b := cells13)
      (i := 13545) (j := 14899) cells12_check cells12_length
      (cells13_check)))))))))))))

theorem cells_length : cells.length = 16056 := by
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
  omega

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25cFloor
