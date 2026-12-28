module

public import Erdos699.EightOrd0162Rank23s42CellsDataPart0
public import Erdos699.EightOrd0162Rank23s42CellsDataPart1
public import Erdos699.EightOrd0162Rank23s42CellsDataPart2
public import Erdos699.EightOrd0162Rank23s42CellsDataPart3
public import Erdos699.EightOrd0162Rank23s42CellsDataPart4
public import Erdos699.EightOrd0162Rank23s42CellsDataPart5
public import Erdos699.EightOrd0162Rank23s42CellsDataPart6
public import Erdos699.EightOrd0162Rank23s42CellsDataPart7
public import Erdos699.EightOrd0162Rank23s42CellsDataPart8

/-!
# Rank lower bounds on the initial intervals
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s42Floor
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

def cells : List Cell := (cells0 ++ (cells1 ++ (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ cells8))))))))

theorem cells_checked : table 0 cells = true := by
  unfold cells
  exact append_checked (a := cells0) (b := (cells1 ++ (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ cells8))))))))
      (i := 0) (j := 1675) cells0_check cells0_length
      (append_checked (a := cells1) (b := (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ cells8)))))))
      (i := 1675) (j := 3329) cells1_check cells1_length
      (append_checked (a := cells2) (b := (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ cells8))))))
      (i := 3329) (j := 4653) cells2_check cells2_length
      (append_checked (a := cells3) (b := (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ cells8)))))
      (i := 4653) (j := 6141) cells3_check cells3_length
      (append_checked (a := cells4) (b := (cells5 ++ (cells6 ++ (cells7 ++ cells8))))
      (i := 6141) (j := 7316) cells4_check cells4_length
      (append_checked (a := cells5) (b := (cells6 ++ (cells7 ++ cells8)))
      (i := 7316) (j := 8819) cells5_check cells5_length
      (append_checked (a := cells6) (b := (cells7 ++ cells8))
      (i := 8819) (j := 10429) cells6_check cells6_length
      (append_checked (a := cells7) (b := cells8)
      (i := 10429) (j := 12131) cells7_check cells7_length
      (cells8_check))))))))

theorem cells_length : cells.length = 12537 := by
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
  omega

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s42Floor
