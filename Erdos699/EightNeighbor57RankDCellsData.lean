module

public import Erdos699.EightNeighbor57RankDCellsDataPart0
public import Erdos699.EightNeighbor57RankDCellsDataPart1
public import Erdos699.EightNeighbor57RankDCellsDataPart2
public import Erdos699.EightNeighbor57RankDCellsDataPart3

/-!
# Rank lower bounds on the initial intervals
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Neighbor57RankDFloor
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

def cells : List Cell := (cells0 ++ (cells1 ++ (cells2 ++ cells3)))

theorem cells_checked : table 0 cells = true := by
  unfold cells
  exact append_checked (a := cells0) (b := (cells1 ++ (cells2 ++ cells3)))
      (i := 0) (j := 2174) cells0_check cells0_length
      (append_checked (a := cells1) (b := (cells2 ++ cells3))
      (i := 2174) (j := 4174) cells1_check cells1_length
      (append_checked (a := cells2) (b := cells3)
      (i := 4174) (j := 6227) cells2_check cells2_length
      (cells3_check)))

theorem cells_length : cells.length = 7668 := by
  unfold cells
  simp only [List.length_append]
  have h0 := cells0_length
  have h1 := cells1_length
  have h2 := cells2_length
  have h3 := cells3_length
  omega

end Erdos699.Peaks.Eight.FourPoint.Neighbor57RankDFloor
