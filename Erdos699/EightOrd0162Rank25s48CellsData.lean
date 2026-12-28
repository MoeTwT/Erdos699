module

public import Erdos699.EightOrd0162Rank25s48CellsDataPart0
public import Erdos699.EightOrd0162Rank25s48CellsDataPart1
public import Erdos699.EightOrd0162Rank25s48CellsDataPart2
public import Erdos699.EightOrd0162Rank25s48CellsDataPart3
public import Erdos699.EightOrd0162Rank25s48CellsDataPart4
public import Erdos699.EightOrd0162Rank25s48CellsDataPart5
public import Erdos699.EightOrd0162Rank25s48CellsDataPart6
public import Erdos699.EightOrd0162Rank25s48CellsDataPart7
public import Erdos699.EightOrd0162Rank25s48CellsDataPart8
public import Erdos699.EightOrd0162Rank25s48CellsDataPart9
public import Erdos699.EightOrd0162Rank25s48CellsDataPart10
public import Erdos699.EightOrd0162Rank25s48CellsDataPart11
public import Erdos699.EightOrd0162Rank25s48CellsDataPart12
public import Erdos699.EightOrd0162Rank25s48CellsDataPart13
public import Erdos699.EightOrd0162Rank25s48CellsDataPart14
public import Erdos699.EightOrd0162Rank25s48CellsDataPart15
public import Erdos699.EightOrd0162Rank25s48CellsDataPart16
public import Erdos699.EightOrd0162Rank25s48CellsDataPart17
public import Erdos699.EightOrd0162Rank25s48CellsDataPart18

/-!
# Rank lower bounds on the initial intervals
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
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

def cells : List Cell := (cells0 ++ (cells1 ++ (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18))))))))))))))))))

theorem cells_checked : table 0 cells = true := by
  unfold cells
  exact append_checked (a := cells0) (b := (cells1 ++ (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18))))))))))))))))))
      (i := 0) (j := 2150) cells0_check cells0_length
      (append_checked (a := cells1) (b := (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18)))))))))))))))))
      (i := 2150) (j := 3556) cells1_check cells1_length
      (append_checked (a := cells2) (b := (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18))))))))))))))))
      (i := 3556) (j := 5270) cells2_check cells2_length
      (append_checked (a := cells3) (b := (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18)))))))))))))))
      (i := 5270) (j := 6660) cells3_check cells3_length
      (append_checked (a := cells4) (b := (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18))))))))))))))
      (i := 6660) (j := 8424) cells4_check cells4_length
      (append_checked (a := cells5) (b := (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18)))))))))))))
      (i := 8424) (j := 9652) cells5_check cells5_length
      (append_checked (a := cells6) (b := (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18))))))))))))
      (i := 9652) (j := 11080) cells6_check cells6_length
      (append_checked (a := cells7) (b := (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18)))))))))))
      (i := 11080) (j := 12190) cells7_check cells7_length
      (append_checked (a := cells8) (b := (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18))))))))))
      (i := 12190) (j := 13730) cells8_check cells8_length
      (append_checked (a := cells9) (b := (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18)))))))))
      (i := 13730) (j := 15129) cells9_check cells9_length
      (append_checked (a := cells10) (b := (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18))))))))
      (i := 15129) (j := 16839) cells10_check cells10_length
      (append_checked (a := cells11) (b := (cells12 ++ (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18)))))))
      (i := 16839) (j := 17835) cells11_check cells11_length
      (append_checked (a := cells12) (b := (cells13 ++ (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18))))))
      (i := 17835) (j := 19161) cells12_check cells12_length
      (append_checked (a := cells13) (b := (cells14 ++ (cells15 ++ (cells16 ++ (cells17 ++ cells18)))))
      (i := 19161) (j := 20630) cells13_check cells13_length
      (append_checked (a := cells14) (b := (cells15 ++ (cells16 ++ (cells17 ++ cells18))))
      (i := 20630) (j := 22157) cells14_check cells14_length
      (append_checked (a := cells15) (b := (cells16 ++ (cells17 ++ cells18)))
      (i := 22157) (j := 23757) cells15_check cells15_length
      (append_checked (a := cells16) (b := (cells17 ++ cells18))
      (i := 23757) (j := 25229) cells16_check cells16_length
      (append_checked (a := cells17) (b := cells18)
      (i := 25229) (j := 26942) cells17_check cells17_length
      (cells18_check))))))))))))))))))

theorem cells_length : cells.length = 27696 := by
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
  omega

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
