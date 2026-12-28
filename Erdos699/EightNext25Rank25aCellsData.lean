module

public import Erdos699.EightNext25Rank25aCellsDataPart0
public import Erdos699.EightNext25Rank25aCellsDataPart1
public import Erdos699.EightNext25Rank25aCellsDataPart2
public import Erdos699.EightNext25Rank25aCellsDataPart3
public import Erdos699.EightNext25Rank25aCellsDataPart4
public import Erdos699.EightNext25Rank25aCellsDataPart5
public import Erdos699.EightNext25Rank25aCellsDataPart6
public import Erdos699.EightNext25Rank25aCellsDataPart7
public import Erdos699.EightNext25Rank25aCellsDataPart8
public import Erdos699.EightNext25Rank25aCellsDataPart9
public import Erdos699.EightNext25Rank25aCellsDataPart10
public import Erdos699.EightNext25Rank25aCellsDataPart11
public import Erdos699.EightNext25Rank25aCellsDataPart12
public import Erdos699.EightNext25Rank25aCellsDataPart13
public import Erdos699.EightNext25Rank25aCellsDataPart14
public import Erdos699.EightNext25Rank25aCellsDataPart15

/-!
# Rank lower bounds on the initial intervals
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25aFloor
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
      (i := 0) (j := 1536) cells0_check cells0_length
      (append_checked (a := cells1) (b := (cells2 ++ (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15))))))))))))))
      (i := 1536) (j := 2774) cells1_check cells1_length
      (append_checked (a := cells2) (b := (cells3 ++ (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15)))))))))))))
      (i := 2774) (j := 3794) cells2_check cells2_length
      (append_checked (a := cells3) (b := (cells4 ++ (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15))))))))))))
      (i := 3794) (j := 5007) cells3_check cells3_length
      (append_checked (a := cells4) (b := (cells5 ++ (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15)))))))))))
      (i := 5007) (j := 5933) cells4_check cells4_length
      (append_checked (a := cells5) (b := (cells6 ++ (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15))))))))))
      (i := 5933) (j := 7201) cells5_check cells5_length
      (append_checked (a := cells6) (b := (cells7 ++ (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15)))))))))
      (i := 7201) (j := 8121) cells6_check cells6_length
      (append_checked (a := cells7) (b := (cells8 ++ (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15))))))))
      (i := 8121) (j := 9303) cells7_check cells7_length
      (append_checked (a := cells8) (b := (cells9 ++ (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15)))))))
      (i := 9303) (j := 10461) cells8_check cells8_length
      (append_checked (a := cells9) (b := (cells10 ++ (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15))))))
      (i := 10461) (j := 11505) cells9_check cells9_length
      (append_checked (a := cells10) (b := (cells11 ++ (cells12 ++ (cells13 ++ (cells14 ++ cells15)))))
      (i := 11505) (j := 12801) cells10_check cells10_length
      (append_checked (a := cells11) (b := (cells12 ++ (cells13 ++ (cells14 ++ cells15))))
      (i := 12801) (j := 13807) cells11_check cells11_length
      (append_checked (a := cells12) (b := (cells13 ++ (cells14 ++ cells15)))
      (i := 13807) (j := 15040) cells12_check cells12_length
      (append_checked (a := cells13) (b := (cells14 ++ cells15))
      (i := 15040) (j := 16242) cells13_check cells13_length
      (append_checked (a := cells14) (b := cells15)
      (i := 16242) (j := 17460) cells14_check cells14_length
      (cells15_check)))))))))))))))

theorem cells_length : cells.length = 18943 := by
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

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25aFloor
