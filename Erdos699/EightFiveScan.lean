module

public import Erdos699.EightFiveLookup
import Mathlib.Data.List.Range

/-! # Enumerating sorted sections using the first two elementary sums -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.FiveScan

set_option Elab.async false
set_option maxHeartbeats 2000000

def test (A B C D : Roots) : Bool :=
  D.pair + 2*B.pair != A.pair + 2*C.pair ||
  let n := A.count+B.count+C.count+D.count
  n < 14 || 16 < n || (!passes A B C D 0 && !passes A B C D 1)

def scan (A : Roots) : Bool :=
  (rows 4).all fun B =>
  (sixth (3*B.total-2*A.total)).all fun C =>
  (seventh (500*(4*B.total-3*A.total)+(A.pair+2*C.pair-2*B.pair))).all fun D =>
    test A B C D

theorem apply_scan {A B C D : Roots} {u : ℕ} (h : scan A = true)
    (hb : B.sorted 4) (hc : C.sorted 6) (hd : D.sorted 7) (hu : u ≤ 1)
    (hlo : 14 ≤ A.count+B.count+C.count+D.count)
    (hhi : A.count+B.count+C.count+D.count ≤ 16)
    (h6 : C.total+2*A.total = 3*B.total) (h7 : D.total+3*A.total = 4*B.total)
    (hp : D.pair+2*B.pair = A.pair+2*C.pair) : passes A B C D u = false := by
  have hC : C ∈ sixth (3*B.total-2*A.total) :=
    by rw [show 3*B.total-2*A.total = C.total by omega]; exact mem_sixth hc
  have hD : D ∈ seventh (500*(4*B.total-3*A.total)+(A.pair+2*C.pair-2*B.pair)) :=
    by rw [show 4*B.total-3*A.total = D.total by omega, show A.pair+2*C.pair-2*B.pair = D.pair by omega]; exact mem_seventh hd
  have hh : test A B C D = true := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h _ (mem_rows hb)) _ hC) _ hD
  simp [test,hp,not_lt.mpr hlo,not_lt.mpr hhi] at hh
  rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl
  · exact hh.1
  · exact hh.2

end Erdos699.Peaks.Eight.Quint.FiveScan
