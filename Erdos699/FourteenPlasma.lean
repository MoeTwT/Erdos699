module

public import Erdos699.FourteenData
public import Erdos699.FourteenJet

/-!
# A positive degree-72 certificate for column fourteen

The row multiplicities and coordinate lines are chosen by integer search
using the interpolation method of Plasma's index-fourteen proof.
The residual polynomial in j−8 and n−2j has nonnegative coefficients
and a positive constant term, so it never vanishes in the admissible range.
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Plasma
open Erdos699.Seven.Jet Interpolation Finset Slots

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 1000000

def m (r : ℕ) : ℕ :=
  [74,72,68,66,61,58,58,52,46,42,38,34,31,28].getD r 0

def axis (r : ℕ) : ℕ :=
  [36,32,29,25,21,16,11,5].getD r 0

private def order (s t : ℕ) := m (s+t) - (axis s + axis t)

private noncomputable def test (s t : ℕ) : Bool :=
  decide (order s t = 0) || decide (packed data 978 (order s t) s t = 0)

private noncomputable def row (s : ℕ) : Bool := (List.range (14-s)).all (test s)

private theorem row0 : row 0 = true := by decide +kernel
private theorem row1 : row 1 = true := by decide +kernel
private theorem row2 : row 2 = true := by decide +kernel
private theorem row3 : row 3 = true := by decide +kernel
private theorem row4 : row 4 = true := by decide +kernel
private theorem row5 : row 5 = true := by decide +kernel
private theorem row6 : row 6 = true := by decide +kernel
private theorem row7 : row 7 = true := by decide +kernel
private theorem row8 : row 8 = true := by decide +kernel
private theorem row9 : row 9 = true := by decide +kernel
private theorem row10 : row 10 = true := by decide +kernel
private theorem row11 : row 11 = true := by decide +kernel
private theorem row12 : row 12 = true := by decide +kernel
private theorem row13 : row 13 = true := by decide +kernel

private theorem all_rows (s : ℕ) (hs : s < 14) : row s = true := by
  interval_cases s
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13

private theorem jets (s t : ℕ) (hst : s+t < 14) :
    Valid (Pack.terms data) s t (m (s+t) - (axis s + axis t)) := by
  have hr := all_rows s (by omega)
  simp only [row, List.all_eq_true, List.mem_range] at hr
  have hp := hr t (by omega)
  simp only [test, Bool.or_eq_true, decide_eq_true_eq] at hp
  change Valid (Pack.terms data) s t (order s t)
  rcases hp with h | h
  · rw [h]
    exact valid_zero _ _ _
  have hb : weight (Pack.terms data) * 14^72 < 2^978 :=
    (Nat.mul_le_mul_right _ wt).trans_lt (by decide +kernel)
  exact valid_of_packed deg hb hst (by decide) h

theorem bound_exact {n j : ℕ} (hij : 14 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 14) (hd : ∀ p, top n 14 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 14 ≤ q ∧ q ∣ Nat.gcd (n.choose 14) (n.choose j)) :
    n^306 ≤ 720720^728 * 2^703 * ∏ p ∈ indices 14, top n 14 p ^ m (pos p) :=
  interpolated (A:=175) (m:=m) (axis:=axis) hij hj ht hd hbad
    (by decide +kernel) (by decide +kernel) (by decide) deg wt Plasma.pos jets

theorem bound {n j : ℕ} (hij : 14 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 14) (hd : ∀ p, top n 14 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 14 ≤ q ∧ q ∣ Nat.gcd (n.choose 14) (n.choose j)) :
    n^306 ≤ 2^14870 * ∏ p ∈ indices 14, top n 14 p ^ m (pos p) :=
  (bound_exact hij hj ht hd hbad).trans (Nat.mul_le_mul_right _ (by decide +kernel))

end Erdos699.Peaks.Fourteen.Plasma
