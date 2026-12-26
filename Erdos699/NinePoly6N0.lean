module

public import Erdos699.NineJet

/-!
# A positive degree-6 certificate for column nine

The row and axis multiplicities use Plasma's interpolation method.
The entry in row i and column j is the coefficient of (x−8)^i (y−x)^j.
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.P6N0
open Finset Slots Interpolation

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1000000

def m (r : ℕ) : ℕ :=
  [14,2,2,2,2,2,1,1,1].getD r 0

def axis (r : ℕ) : ℕ :=
  [5,1,1,0,0,0,0,0,0].getD r 0

noncomputable def data : List (List ℕ) := [
  [
    1966080,
    933888,
    217216,
    45520,
    321610,
    69372,
    5994],
  [
    1867776,
    724992,
    164768,
    34626,
    141151,
    13923],
  [
    724992,
    221184,
    51234,
    7713,
    14167],
  [
    147456,
    33216,
    6782,
    512],
  [
    16608,
    2460,
    316],
  [
    984,
    72],
  [
    24]]

private theorem row0 : row data 46 m axis 0 = true := by decide +kernel
private theorem row1 : row data 46 m axis 1 = true := by decide +kernel
private theorem row2 : row data 46 m axis 2 = true := by decide +kernel
private theorem row3 : row data 46 m axis 3 = true := by decide +kernel
private theorem row4 : row data 46 m axis 4 = true := by decide +kernel
private theorem row5 : row data 46 m axis 5 = true := by decide +kernel
private theorem row6 : row data 46 m axis 6 = true := by decide +kernel
private theorem row7 : row data 46 m axis 7 = true := by decide +kernel
private theorem row8 : row data 46 m axis 8 = true := by decide +kernel

private theorem all_rows (s : ℕ) (hs : s < 9) : row data 46 m axis s = true := by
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

theorem bound {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 9 ≤ q ∧ q ∣ Nat.gcd (n.choose 9) (n.choose j)) :
    n^7 ≤ 2^313 * ∏ p ∈ indices 9, top n 9 p ^ m (pos p) :=
  certificate (L:=data) (D:=6) (B:=23) (M:=27) (A:=7) (h:=46) (axis:=axis)
    hij hj ht hd hbad (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) all_rows

end Erdos699.Peaks.Nine.P6N0
