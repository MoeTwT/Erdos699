module

public import Erdos699.Eight025Quartic
import Mathlib.Tactic.Ring

/-!
# Cancelling higher degrees in the four-row interpolation

The weighted sum cancels every term of total degree above four except
one multiple of X³Y². Its coefficient is a gamma − b alpha + c beta.
Both prescribed coefficient triples make this expression zero.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Cubic025

set_option Elab.async false
set_option maxHeartbeats 9000000

def shifted (A : Tri) (a b c i : ℤ) : ℤ := a*A.total+b+(i-3)*c
def sqPart (A : Tri) (a b c i : ℤ) : ℤ := a*diff A - (b+(i-3)*c)*A.total
def lowPart (A : Tri) (a b c i Y : ℤ) : ℤ :=
  (shifted A a b c i * pair A - a*triple A)*Y - shifted A a b c i * triple A
def node (p q r X : ℤ) : ℤ := (X-p)*(X-q)*(X-r)
def remPart (A : Tri) (i p q r a b c X Y : ℤ) : ℤ :=
  (node p q r X-X^3)*sqPart A a b c i*Y^2 + node p q r X*lowPart A a b c i Y

private theorem expand_L (A : Tri) (a b c i Y : ℤ) :
    L A a b c i Y = (a*Y+b+(i-3)*c)*Y^3 + sqPart A a b c i*Y^2 + lowPart A a b c i Y := by
  have h : A.P Y = Y^3 - A.total*Y^2 + pair A*Y - triple A := by
    unfold Tri.P Tri.total pair triple
    ring
  unfold L
  rw [h]
  unfold lowPart shifted sqPart diff
  ring

private theorem decomp (A : Tri) (i p q r a b c X Y : ℤ) :
    node p q r X*L A a b c i Y =
      node p q r X*(a*Y+b+(i-3)*c)*Y^3 + X^3*sqPart A a b c i*Y^2 +
      remPart A i p q r a b c X Y := by
  rw [expand_L]
  unfold remPart
  ring

theorem cancel_raw (A B C D : Tri) (a b c X Y : ℤ)
    (h : a*gamma A B C D-b*alpha A B C D+c*beta B C D = 0) :
    raw A B C D a b c X Y = 12*(a*Y+b+(X-3)*c)*Y^3 -
      remPart A 3 4 6 7 a b c X Y + 2*remPart B 4 3 6 7 a b c X Y -
      2*remPart C 6 3 4 7 a b c X Y + remPart D 7 3 4 6 a b c X Y := by
  have hz : -sqPart A a b c 3 + 2*sqPart B a b c 4 -
      2*sqPart C a b c 6 + sqPart D a b c 7 = 0 := by
    rw [← h]
    unfold sqPart gamma alpha beta
    ring
  have h0 : raw A B C D a b c X Y =
      -(node 4 6 7 X*L A a b c 3 Y) + 2*(node 3 6 7 X*L B a b c 4 Y) -
      2*(node 3 4 7 X*L C a b c 6 Y) + node 3 4 6 X*L D a b c 7 Y := by
    unfold raw node
    ring
  rw [h0,decomp,decomp,decomp,decomp]
  have hd : sqPart D a b c 7 = sqPart A a b c 3 - 2*sqPart B a b c 4 +
      2*sqPart C a b c 6 := by omega
  rw [hd]
  unfold node
  ring

end Erdos699.Peaks.Eight.Quartic025
