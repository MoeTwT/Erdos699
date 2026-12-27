module

public import Erdos699.EightEarlyFlipReverseMass17_37_3
public import Erdos699.EightEarlyFlipReverseShift

/-!
# Common factor for the odd forms with parameters 51, 111 and 9
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval.Reverse
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem bound17_37_3 : Bound 51 111 9 221 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,443,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=reverse (51*r) (111*r) (9*r))
    (S:=342) (r:=r) (L:=443) Sharp.sharp Carry17_37_3.upper hr ?_
  intro q hq
  have h := Carry17_37_3.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(51+111+9))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval.Reverse
