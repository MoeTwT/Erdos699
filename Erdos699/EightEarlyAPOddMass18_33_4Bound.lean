module

public import Erdos699.EightEarlyAPOddMass18_33_4
public import Erdos699.EightEarlyAPOddShift

/-!
# Common factor for the odd forms with parameters 54, 99 and 12
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem bound18_33_4 : Shift.Bound 54 99 12 48017234733 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,480172347330,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (54*r) (99*r) (12*r))
    (S:=330) (r:=r) (L:=480172347330) Sharp.sharp Carry18_33_4.upper hr ?_
  intro q hq
  have h := Carry18_33_4.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(54+99+12))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
