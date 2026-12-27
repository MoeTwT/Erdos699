module

public import Erdos699.EightEarlyAPOddMass14_27_3
public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightEarlyAPTrimGain

/-!
# Common factor for the odd forms with parameters 56, 108 and 12
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem trim14_27_3 : Trim.Bound 56 108 12 546849608455 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,1093699216910,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (56*r) (108*r) (12*r))
    (S:=352) (r:=r) (L:=1093699216910) Sharp.sharp Carry14_27_3.upper hr ?_
  intro q hq
  have h := Carry14_27_3.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(56+108+12))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
