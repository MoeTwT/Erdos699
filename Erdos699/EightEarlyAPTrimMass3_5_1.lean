module

public import Erdos699.EightEarlyAPOddMass3_5_1
public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightEarlyAPTrimGain

/-!
# Common factor for the odd forms with parameters 54, 90 and 18
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem trim3_5_1 : Trim.Bound 54 90 18 1067813292151 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,2135626584303,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (54*r) (90*r) (18*r))
    (S:=324) (r:=r) (L:=2135626584303) Sharp.sharp Carry3_5_1.upper hr ?_
  intro q hq
  have h := Carry3_5_1.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(54+90+18))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
