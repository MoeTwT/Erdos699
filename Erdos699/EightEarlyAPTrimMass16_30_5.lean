module

public import Erdos699.EightEarlyAPOddMass16_30_5
public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightEarlyAPTrimGain

/-!
# Common factor for the odd forms with parameters 48, 90 and 15
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem trim16_30_5 : Trim.Bound 48 90 15 412934819569 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,825869639139,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (48*r) (90*r) (15*r))
    (S:=306) (r:=r) (L:=825869639139) Sharp.sharp Carry16_30_5.upper hr ?_
  intro q hq
  have h := Carry16_30_5.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(48+90+15))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
