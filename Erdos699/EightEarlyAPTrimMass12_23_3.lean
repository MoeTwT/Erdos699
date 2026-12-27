module

public import Erdos699.EightEarlyAPOddMass12_23_3
public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightEarlyAPTrimGain

/-!
# Common factor for the odd forms with parameters 48, 92 and 12
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem trim12_23_3 : Trim.Bound 48 92 12 131681853686 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,263363707372,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (48*r) (92*r) (12*r))
    (S:=304) (r:=r) (L:=263363707372) Sharp.sharp Carry12_23_3.upper hr ?_
  intro q hq
  have h := Carry12_23_3.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(48+92+12))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
