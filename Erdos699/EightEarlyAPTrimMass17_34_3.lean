module

public import Erdos699.EightEarlyAPOddMass17_34_3
public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightEarlyAPTrimGain

/-!
# Common factor for the odd forms with parameters 51, 102 and 9
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem trim17_34_3 : Trim.Bound 51 102 9 83265455555 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,166530911111,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (51*r) (102*r) (9*r))
    (S:=324) (r:=r) (L:=166530911111) Sharp.sharp Carry17_34_3.upper hr ?_
  intro q hq
  have h := Carry17_34_3.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(51+102+9))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
