module

public import Erdos699.EightEarlyAPOddMass17_34_1
public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightEarlyAPTrimGain

/-!
# Common factor for the odd forms with parameters 51, 102 and 3
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem trim17_34_1 : Trim.Bound 51 102 3 83335622 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,166671245,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (51*r) (102*r) (3*r))
    (S:=312) (r:=r) (L:=166671245) Sharp.sharp Carry17_34_1.upper hr ?_
  intro q hq
  have h := Carry17_34_1.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(51+102+3))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
