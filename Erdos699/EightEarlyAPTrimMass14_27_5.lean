module

public import Erdos699.EightEarlyAPOddMass14_27_5
public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightEarlyAPTrimGain

/-!
# Common factor for the odd forms with parameters 42, 81 and 15
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem trim14_27_5 : Trim.Bound 42 81 15 10316189450 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,20632378901,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (42*r) (81*r) (15*r))
    (S:=276) (r:=r) (L:=20632378901) Sharp.sharp Carry14_27_5.upper hr ?_
  intro q hq
  have h := Carry14_27_5.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(42+81+15))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
