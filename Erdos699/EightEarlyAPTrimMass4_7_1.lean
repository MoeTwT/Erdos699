module

public import Erdos699.EightEarlyAPOddMass4_7_1
public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightEarlyAPTrimGain

/-!
# Common factor for the odd forms with parameters 56, 98 and 14
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem trim4_7_1 : Trim.Bound 56 98 14 7007479471629 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,14014958943259,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (56*r) (98*r) (14*r))
    (S:=336) (r:=r) (L:=14014958943259) Sharp.sharp Carry4_7_1.upper hr ?_
  intro q hq
  have h := Carry4_7_1.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(56+98+14))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
