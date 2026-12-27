module

public import Erdos699.EightEarlyAPOddMass2_3_1
public import Erdos699.EightEarlyAPOddShift

/-!
# Common factor for the odd forms with parameters 56, 84 and 28
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem bound2_3_1 : Shift.Bound 56 84 28 323619809992249702 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,3236198099922497024,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (56*r) (84*r) (28*r))
    (S:=336) (r:=r) (L:=3236198099922497024) Sharp.sharp Carry2_3_1.upper hr ?_
  intro q hq
  have h := Carry2_3_1.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(56+84+28))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
