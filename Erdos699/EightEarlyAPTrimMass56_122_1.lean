module

public import Erdos699.EightEarlyAPOddMass56_122_1
public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightEarlyAPTrimGain

/-!
# Common factor for the odd forms with parameters 56, 122 and 1
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem trim56_122_1 : Trim.Bound 56 122 1 72516 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,145032,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (56*r) (122*r) (1*r))
    (S:=358) (r:=r) (L:=145032) Sharp.sharp Carry56_122_1.upper hr ?_
  intro q hq
  have h := Carry56_122_1.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(56+122+1))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
