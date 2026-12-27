module

public import Erdos699.EightEarlyAPOddMass8_15_2
public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightEarlyAPTrimGain

/-!
# Common factor for the odd forms with parameters 56, 105 and 14
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem trim8_15_2 : Trim.Bound 56 105 14 8257420243925 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,16514840487850,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (56*r) (105*r) (14*r))
    (S:=350) (r:=r) (L:=16514840487850) Sharp.sharp Carry8_15_2.upper hr ?_
  intro q hq
  have h := Carry8_15_2.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(56+105+14))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
