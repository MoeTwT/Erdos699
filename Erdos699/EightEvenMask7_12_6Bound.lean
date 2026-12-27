module

public import Erdos699.EightEvenMask7_12_6
public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightEarlyAPTrimGain

/-!
# Common factor for the scaled forms with parameters 49, 84 and 42
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem evenBound7_12_6 : Trim.Bound 49 84 42 5665485780828442 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,11330971561656884,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (49*r) (84*r) (42*r))
    (S:=350) (r:=r) (L:=11330971561656884) Sharp.sharp EvenCarry7_12_6.upper hr ?_
  intro q hq
  have h := EvenCarry7_12_6.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(49+84+42))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
