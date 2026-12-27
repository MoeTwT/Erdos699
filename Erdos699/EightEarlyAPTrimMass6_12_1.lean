module

public import Erdos699.EightEarlyAPOddMass6_12_1
public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightEarlyAPTrimGain

/-!
# Common factor for the odd forms with parameters 54, 108 and 9
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem trim6_12_1 : Trim.Bound 54 108 9 454004171805 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,908008343611,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (54*r) (108*r) (9*r))
    (S:=342) (r:=r) (L:=908008343611) Sharp.sharp Carry6_12_1.upper hr ?_
  intro q hq
  have h := Carry6_12_1.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(54+108+9))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
