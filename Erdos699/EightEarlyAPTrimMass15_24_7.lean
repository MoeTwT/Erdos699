module

public import Erdos699.EightEarlyAPOddMass15_24_7
public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightEarlyAPTrimGain

/-!
# Common factor for the odd forms with parameters 45, 72 and 21
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem trim15_24_7 : Trim.Bound 45 72 21 4787438153886 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,9574876307772,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (45*r) (72*r) (21*r))
    (S:=276) (r:=r) (L:=9574876307772) Sharp.sharp Carry15_24_7.upper hr ?_
  intro q hq
  have h := Carry15_24_7.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(45+72+21))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
