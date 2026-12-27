module

public import Erdos699.EightEarlyAPOddMass9_18_1
public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightEarlyAPTrimGain

/-!
# Common factor for the odd forms with parameters 54, 108 and 6
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem trim9_18_1 : Trim.Bound 54 108 6 13771643648 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,27543287297,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (54*r) (108*r) (6*r))
    (S:=336) (r:=r) (L:=27543287297) Sharp.sharp Carry9_18_1.upper hr ?_
  intro q hq
  have h := Carry9_18_1.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(54+108+6))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
