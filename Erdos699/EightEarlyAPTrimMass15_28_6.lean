module

public import Erdos699.EightEarlyAPOddMass15_28_6
public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightEarlyAPTrimGain

/-!
# Common factor for the odd forms with parameters 45, 84 and 18
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem trim15_28_6 : Trim.Bound 45 84 18 146594777648 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,293189555297,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (45*r) (84*r) (18*r))
    (S:=294) (r:=r) (L:=293189555297) Sharp.sharp Carry15_28_6.upper hr ?_
  intro q hq
  have h := Carry15_28_6.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(45+84+18))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
