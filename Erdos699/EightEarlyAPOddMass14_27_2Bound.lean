module

public import Erdos699.EightEarlyAPOddMass14_27_2
public import Erdos699.EightEarlyAPOddShift

/-!
# Common factor for the odd forms with parameters 56, 108 and 8
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem bound14_27_2 : Shift.Bound 56 108 8 3712657720 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,37126577203,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (56*r) (108*r) (8*r))
    (S:=344) (r:=r) (L:=37126577203) Sharp.sharp Carry14_27_2.upper hr ?_
  intro q hq
  have h := Carry14_27_2.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(56+108+8))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
