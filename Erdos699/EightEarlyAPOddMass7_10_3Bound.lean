module

public import Erdos699.EightEarlyAPOddMass7_10_3
public import Erdos699.EightEarlyAPOddShift

/-!
# Common factor for the odd forms with parameters 56, 80 and 24
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem bound7_10_3 : Shift.Bound 56 80 24 159721337426139 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,1597213374261394,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (56*r) (80*r) (24*r))
    (S:=320) (r:=r) (L:=1597213374261394) Sharp.sharp Carry7_10_3.upper hr ?_
  intro q hq
  have h := Carry7_10_3.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(56+80+24))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
