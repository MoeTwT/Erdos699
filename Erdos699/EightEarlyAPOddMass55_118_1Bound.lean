module

public import Erdos699.EightEarlyAPOddMass55_118_1
public import Erdos699.EightEarlyAPOddShift

/-!
# Common factor for the odd forms with parameters 55, 118 and 1
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem bound55_118_1 : Shift.Bound 55 118 1 13957 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,139577,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (55*r) (118*r) (1*r))
    (S:=348) (r:=r) (L:=139577) Sharp.sharp Carry55_118_1.upper hr ?_
  intro q hq
  have h := Carry55_118_1.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(55+118+1))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
