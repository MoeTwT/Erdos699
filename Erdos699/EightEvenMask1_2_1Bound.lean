module

public import Erdos699.EightEvenMask1_2_1
public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightEarlyAPTrimGain

/-!
# Common factor for the scaled forms with parameters 45, 90 and 45
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem evenBound1_2_1 : Trim.Bound 45 90 45 320615404876656832 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,641230809753313664,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (45*r) (90*r) (45*r))
    (S:=360) (r:=r) (L:=641230809753313664) Sharp.sharp EvenCarry1_2_1.upper hr ?_
  intro q hq
  have h := EvenCarry1_2_1.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(45+90+45))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
