module

public import Erdos699.EightEarlyAPOddMass6_11_2
public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightEarlyAPTrimGain

/-!
# Common factor for the odd forms with parameters 54, 99 and 18
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem trim6_11_2 : Trim.Bound 54 99 18 1329478515833 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,2658957031667,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (54*r) (99*r) (18*r))
    (S:=342) (r:=r) (L:=2658957031667) Sharp.sharp Carry6_11_2.upper hr ?_
  intro q hq
  have h := Carry6_11_2.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(54+99+18))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
