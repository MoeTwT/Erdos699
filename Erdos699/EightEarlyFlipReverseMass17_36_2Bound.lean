module

public import Erdos699.EightEarlyFlipReverseMass17_36_2
public import Erdos699.EightEarlyFlipReverseShift

/-!
# Common factor for the odd forms with parameters 51, 108 and 6
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval.Reverse
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem bound17_36_2 : Bound 51 108 6 392 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,785,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=reverse (51*r) (108*r) (6*r))
    (S:=330) (r:=r) (L:=785) Sharp.sharp Carry17_36_2.upper hr ?_
  intro q hq
  have h := Carry17_36_2.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(51+108+6))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval.Reverse
