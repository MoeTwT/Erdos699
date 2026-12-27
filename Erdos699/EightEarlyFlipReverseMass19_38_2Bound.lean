module

public import Erdos699.EightEarlyFlipReverseMass19_38_2
public import Erdos699.EightEarlyFlipReverseShift

/-!
# Common factor for the odd forms with parameters 57, 114 and 6
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval.Reverse
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem bound19_38_2 : Bound 57 114 6 18842 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,37685,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=reverse (57*r) (114*r) (6*r))
    (S:=354) (r:=r) (L:=37685) Sharp.sharp Carry19_38_2.upper hr ?_
  intro q hq
  have h := Carry19_38_2.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(57+114+6))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval.Reverse
