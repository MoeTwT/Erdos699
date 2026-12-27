module

public import Erdos699.EightEarlyAPOddMass4_5_3
public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightEarlyAPTrimGain

/-!
# Common factor for the scaled forms with parameters 48, 60 and 36
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem evenBound4_5_3 : Trim.Bound 48 60 36 551607023135 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,1103214046270,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (48*r) (60*r) (36*r))
    (S:=288) (r:=r) (L:=1103214046270) Sharp.sharp Carry4_5_3.upper hr ?_
  intro q hq
  have h := Carry4_5_3.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(48+60+36))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
