module

public import Erdos699.EightEarlyAPOddMass13_25_5
public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightEarlyAPTrimGain

/-!
# Common factor for the odd forms with parameters 52, 100 and 20
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Analytic
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem trim13_25_5 : Trim.Bound 52 100 20 4814840334783 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,9629680669567,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (52*r) (100*r) (20*r))
    (S:=344) (r:=r) (L:=9629680669567) Sharp.sharp Carry13_25_5.upper hr ?_
  intro q hq
  have h := Carry13_25_5.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(52+100+20))] at h
  exact h

end Erdos699.Peaks.Eight.AP.Interval
