module

public import Erdos699.EightOrd0162Rank25s48Weights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win5_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 123130 124720 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win5_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 124720 126311 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win5_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 126311 127901 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win5_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 127901 129492 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win5_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 129492 131082 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win5_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 131082 132673 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win5_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 132673 134264 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win5_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 134264 135854 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win5_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 135854 137445 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win5_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 137445 139035 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win5_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 139035 140626 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win5_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 140626 142217 46694655967028 39 3600000 = true := by
  decide +kernel

theorem windows5 : Covered plus4 minus4 fees4 1 1 1 0 1 1 123130 142217 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win5_0)
      (Packed.join
      (Fast6.window_sound rates4 win5_1)
      (Fast6.window_sound rates4 win5_2)))
      (Packed.join
      (Fast6.window_sound rates4 win5_3)
      (Packed.join
      (Fast6.window_sound rates4 win5_4)
      (Fast6.window_sound rates4 win5_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win5_6)
      (Packed.join
      (Fast6.window_sound rates4 win5_7)
      (Fast6.window_sound rates4 win5_8)))
      (Packed.join
      (Fast6.window_sound rates4 win5_9)
      (Packed.join
      (Fast6.window_sound rates4 win5_10)
      (Fast6.window_sound rates4 win5_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
