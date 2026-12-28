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

private theorem win0_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 27696 29286 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem win0_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 29286 30877 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem win0_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 30877 32467 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem win0_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 32467 34058 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem win0_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 34058 35648 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem win0_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 35648 37239 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem win0_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 37239 38829 46694655967028 38 3600000 = true := by
  decide +kernel

private theorem win0_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 38829 40420 46694655967028 38 3600000 = true := by
  decide +kernel

private theorem win0_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 40420 42010 46694655967028 38 3600000 = true := by
  decide +kernel

private theorem win0_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 42010 43601 46694655967028 38 3600000 = true := by
  decide +kernel

private theorem win0_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 43601 45191 46694655967028 38 3600000 = true := by
  decide +kernel

private theorem win0_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 45191 46782 46694655967028 38 3600000 = true := by
  decide +kernel

theorem windows0 : Covered plus4 minus4 fees4 1 1 1 0 1 1 27696 46782 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win0_0)
      (Packed.join
      (Fast6.window_sound rates4 win0_1)
      (Fast6.window_sound rates4 win0_2)))
      (Packed.join
      (Fast6.window_sound rates4 win0_3)
      (Packed.join
      (Fast6.window_sound rates4 win0_4)
      (Fast6.window_sound rates4 win0_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win0_6)
      (Packed.join
      (Fast6.window_sound rates4 win0_7)
      (Fast6.window_sound rates4 win0_8)))
      (Packed.join
      (Fast6.window_sound rates4 win0_9)
      (Packed.join
      (Fast6.window_sound rates4 win0_10)
      (Fast6.window_sound rates4 win0_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
