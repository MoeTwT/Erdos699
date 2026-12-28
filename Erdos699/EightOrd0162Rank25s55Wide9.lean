module

public import Erdos699.EightOrd0162Rank25s55Weights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s55Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate375x :
    Bands.exactRates (plus4.take 375) = true := by
  decide +kernel

private theorem minus4Rate402x :
    Bands.exactRates (minus4.take 402) = true := by
  decide +kernel

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 375 402)
      (Bands.reduced minus4 plus4 402 375) 319919816 25267154263394 1176000 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 375 402)
      (Bands.reduced minus4 plus4 402 375) fees4
      ((minus4.take 402).map Term.w).sum 60 7680 8192 9557 319919816 25267154263394 34 1176000 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 375 402)
      (Bands.reduced minus4 plus4 402 375) fees4
      ((minus4.take 402).map Term.w).sum 60 7680 9557 10922 319919816 25267154263394 34 1176000 = true := by
  decide +kernel

private theorem band9_2 :
    Fast6.band (Bands.reduced plus4 minus4 375 402)
      (Bands.reduced minus4 plus4 402 375) fees4
      ((minus4.take 402).map Term.w).sum 60 7680 10922 12288 319919816 25267154263394 34 1176000 = true := by
  decide +kernel

private theorem band9_3 :
    Fast6.band (Bands.reduced plus4 minus4 375 402)
      (Bands.reduced minus4 plus4 402 375) fees4
      ((minus4.take 402).map Term.w).sum 60 7680 12288 13653 319919816 25267154263394 34 1176000 = true := by
  decide +kernel

private theorem band9_4 :
    Fast6.band (Bands.reduced plus4 minus4 375 402)
      (Bands.reduced minus4 plus4 402 375) fees4
      ((minus4.take 402).map Term.w).sum 61 7680 13653 15018 319919816 25267154263394 35 1176000 = true := by
  decide +kernel

private theorem band9_5 :
    Fast6.band (Bands.reduced plus4 minus4 375 402)
      (Bands.reduced minus4 plus4 402 375) fees4
      ((minus4.take 402).map Term.w).sum 61 7680 15018 16384 319919816 25267154263394 35 1176000 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 62914560 125829120 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=375) (k:=402) (s:=8192) (t:=9557) (u:=7680)
      (by decide) (l:=62914560) (h:=73397760) rfl rfl plus4Rate375x minus4Rate402x
      (Fast6.endpoints reduced9 band9_0))
      (Bands.join
      (Bands.prune (j:=375) (k:=402) (s:=9557) (t:=10922) (u:=7680)
      (by decide) (l:=73397760) (h:=83880960) rfl rfl plus4Rate375x minus4Rate402x
      (Fast6.endpoints reduced9 band9_1))
      (Bands.prune (j:=375) (k:=402) (s:=10922) (t:=12288) (u:=7680)
      (by decide) (l:=83880960) (h:=94371840) rfl rfl plus4Rate375x minus4Rate402x
      (Fast6.endpoints reduced9 band9_2))))
      (Bands.join
      (Bands.prune (j:=375) (k:=402) (s:=12288) (t:=13653) (u:=7680)
      (by decide) (l:=94371840) (h:=104855040) rfl rfl plus4Rate375x minus4Rate402x
      (Fast6.endpoints reduced9 band9_3))
      (Bands.join
      (Bands.prune (j:=375) (k:=402) (s:=13653) (t:=15018) (u:=7680)
      (by decide) (l:=104855040) (h:=115338240) rfl rfl plus4Rate375x minus4Rate402x
      (Fast6.endpoints reduced9 band9_4))
      (Bands.prune (j:=375) (k:=402) (s:=15018) (t:=16384) (u:=7680)
      (by decide) (l:=115338240) (h:=125829120) rfl rfl plus4Rate375x minus4Rate402x
      (Fast6.endpoints reduced9 band9_5)))))

theorem wide9 : Bands.Band plus4 minus4 fees4 0 62914560 125829120 :=
  strip9

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s55Floor
