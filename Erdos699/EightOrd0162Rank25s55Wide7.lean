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

private theorem plus4Rate40x :
    Bands.exactRates (plus4.take 40) = true := by
  decide +kernel

private theorem minus4Rate56x :
    Bands.exactRates (minus4.take 56) = true := by
  decide +kernel

private theorem reduced7 :
    Fast6.ready (Bands.reduced plus4 minus4 40 56)
      (Bands.reduced minus4 plus4 56 40) 561427186 26178855528527 1176000 = true := by
  decide +kernel

private theorem band7_0 :
    Fast6.band (Bands.reduced plus4 minus4 40 56)
      (Bands.reduced minus4 plus4 56 40) fees4
      ((minus4.take 56).map Term.w).sum 58 1920 8192 9557 561427186 26178855528527 34 1176000 = true := by
  decide +kernel

private theorem band7_1 :
    Fast6.band (Bands.reduced plus4 minus4 40 56)
      (Bands.reduced minus4 plus4 56 40) fees4
      ((minus4.take 56).map Term.w).sum 58 1920 9557 10922 561427186 26178855528527 34 1176000 = true := by
  decide +kernel

private theorem band7_2 :
    Fast6.band (Bands.reduced plus4 minus4 40 56)
      (Bands.reduced minus4 plus4 56 40) fees4
      ((minus4.take 56).map Term.w).sum 58 1920 10922 12288 561427186 26178855528527 34 1176000 = true := by
  decide +kernel

private theorem band7_3 :
    Fast6.band (Bands.reduced plus4 minus4 40 56)
      (Bands.reduced minus4 plus4 56 40) fees4
      ((minus4.take 56).map Term.w).sum 58 1920 12288 13653 561427186 26178855528527 34 1176000 = true := by
  decide +kernel

private theorem band7_4 :
    Fast6.band (Bands.reduced plus4 minus4 40 56)
      (Bands.reduced minus4 plus4 56 40) fees4
      ((minus4.take 56).map Term.w).sum 59 1920 13653 15018 561427186 26178855528527 35 1176000 = true := by
  decide +kernel

private theorem band7_5 :
    Fast6.band (Bands.reduced plus4 minus4 40 56)
      (Bands.reduced minus4 plus4 56 40) fees4
      ((minus4.take 56).map Term.w).sum 59 1920 15018 16384 561427186 26178855528527 35 1176000 = true := by
  decide +kernel

private theorem strip7 : Bands.Band plus4 minus4 fees4 0 15728640 31457280 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=40) (k:=56) (s:=8192) (t:=9557) (u:=1920)
      (by decide) (l:=15728640) (h:=18349440) rfl rfl plus4Rate40x minus4Rate56x
      (Fast6.endpoints reduced7 band7_0))
      (Bands.join
      (Bands.prune (j:=40) (k:=56) (s:=9557) (t:=10922) (u:=1920)
      (by decide) (l:=18349440) (h:=20970240) rfl rfl plus4Rate40x minus4Rate56x
      (Fast6.endpoints reduced7 band7_1))
      (Bands.prune (j:=40) (k:=56) (s:=10922) (t:=12288) (u:=1920)
      (by decide) (l:=20970240) (h:=23592960) rfl rfl plus4Rate40x minus4Rate56x
      (Fast6.endpoints reduced7 band7_2))))
      (Bands.join
      (Bands.prune (j:=40) (k:=56) (s:=12288) (t:=13653) (u:=1920)
      (by decide) (l:=23592960) (h:=26213760) rfl rfl plus4Rate40x minus4Rate56x
      (Fast6.endpoints reduced7 band7_3))
      (Bands.join
      (Bands.prune (j:=40) (k:=56) (s:=13653) (t:=15018) (u:=1920)
      (by decide) (l:=26213760) (h:=28834560) rfl rfl plus4Rate40x minus4Rate56x
      (Fast6.endpoints reduced7 band7_4))
      (Bands.prune (j:=40) (k:=56) (s:=15018) (t:=16384) (u:=1920)
      (by decide) (l:=28834560) (h:=31457280) rfl rfl plus4Rate40x minus4Rate56x
      (Fast6.endpoints reduced7 band7_5)))))

theorem wide7 : Bands.Band plus4 minus4 fees4 0 15728640 31457280 :=
  strip7

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s55Floor
