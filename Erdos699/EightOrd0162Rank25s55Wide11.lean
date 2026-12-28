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

private theorem plus4Rate948x :
    Bands.exactRates (plus4.take 948) = true := by
  decide +kernel

private theorem minus4Rate974x :
    Bands.exactRates (minus4.take 974) = true := by
  decide +kernel

private theorem reduced11 :
    Fast6.ready (Bands.reduced plus4 minus4 948 974)
      (Bands.reduced minus4 plus4 974 948) 145479654 22738804003140 1176000 = true := by
  decide +kernel

private theorem band11_0 :
    Fast6.band (Bands.reduced plus4 minus4 948 974)
      (Bands.reduced minus4 plus4 974 948) fees4
      ((minus4.take 974).map Term.w).sum 62 30720 8192 9557 145479654 22738804003140 34 1176000 = true := by
  decide +kernel

private theorem band11_1 :
    Fast6.band (Bands.reduced plus4 minus4 948 974)
      (Bands.reduced minus4 plus4 974 948) fees4
      ((minus4.take 974).map Term.w).sum 62 30720 9557 10922 145479654 22738804003140 34 1176000 = true := by
  decide +kernel

private theorem band11_2 :
    Fast6.band (Bands.reduced plus4 minus4 948 974)
      (Bands.reduced minus4 plus4 974 948) fees4
      ((minus4.take 974).map Term.w).sum 62 30720 10922 12288 145479654 22738804003140 34 1176000 = true := by
  decide +kernel

private theorem band11_3 :
    Fast6.band (Bands.reduced plus4 minus4 948 974)
      (Bands.reduced minus4 plus4 974 948) fees4
      ((minus4.take 974).map Term.w).sum 62 30720 12288 13653 145479654 22738804003140 34 1176000 = true := by
  decide +kernel

private theorem band11_4 :
    Fast6.band (Bands.reduced plus4 minus4 948 974)
      (Bands.reduced minus4 plus4 974 948) fees4
      ((minus4.take 974).map Term.w).sum 63 30720 13653 15018 145479654 22738804003140 35 1176000 = true := by
  decide +kernel

private theorem band11_5 :
    Fast6.band (Bands.reduced plus4 minus4 948 974)
      (Bands.reduced minus4 plus4 974 948) fees4
      ((minus4.take 974).map Term.w).sum 63 30720 15018 16384 145479654 22738804003140 35 1176000 = true := by
  decide +kernel

private theorem strip11 : Bands.Band plus4 minus4 fees4 0 251658240 503316480 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=948) (k:=974) (s:=8192) (t:=9557) (u:=30720)
      (by decide) (l:=251658240) (h:=293591040) rfl rfl plus4Rate948x minus4Rate974x
      (Fast6.endpoints reduced11 band11_0))
      (Bands.join
      (Bands.prune (j:=948) (k:=974) (s:=9557) (t:=10922) (u:=30720)
      (by decide) (l:=293591040) (h:=335523840) rfl rfl plus4Rate948x minus4Rate974x
      (Fast6.endpoints reduced11 band11_1))
      (Bands.prune (j:=948) (k:=974) (s:=10922) (t:=12288) (u:=30720)
      (by decide) (l:=335523840) (h:=377487360) rfl rfl plus4Rate948x minus4Rate974x
      (Fast6.endpoints reduced11 band11_2))))
      (Bands.join
      (Bands.prune (j:=948) (k:=974) (s:=12288) (t:=13653) (u:=30720)
      (by decide) (l:=377487360) (h:=419420160) rfl rfl plus4Rate948x minus4Rate974x
      (Fast6.endpoints reduced11 band11_3))
      (Bands.join
      (Bands.prune (j:=948) (k:=974) (s:=13653) (t:=15018) (u:=30720)
      (by decide) (l:=419420160) (h:=461352960) rfl rfl plus4Rate948x minus4Rate974x
      (Fast6.endpoints reduced11 band11_4))
      (Bands.prune (j:=948) (k:=974) (s:=15018) (t:=16384) (u:=30720)
      (by decide) (l:=461352960) (h:=503316480) rfl rfl plus4Rate948x minus4Rate974x
      (Fast6.endpoints reduced11 band11_5)))))

theorem wide11 : Bands.Band plus4 minus4 fees4 0 251658240 503316480 :=
  strip11

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s55Floor
