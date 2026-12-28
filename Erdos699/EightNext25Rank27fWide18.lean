module

public import Erdos699.EightNext25Rank27fWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate901x :
    Bands.exactRates (plus4.take 901) = true := by
  decide +kernel

private theorem minus4Rate748x :
    Bands.exactRates (minus4.take 748) = true := by
  decide +kernel

private theorem reduced18 :
    Fast6.ready (Bands.reduced plus4 minus4 901 748)
      (Bands.reduced minus4 plus4 748 901) 164551435 28127134369908 3600000 = true := by
  decide +kernel

private theorem band18_0 :
    Fast6.band (Bands.reduced plus4 minus4 901 748)
      (Bands.reduced minus4 plus4 748 901) fees4
      ((minus4.take 748).map Term.w).sum 63 12288 16384 17749 164551435 28127134369908 36 3600000 = true := by
  decide +kernel

private theorem band18_1 :
    Fast6.band (Bands.reduced plus4 minus4 901 748)
      (Bands.reduced minus4 plus4 748 901) fees4
      ((minus4.take 748).map Term.w).sum 64 12288 17749 19114 164551435 28127134369908 37 3600000 = true := by
  decide +kernel

private theorem band18_2 :
    Fast6.band (Bands.reduced plus4 minus4 901 748)
      (Bands.reduced minus4 plus4 748 901) fees4
      ((minus4.take 748).map Term.w).sum 64 12288 19114 20480 164551435 28127134369908 37 3600000 = true := by
  decide +kernel

private theorem band18_3 :
    Fast6.band (Bands.reduced plus4 minus4 901 748)
      (Bands.reduced minus4 plus4 748 901) fees4
      ((minus4.take 748).map Term.w).sum 64 12288 20480 21845 164551435 28127134369908 37 3600000 = true := by
  decide +kernel

private theorem band18_4 :
    Fast6.band (Bands.reduced plus4 minus4 901 748)
      (Bands.reduced minus4 plus4 748 901) fees4
      ((minus4.take 748).map Term.w).sum 65 12288 21845 23210 164551435 28127134369908 37 3600000 = true := by
  decide +kernel

private theorem band18_5 :
    Fast6.band (Bands.reduced plus4 minus4 901 748)
      (Bands.reduced minus4 plus4 748 901) fees4
      ((minus4.take 748).map Term.w).sum 65 12288 23210 24576 164551435 28127134369908 37 3600000 = true := by
  decide +kernel

private theorem strip18 : Bands.Band plus4 minus4 fees4 0 201326592 301989888 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=901) (k:=748) (s:=16384) (t:=17749) (u:=12288)
      (by decide) (l:=201326592) (h:=218099712) rfl rfl plus4Rate901x minus4Rate748x
      (Fast6.endpoints reduced18 band18_0))
      (Bands.join
      (Bands.prune (j:=901) (k:=748) (s:=17749) (t:=19114) (u:=12288)
      (by decide) (l:=218099712) (h:=234872832) rfl rfl plus4Rate901x minus4Rate748x
      (Fast6.endpoints reduced18 band18_1))
      (Bands.prune (j:=901) (k:=748) (s:=19114) (t:=20480) (u:=12288)
      (by decide) (l:=234872832) (h:=251658240) rfl rfl plus4Rate901x minus4Rate748x
      (Fast6.endpoints reduced18 band18_2))))
      (Bands.join
      (Bands.prune (j:=901) (k:=748) (s:=20480) (t:=21845) (u:=12288)
      (by decide) (l:=251658240) (h:=268431360) rfl rfl plus4Rate901x minus4Rate748x
      (Fast6.endpoints reduced18 band18_3))
      (Bands.join
      (Bands.prune (j:=901) (k:=748) (s:=21845) (t:=23210) (u:=12288)
      (by decide) (l:=268431360) (h:=285204480) rfl rfl plus4Rate901x minus4Rate748x
      (Fast6.endpoints reduced18 band18_4))
      (Bands.prune (j:=901) (k:=748) (s:=23210) (t:=24576) (u:=12288)
      (by decide) (l:=285204480) (h:=301989888) rfl rfl plus4Rate901x minus4Rate748x
      (Fast6.endpoints reduced18 band18_5)))))

theorem wide18 : Bands.Band plus4 minus4 fees4 0 201326592 301989888 :=
  strip18

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
