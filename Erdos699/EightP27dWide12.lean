module

public import Erdos699.EightP27dWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27dFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate1057x :
    Bands.exactRates (plus4.take 1057) = true := by
  decide +kernel

private theorem minus4Rate949x :
    Bands.exactRates (minus4.take 949) = true := by
  decide +kernel

private theorem reduced12 :
    Fast6.ready (Bands.reduced plus4 minus4 1057 949)
      (Bands.reduced minus4 plus4 949 1057) 138020732 14424719702772 1176000 = true := by
  decide +kernel

private theorem band12_0 :
    Fast6.band (Bands.reduced plus4 minus4 1057 949)
      (Bands.reduced minus4 plus4 949 1057) fees4
      ((minus4.take 949).map Term.w).sum 60 12288 6400 7680 138020732 14424719702772 34 1176000 = true := by
  decide +kernel

private theorem band12_1 :
    Fast6.band (Bands.reduced plus4 minus4 1057 949)
      (Bands.reduced minus4 plus4 949 1057) fees4
      ((minus4.take 949).map Term.w).sum 60 12288 7680 8960 138020732 14424719702772 34 1176000 = true := by
  decide +kernel

private theorem band12_2 :
    Fast6.band (Bands.reduced plus4 minus4 1057 949)
      (Bands.reduced minus4 plus4 949 1057) fees4
      ((minus4.take 949).map Term.w).sum 60 12288 8960 10240 138020732 14424719702772 34 1176000 = true := by
  decide +kernel

private theorem band12_3 :
    Fast6.band (Bands.reduced plus4 minus4 1057 949)
      (Bands.reduced minus4 plus4 949 1057) fees4
      ((minus4.take 949).map Term.w).sum 61 12288 10240 11520 138020732 14424719702772 34 1176000 = true := by
  decide +kernel

private theorem band12_4 :
    Fast6.band (Bands.reduced plus4 minus4 1057 949)
      (Bands.reduced minus4 plus4 949 1057) fees4
      ((minus4.take 949).map Term.w).sum 61 12288 11520 12800 138020732 14424719702772 34 1176000 = true := by
  decide +kernel

private theorem strip12 : Bands.Band plus4 minus4 fees4 0 78643200 157286400 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=1057) (k:=949) (s:=6400) (t:=7680) (u:=12288)
      (by decide) (l:=78643200) (h:=94371840) rfl rfl plus4Rate1057x minus4Rate949x
      (Fast6.endpoints reduced12 band12_0))
      (Bands.prune (j:=1057) (k:=949) (s:=7680) (t:=8960) (u:=12288)
      (by decide) (l:=94371840) (h:=110100480) rfl rfl plus4Rate1057x minus4Rate949x
      (Fast6.endpoints reduced12 band12_1)))
      (Bands.join
      (Bands.prune (j:=1057) (k:=949) (s:=8960) (t:=10240) (u:=12288)
      (by decide) (l:=110100480) (h:=125829120) rfl rfl plus4Rate1057x minus4Rate949x
      (Fast6.endpoints reduced12 band12_2))
      (Bands.join
      (Bands.prune (j:=1057) (k:=949) (s:=10240) (t:=11520) (u:=12288)
      (by decide) (l:=125829120) (h:=141557760) rfl rfl plus4Rate1057x minus4Rate949x
      (Fast6.endpoints reduced12 band12_3))
      (Bands.prune (j:=1057) (k:=949) (s:=11520) (t:=12800) (u:=12288)
      (by decide) (l:=141557760) (h:=157286400) rfl rfl plus4Rate1057x minus4Rate949x
      (Fast6.endpoints reduced12 band12_4)))))

theorem wide12 : Bands.Band plus4 minus4 fees4 0 78643200 157286400 :=
  strip12

end Erdos699.Peaks.Eight.FourPoint.P27dFloor
