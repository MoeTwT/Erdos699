module

public import Erdos699.EightP23eWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23eFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate913x :
    Bands.exactRates (plus4.take 913) = true := by
  decide +kernel

private theorem minus4Rate843x :
    Bands.exactRates (minus4.take 843) = true := by
  decide +kernel

private theorem reduced11 :
    Fast6.ready (Bands.reduced plus4 minus4 913 843)
      (Bands.reduced minus4 plus4 843 913) 155391532 13013535947323 1159842 = true := by
  decide +kernel

private theorem band11_0 :
    Fast6.band (Bands.reduced plus4 minus4 913 843)
      (Bands.reduced minus4 plus4 843 913) fees4
      ((minus4.take 843).map Term.w).sum 60 10240 7680 8960 155391532 13013535947323 34 1159842 = true := by
  decide +kernel

private theorem band11_1 :
    Fast6.band (Bands.reduced plus4 minus4 913 843)
      (Bands.reduced minus4 plus4 843 913) fees4
      ((minus4.take 843).map Term.w).sum 60 10240 8960 10240 155391532 13013535947323 34 1159842 = true := by
  decide +kernel

private theorem band11_2 :
    Fast6.band (Bands.reduced plus4 minus4 913 843)
      (Bands.reduced minus4 plus4 843 913) fees4
      ((minus4.take 843).map Term.w).sum 60 10240 10240 11520 155391532 13013535947323 34 1159842 = true := by
  decide +kernel

private theorem band11_3 :
    Fast6.band (Bands.reduced plus4 minus4 913 843)
      (Bands.reduced minus4 plus4 843 913) fees4
      ((minus4.take 843).map Term.w).sum 60 10240 11520 12800 155391532 13013535947323 34 1159842 = true := by
  decide +kernel

private theorem band11_4 :
    Fast6.band (Bands.reduced plus4 minus4 913 843)
      (Bands.reduced minus4 plus4 843 913) fees4
      ((minus4.take 843).map Term.w).sum 61 10240 12800 14080 155391532 13013535947323 34 1159842 = true := by
  decide +kernel

private theorem band11_5 :
    Fast6.band (Bands.reduced plus4 minus4 913 843)
      (Bands.reduced minus4 plus4 843 913) fees4
      ((minus4.take 843).map Term.w).sum 62 10240 14080 15360 155391532 13013535947323 35 1159842 = true := by
  decide +kernel

private theorem strip11 : Bands.Band plus4 minus4 fees4 0 78643200 157286400 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=913) (k:=843) (s:=7680) (t:=8960) (u:=10240)
      (by decide) (l:=78643200) (h:=91750400) rfl rfl plus4Rate913x minus4Rate843x
      (Fast6.endpoints reduced11 band11_0))
      (Bands.join
      (Bands.prune (j:=913) (k:=843) (s:=8960) (t:=10240) (u:=10240)
      (by decide) (l:=91750400) (h:=104857600) rfl rfl plus4Rate913x minus4Rate843x
      (Fast6.endpoints reduced11 band11_1))
      (Bands.prune (j:=913) (k:=843) (s:=10240) (t:=11520) (u:=10240)
      (by decide) (l:=104857600) (h:=117964800) rfl rfl plus4Rate913x minus4Rate843x
      (Fast6.endpoints reduced11 band11_2))))
      (Bands.join
      (Bands.prune (j:=913) (k:=843) (s:=11520) (t:=12800) (u:=10240)
      (by decide) (l:=117964800) (h:=131072000) rfl rfl plus4Rate913x minus4Rate843x
      (Fast6.endpoints reduced11 band11_3))
      (Bands.join
      (Bands.prune (j:=913) (k:=843) (s:=12800) (t:=14080) (u:=10240)
      (by decide) (l:=131072000) (h:=144179200) rfl rfl plus4Rate913x minus4Rate843x
      (Fast6.endpoints reduced11 band11_4))
      (Bands.prune (j:=913) (k:=843) (s:=14080) (t:=15360) (u:=10240)
      (by decide) (l:=144179200) (h:=157286400) rfl rfl plus4Rate913x minus4Rate843x
      (Fast6.endpoints reduced11 band11_5)))))

theorem wide11 : Bands.Band plus4 minus4 fees4 0 78643200 157286400 :=
  strip11

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
