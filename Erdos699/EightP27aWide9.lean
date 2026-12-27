module

public import Erdos699.EightP27aWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27aFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate934x :
    Bands.exactRates (plus4.take 934) = true := by
  decide +kernel

private theorem minus4Rate828x :
    Bands.exactRates (minus4.take 828) = true := by
  decide +kernel

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 934 828)
      (Bands.reduced minus4 plus4 828 934) 284724940 21713451545732 1176000 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 934 828)
      (Bands.reduced minus4 plus4 828 934) fees4
      ((minus4.take 828).map Term.w).sum 59 8192 6400 7680 284724940 21713451545732 34 1176000 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 934 828)
      (Bands.reduced minus4 plus4 828 934) fees4
      ((minus4.take 828).map Term.w).sum 60 8192 7680 8960 284724940 21713451545732 34 1176000 = true := by
  decide +kernel

private theorem band9_2 :
    Fast6.band (Bands.reduced plus4 minus4 934 828)
      (Bands.reduced minus4 plus4 828 934) fees4
      ((minus4.take 828).map Term.w).sum 60 8192 8960 10240 284724940 21713451545732 34 1176000 = true := by
  decide +kernel

private theorem band9_3 :
    Fast6.band (Bands.reduced plus4 minus4 934 828)
      (Bands.reduced minus4 plus4 828 934) fees4
      ((minus4.take 828).map Term.w).sum 60 8192 10240 11520 284724940 21713451545732 34 1176000 = true := by
  decide +kernel

private theorem band9_4 :
    Fast6.band (Bands.reduced plus4 minus4 934 828)
      (Bands.reduced minus4 plus4 828 934) fees4
      ((minus4.take 828).map Term.w).sum 60 8192 11520 12800 284724940 21713451545732 34 1176000 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 52428800 104857600 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=934) (k:=828) (s:=6400) (t:=7680) (u:=8192)
      (by decide) (l:=52428800) (h:=62914560) rfl rfl plus4Rate934x minus4Rate828x
      (Fast6.endpoints reduced9 band9_0))
      (Bands.prune (j:=934) (k:=828) (s:=7680) (t:=8960) (u:=8192)
      (by decide) (l:=62914560) (h:=73400320) rfl rfl plus4Rate934x minus4Rate828x
      (Fast6.endpoints reduced9 band9_1)))
      (Bands.join
      (Bands.prune (j:=934) (k:=828) (s:=8960) (t:=10240) (u:=8192)
      (by decide) (l:=73400320) (h:=83886080) rfl rfl plus4Rate934x minus4Rate828x
      (Fast6.endpoints reduced9 band9_2))
      (Bands.join
      (Bands.prune (j:=934) (k:=828) (s:=10240) (t:=11520) (u:=8192)
      (by decide) (l:=83886080) (h:=94371840) rfl rfl plus4Rate934x minus4Rate828x
      (Fast6.endpoints reduced9 band9_3))
      (Bands.prune (j:=934) (k:=828) (s:=11520) (t:=12800) (u:=8192)
      (by decide) (l:=94371840) (h:=104857600) rfl rfl plus4Rate934x minus4Rate828x
      (Fast6.endpoints reduced9 band9_4)))))

theorem wide9 : Bands.Band plus4 minus4 fees4 0 52428800 104857600 :=
  strip9

end Erdos699.Peaks.Eight.FourPoint.P27aFloor
