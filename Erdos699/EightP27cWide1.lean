module

public import Erdos699.EightP27cWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27cFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate0x :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0x :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced1 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1310567458 28892186357591 1176000 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 16 19200 20676 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band1_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 16 20676 22153 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band1_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 16 22153 23630 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band1_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 16 23630 25107 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band1_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 16 25107 26584 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band1_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 16 26584 28061 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band1_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 16 28061 29538 1310567458 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem band1_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 16 29538 31015 1310567458 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem band1_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 16 31015 32492 1310567458 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem band1_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 32492 33969 1310567458 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem band1_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 33969 35446 1310567458 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem band1_11 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 35446 36923 1310567458 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem band1_12 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 36923 38400 1310567458 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem strip1 : Bands.Band plus4 minus4 fees4 0 307200 614400 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=19200) (t:=20676) (u:=16)
      (by decide) (l:=307200) (h:=330816) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20676) (t:=22153) (u:=16)
      (by decide) (l:=330816) (h:=354448) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_1))
      (Bands.prune (j:=0) (k:=0) (s:=22153) (t:=23630) (u:=16)
      (by decide) (l:=354448) (h:=378080) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=23630) (t:=25107) (u:=16)
      (by decide) (l:=378080) (h:=401712) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=25107) (t:=26584) (u:=16)
      (by decide) (l:=401712) (h:=425344) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_4))
      (Bands.prune (j:=0) (k:=0) (s:=26584) (t:=28061) (u:=16)
      (by decide) (l:=425344) (h:=448976) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_5)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=28061) (t:=29538) (u:=16)
      (by decide) (l:=448976) (h:=472608) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=29538) (t:=31015) (u:=16)
      (by decide) (l:=472608) (h:=496240) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_7))
      (Bands.prune (j:=0) (k:=0) (s:=31015) (t:=32492) (u:=16)
      (by decide) (l:=496240) (h:=519872) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_8))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=32492) (t:=33969) (u:=16)
      (by decide) (l:=519872) (h:=543504) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_9))
      (Bands.prune (j:=0) (k:=0) (s:=33969) (t:=35446) (u:=16)
      (by decide) (l:=543504) (h:=567136) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_10)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=35446) (t:=36923) (u:=16)
      (by decide) (l:=567136) (h:=590768) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_11))
      (Bands.prune (j:=0) (k:=0) (s:=36923) (t:=38400) (u:=16)
      (by decide) (l:=590768) (h:=614400) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_12))))))

theorem wide1 : Bands.Band plus4 minus4 fees4 0 307200 614400 :=
  strip1

end Erdos699.Peaks.Eight.FourPoint.P27cFloor
