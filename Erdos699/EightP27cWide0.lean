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

private theorem reduced0 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1310567458 28892186357591 1176000 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 8 19200 20676 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band0_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 8 20676 22153 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band0_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 8 22153 23630 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band0_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 8 23630 25107 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band0_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 8 25107 26584 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band0_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 8 26584 28061 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band0_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 8 28061 29538 1310567458 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem band0_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 8 29538 31015 1310567458 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem band0_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 8 31015 32492 1310567458 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem band0_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 8 32492 33969 1310567458 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem band0_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 8 33969 35446 1310567458 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem band0_11 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 8 35446 36923 1310567458 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem band0_12 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 8 36923 38400 1310567458 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem strip0 : Bands.Band plus4 minus4 fees4 0 153600 307200 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=19200) (t:=20676) (u:=8)
      (by decide) (l:=153600) (h:=165408) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20676) (t:=22153) (u:=8)
      (by decide) (l:=165408) (h:=177224) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_1))
      (Bands.prune (j:=0) (k:=0) (s:=22153) (t:=23630) (u:=8)
      (by decide) (l:=177224) (h:=189040) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=23630) (t:=25107) (u:=8)
      (by decide) (l:=189040) (h:=200856) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=25107) (t:=26584) (u:=8)
      (by decide) (l:=200856) (h:=212672) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_4))
      (Bands.prune (j:=0) (k:=0) (s:=26584) (t:=28061) (u:=8)
      (by decide) (l:=212672) (h:=224488) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_5)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=28061) (t:=29538) (u:=8)
      (by decide) (l:=224488) (h:=236304) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=29538) (t:=31015) (u:=8)
      (by decide) (l:=236304) (h:=248120) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_7))
      (Bands.prune (j:=0) (k:=0) (s:=31015) (t:=32492) (u:=8)
      (by decide) (l:=248120) (h:=259936) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_8))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=32492) (t:=33969) (u:=8)
      (by decide) (l:=259936) (h:=271752) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_9))
      (Bands.prune (j:=0) (k:=0) (s:=33969) (t:=35446) (u:=8)
      (by decide) (l:=271752) (h:=283568) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_10)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=35446) (t:=36923) (u:=8)
      (by decide) (l:=283568) (h:=295384) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_11))
      (Bands.prune (j:=0) (k:=0) (s:=36923) (t:=38400) (u:=8)
      (by decide) (l:=295384) (h:=307200) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_12))))))

theorem wide0 : Bands.Band plus4 minus4 fees4 0 153600 307200 :=
  strip0

end Erdos699.Peaks.Eight.FourPoint.P27cFloor
