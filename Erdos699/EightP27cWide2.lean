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

private theorem reduced2 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1310567458 28892186357591 1176000 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 32 19200 20676 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band2_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 32 20676 22153 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band2_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 32 22153 23630 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band2_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 32 23630 25107 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band2_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 32 25107 26584 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band2_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 32 26584 28061 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band2_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 32 28061 29538 1310567458 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem band2_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 32 29538 31015 1310567458 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem band2_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 32 31015 32492 1310567458 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem band2_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 32492 33969 1310567458 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem band2_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 33969 35446 1310567458 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem band2_11 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 35446 36923 1310567458 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem band2_12 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 36923 38400 1310567458 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem strip2 : Bands.Band plus4 minus4 fees4 0 614400 1228800 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=19200) (t:=20676) (u:=32)
      (by decide) (l:=614400) (h:=661632) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20676) (t:=22153) (u:=32)
      (by decide) (l:=661632) (h:=708896) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_1))
      (Bands.prune (j:=0) (k:=0) (s:=22153) (t:=23630) (u:=32)
      (by decide) (l:=708896) (h:=756160) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=23630) (t:=25107) (u:=32)
      (by decide) (l:=756160) (h:=803424) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=25107) (t:=26584) (u:=32)
      (by decide) (l:=803424) (h:=850688) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_4))
      (Bands.prune (j:=0) (k:=0) (s:=26584) (t:=28061) (u:=32)
      (by decide) (l:=850688) (h:=897952) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_5)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=28061) (t:=29538) (u:=32)
      (by decide) (l:=897952) (h:=945216) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=29538) (t:=31015) (u:=32)
      (by decide) (l:=945216) (h:=992480) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_7))
      (Bands.prune (j:=0) (k:=0) (s:=31015) (t:=32492) (u:=32)
      (by decide) (l:=992480) (h:=1039744) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_8))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=32492) (t:=33969) (u:=32)
      (by decide) (l:=1039744) (h:=1087008) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_9))
      (Bands.prune (j:=0) (k:=0) (s:=33969) (t:=35446) (u:=32)
      (by decide) (l:=1087008) (h:=1134272) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_10)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=35446) (t:=36923) (u:=32)
      (by decide) (l:=1134272) (h:=1181536) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_11))
      (Bands.prune (j:=0) (k:=0) (s:=36923) (t:=38400) (u:=32)
      (by decide) (l:=1181536) (h:=1228800) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_12))))))

theorem wide2 : Bands.Band plus4 minus4 fees4 0 614400 1228800 :=
  strip2

end Erdos699.Peaks.Eight.FourPoint.P27cFloor
