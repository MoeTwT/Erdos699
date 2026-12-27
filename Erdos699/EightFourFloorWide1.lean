module

public import Erdos699.EightFourFloorWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Floor
open Erdos699.Seven.Analytic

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

private theorem reduced4 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1900232506 6829007601822 54718 = true := by
  decide +kernel

private theorem band4_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 46 20 5120 6826 1900232506 6829007601822 29 54718 = true := by
  decide +kernel

private theorem band4_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 46 20 6826 8533 1900232506 6829007601822 29 54718 = true := by
  decide +kernel

private theorem band4_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 47 20 8533 10240 1900232506 6829007601822 30 54718 = true := by
  decide +kernel

private theorem strip4 : Bands.Band plus4 minus4 fees4 0 102400 204800 :=
  (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=5120) (t:=6826) (u:=20)
      (by decide) (l:=102400) (h:=136520) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=6826) (t:=8533) (u:=20)
      (by decide) (l:=136520) (h:=170660) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_1))
      (Bands.prune (j:=0) (k:=0) (s:=8533) (t:=10240) (u:=20)
      (by decide) (l:=170660) (h:=204800) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_2))))

private theorem reduced5 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1900232506 6829007601822 54718 = true := by
  decide +kernel

private theorem band5_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 46 64 3200 4800 1900232506 6829007601822 28 54718 = true := by
  decide +kernel

private theorem band5_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 47 64 4800 6400 1900232506 6829007601822 29 54718 = true := by
  decide +kernel

private theorem strip5 : Bands.Band plus4 minus4 fees4 0 204800 409600 :=
  (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=3200) (t:=4800) (u:=64)
      (by decide) (l:=204800) (h:=307200) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_0))
      (Bands.prune (j:=0) (k:=0) (s:=4800) (t:=6400) (u:=64)
      (by decide) (l:=307200) (h:=409600) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_1)))

private theorem reduced6 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1900232506 6829007601822 54718 = true := by
  decide +kernel

private theorem band6_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 47 128 3200 4800 1900232506 6829007601822 28 54718 = true := by
  decide +kernel

private theorem band6_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 48 128 4800 6400 1900232506 6829007601822 29 54718 = true := by
  decide +kernel

private theorem strip6 : Bands.Band plus4 minus4 fees4 0 409600 819200 :=
  (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=3200) (t:=4800) (u:=128)
      (by decide) (l:=409600) (h:=614400) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_0))
      (Bands.prune (j:=0) (k:=0) (s:=4800) (t:=6400) (u:=128)
      (by decide) (l:=614400) (h:=819200) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_1)))

private theorem reduced7 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1900232506 6829007601822 54718 = true := by
  decide +kernel

private theorem band7_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 49 160 5120 6826 1900232506 6829007601822 29 54718 = true := by
  decide +kernel

private theorem band7_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 49 160 6826 8533 1900232506 6829007601822 29 54718 = true := by
  decide +kernel

private theorem band7_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 50 160 8533 10240 1900232506 6829007601822 30 54718 = true := by
  decide +kernel

private theorem strip7 : Bands.Band plus4 minus4 fees4 0 819200 1638400 :=
  (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=5120) (t:=6826) (u:=160)
      (by decide) (l:=819200) (h:=1092160) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=6826) (t:=8533) (u:=160)
      (by decide) (l:=1092160) (h:=1365280) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_1))
      (Bands.prune (j:=0) (k:=0) (s:=8533) (t:=10240) (u:=160)
      (by decide) (l:=1365280) (h:=1638400) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_2))))

theorem wide1 : Bands.Band plus4 minus4 fees4 0 102400 1638400 :=
  (Bands.join
      (Bands.join
      strip4
      strip5)
      (Bands.join
      strip6
      strip7))

end Erdos699.Peaks.Eight.FourPoint.Floor
