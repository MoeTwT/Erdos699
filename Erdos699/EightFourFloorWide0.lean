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

private theorem reduced0 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1900232506 6829007601822 54718 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 44 5 6400 7680 1900232506 6829007601822 29 54718 = true := by
  decide +kernel

private theorem strip0 : Bands.Band plus4 minus4 fees4 0 32000 38400 :=
  (Bands.prune (j:=0) (k:=0) (s:=6400) (t:=7680) (u:=5)
      (by decide) (l:=32000) (h:=38400) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_0))

private theorem reduced1 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1900232506 6829007601822 54718 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 45 4 9600 11200 1900232506 6829007601822 30 54718 = true := by
  decide +kernel

private theorem strip1 : Bands.Band plus4 minus4 fees4 0 38400 44800 :=
  (Bands.prune (j:=0) (k:=0) (s:=9600) (t:=11200) (u:=4)
      (by decide) (l:=38400) (h:=44800) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_0))

private theorem reduced2 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1900232506 6829007601822 54718 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 44 16 2800 3200 1900232506 6829007601822 28 54718 = true := by
  decide +kernel

private theorem strip2 : Bands.Band plus4 minus4 fees4 0 44800 51200 :=
  (Bands.prune (j:=0) (k:=0) (s:=2800) (t:=3200) (u:=16)
      (by decide) (l:=44800) (h:=51200) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_0))

private theorem reduced3 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1900232506 6829007601822 54718 = true := by
  decide +kernel

private theorem band3_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 45 8 6400 8533 1900232506 6829007601822 29 54718 = true := by
  decide +kernel

private theorem band3_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 46 8 8533 10666 1900232506 6829007601822 30 54718 = true := by
  decide +kernel

private theorem band3_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 46 8 10666 12800 1900232506 6829007601822 30 54718 = true := by
  decide +kernel

private theorem strip3 : Bands.Band plus4 minus4 fees4 0 51200 102400 :=
  (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=6400) (t:=8533) (u:=8)
      (by decide) (l:=51200) (h:=68264) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=8533) (t:=10666) (u:=8)
      (by decide) (l:=68264) (h:=85328) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_1))
      (Bands.prune (j:=0) (k:=0) (s:=10666) (t:=12800) (u:=8)
      (by decide) (l:=85328) (h:=102400) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_2))))

theorem wide0 : Bands.Band plus4 minus4 fees4 0 32000 102400 :=
  (Bands.join
      (Bands.join
      strip0
      strip1)
      (Bands.join
      strip2
      strip3))

end Erdos699.Peaks.Eight.FourPoint.Floor
