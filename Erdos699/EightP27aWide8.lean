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

private theorem plus4Rate350x :
    Bands.exactRates (plus4.take 350) = true := by
  decide +kernel

private theorem minus4Rate385x :
    Bands.exactRates (minus4.take 385) = true := by
  decide +kernel

private theorem reduced8 :
    Fast6.ready (Bands.reduced plus4 minus4 350 385)
      (Bands.reduced minus4 plus4 385 350) 551382119 22963449481148 1176000 = true := by
  decide +kernel

private theorem band8_0 :
    Fast6.band (Bands.reduced plus4 minus4 350 385)
      (Bands.reduced minus4 plus4 385 350) fees4
      ((minus4.take 385).map Term.w).sum 58 2560 10240 11702 551382119 22963449481148 34 1176000 = true := by
  decide +kernel

private theorem band8_1 :
    Fast6.band (Bands.reduced plus4 minus4 350 385)
      (Bands.reduced minus4 plus4 385 350) fees4
      ((minus4.take 385).map Term.w).sum 59 2560 11702 13165 551382119 22963449481148 34 1176000 = true := by
  decide +kernel

private theorem band8_2 :
    Fast6.band (Bands.reduced plus4 minus4 350 385)
      (Bands.reduced minus4 plus4 385 350) fees4
      ((minus4.take 385).map Term.w).sum 60 2560 13165 14628 551382119 22963449481148 35 1176000 = true := by
  decide +kernel

private theorem band8_3 :
    Fast6.band (Bands.reduced plus4 minus4 350 385)
      (Bands.reduced minus4 plus4 385 350) fees4
      ((minus4.take 385).map Term.w).sum 60 2560 14628 16091 551382119 22963449481148 35 1176000 = true := by
  decide +kernel

private theorem band8_4 :
    Fast6.band (Bands.reduced plus4 minus4 350 385)
      (Bands.reduced minus4 plus4 385 350) fees4
      ((minus4.take 385).map Term.w).sum 60 2560 16091 17554 551382119 22963449481148 35 1176000 = true := by
  decide +kernel

private theorem band8_5 :
    Fast6.band (Bands.reduced plus4 minus4 350 385)
      (Bands.reduced minus4 plus4 385 350) fees4
      ((minus4.take 385).map Term.w).sum 60 2560 17554 19017 551382119 22963449481148 35 1176000 = true := by
  decide +kernel

private theorem band8_6 :
    Fast6.band (Bands.reduced plus4 minus4 350 385)
      (Bands.reduced minus4 plus4 385 350) fees4
      ((minus4.take 385).map Term.w).sum 60 2560 19017 20480 551382119 22963449481148 35 1176000 = true := by
  decide +kernel

private theorem strip8 : Bands.Band plus4 minus4 fees4 0 26214400 52428800 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=350) (k:=385) (s:=10240) (t:=11702) (u:=2560)
      (by decide) (l:=26214400) (h:=29957120) rfl rfl plus4Rate350x minus4Rate385x
      (Fast6.endpoints reduced8 band8_0))
      (Bands.join
      (Bands.prune (j:=350) (k:=385) (s:=11702) (t:=13165) (u:=2560)
      (by decide) (l:=29957120) (h:=33702400) rfl rfl plus4Rate350x minus4Rate385x
      (Fast6.endpoints reduced8 band8_1))
      (Bands.prune (j:=350) (k:=385) (s:=13165) (t:=14628) (u:=2560)
      (by decide) (l:=33702400) (h:=37447680) rfl rfl plus4Rate350x minus4Rate385x
      (Fast6.endpoints reduced8 band8_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=350) (k:=385) (s:=14628) (t:=16091) (u:=2560)
      (by decide) (l:=37447680) (h:=41192960) rfl rfl plus4Rate350x minus4Rate385x
      (Fast6.endpoints reduced8 band8_3))
      (Bands.prune (j:=350) (k:=385) (s:=16091) (t:=17554) (u:=2560)
      (by decide) (l:=41192960) (h:=44938240) rfl rfl plus4Rate350x minus4Rate385x
      (Fast6.endpoints reduced8 band8_4)))
      (Bands.join
      (Bands.prune (j:=350) (k:=385) (s:=17554) (t:=19017) (u:=2560)
      (by decide) (l:=44938240) (h:=48683520) rfl rfl plus4Rate350x minus4Rate385x
      (Fast6.endpoints reduced8 band8_5))
      (Bands.prune (j:=350) (k:=385) (s:=19017) (t:=20480) (u:=2560)
      (by decide) (l:=48683520) (h:=52428800) rfl rfl plus4Rate350x minus4Rate385x
      (Fast6.endpoints reduced8 band8_6)))))

theorem wide8 : Bands.Band plus4 minus4 fees4 0 26214400 52428800 :=
  strip8

end Erdos699.Peaks.Eight.FourPoint.P27aFloor
