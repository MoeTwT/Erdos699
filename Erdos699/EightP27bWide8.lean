module

public import Erdos699.EightP27bWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27bFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate34x :
    Bands.exactRates (plus4.take 34) = true := by
  decide +kernel

private theorem minus4Rate84x :
    Bands.exactRates (minus4.take 84) = true := by
  decide +kernel

private theorem reduced8 :
    Fast6.ready (Bands.reduced plus4 minus4 34 84)
      (Bands.reduced minus4 plus4 84 34) 558553727 14402138713863 1171792 = true := by
  decide +kernel

private theorem band8_0 :
    Fast6.band (Bands.reduced plus4 minus4 34 84)
      (Bands.reduced minus4 plus4 84 34) fees4
      ((minus4.take 84).map Term.w).sum 56 768 6400 7680 558553727 14402138713863 34 1171792 = true := by
  decide +kernel

private theorem band8_1 :
    Fast6.band (Bands.reduced plus4 minus4 34 84)
      (Bands.reduced minus4 plus4 84 34) fees4
      ((minus4.take 84).map Term.w).sum 56 768 7680 8960 558553727 14402138713863 34 1171792 = true := by
  decide +kernel

private theorem band8_2 :
    Fast6.band (Bands.reduced plus4 minus4 34 84)
      (Bands.reduced minus4 plus4 84 34) fees4
      ((minus4.take 84).map Term.w).sum 56 768 8960 10240 558553727 14402138713863 34 1171792 = true := by
  decide +kernel

private theorem band8_3 :
    Fast6.band (Bands.reduced plus4 minus4 34 84)
      (Bands.reduced minus4 plus4 84 34) fees4
      ((minus4.take 84).map Term.w).sum 57 768 10240 11520 558553727 14402138713863 34 1171792 = true := by
  decide +kernel

private theorem band8_4 :
    Fast6.band (Bands.reduced plus4 minus4 34 84)
      (Bands.reduced minus4 plus4 84 34) fees4
      ((minus4.take 84).map Term.w).sum 57 768 11520 12800 558553727 14402138713863 34 1171792 = true := by
  decide +kernel

private theorem strip8 : Bands.Band plus4 minus4 fees4 0 4915200 9830400 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=34) (k:=84) (s:=6400) (t:=7680) (u:=768)
      (by decide) (l:=4915200) (h:=5898240) rfl rfl plus4Rate34x minus4Rate84x
      (Fast6.endpoints reduced8 band8_0))
      (Bands.prune (j:=34) (k:=84) (s:=7680) (t:=8960) (u:=768)
      (by decide) (l:=5898240) (h:=6881280) rfl rfl plus4Rate34x minus4Rate84x
      (Fast6.endpoints reduced8 band8_1)))
      (Bands.join
      (Bands.prune (j:=34) (k:=84) (s:=8960) (t:=10240) (u:=768)
      (by decide) (l:=6881280) (h:=7864320) rfl rfl plus4Rate34x minus4Rate84x
      (Fast6.endpoints reduced8 band8_2))
      (Bands.join
      (Bands.prune (j:=34) (k:=84) (s:=10240) (t:=11520) (u:=768)
      (by decide) (l:=7864320) (h:=8847360) rfl rfl plus4Rate34x minus4Rate84x
      (Fast6.endpoints reduced8 band8_3))
      (Bands.prune (j:=34) (k:=84) (s:=11520) (t:=12800) (u:=768)
      (by decide) (l:=8847360) (h:=9830400) rfl rfl plus4Rate34x minus4Rate84x
      (Fast6.endpoints reduced8 band8_4)))))

theorem wide8 : Bands.Band plus4 minus4 fees4 0 4915200 9830400 :=
  strip8

end Erdos699.Peaks.Eight.FourPoint.P27bFloor
