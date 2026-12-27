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

private theorem plus4Rate89x :
    Bands.exactRates (plus4.take 89) = true := by
  decide +kernel

private theorem minus4Rate162x :
    Bands.exactRates (minus4.take 162) = true := by
  decide +kernel

private theorem reduced7 :
    Fast6.ready (Bands.reduced plus4 minus4 89 162)
      (Bands.reduced minus4 plus4 162 89) 776660402 23342917556845 1176000 = true := by
  decide +kernel

private theorem band7_0 :
    Fast6.band (Bands.reduced plus4 minus4 89 162)
      (Bands.reduced minus4 plus4 162 89) fees4
      ((minus4.take 162).map Term.w).sum 57 1280 10240 11702 776660402 23342917556845 34 1176000 = true := by
  decide +kernel

private theorem band7_1 :
    Fast6.band (Bands.reduced plus4 minus4 89 162)
      (Bands.reduced minus4 plus4 162 89) fees4
      ((minus4.take 162).map Term.w).sum 58 1280 11702 13165 776660402 23342917556845 34 1176000 = true := by
  decide +kernel

private theorem band7_2 :
    Fast6.band (Bands.reduced plus4 minus4 89 162)
      (Bands.reduced minus4 plus4 162 89) fees4
      ((minus4.take 162).map Term.w).sum 59 1280 13165 14628 776660402 23342917556845 35 1176000 = true := by
  decide +kernel

private theorem band7_3 :
    Fast6.band (Bands.reduced plus4 minus4 89 162)
      (Bands.reduced minus4 plus4 162 89) fees4
      ((minus4.take 162).map Term.w).sum 59 1280 14628 16091 776660402 23342917556845 35 1176000 = true := by
  decide +kernel

private theorem band7_4 :
    Fast6.band (Bands.reduced plus4 minus4 89 162)
      (Bands.reduced minus4 plus4 162 89) fees4
      ((minus4.take 162).map Term.w).sum 59 1280 16091 17554 776660402 23342917556845 35 1176000 = true := by
  decide +kernel

private theorem band7_5 :
    Fast6.band (Bands.reduced plus4 minus4 89 162)
      (Bands.reduced minus4 plus4 162 89) fees4
      ((minus4.take 162).map Term.w).sum 59 1280 17554 19017 776660402 23342917556845 35 1176000 = true := by
  decide +kernel

private theorem band7_6 :
    Fast6.band (Bands.reduced plus4 minus4 89 162)
      (Bands.reduced minus4 plus4 162 89) fees4
      ((minus4.take 162).map Term.w).sum 59 1280 19017 20480 776660402 23342917556845 35 1176000 = true := by
  decide +kernel

private theorem strip7 : Bands.Band plus4 minus4 fees4 0 13107200 26214400 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=89) (k:=162) (s:=10240) (t:=11702) (u:=1280)
      (by decide) (l:=13107200) (h:=14978560) rfl rfl plus4Rate89x minus4Rate162x
      (Fast6.endpoints reduced7 band7_0))
      (Bands.join
      (Bands.prune (j:=89) (k:=162) (s:=11702) (t:=13165) (u:=1280)
      (by decide) (l:=14978560) (h:=16851200) rfl rfl plus4Rate89x minus4Rate162x
      (Fast6.endpoints reduced7 band7_1))
      (Bands.prune (j:=89) (k:=162) (s:=13165) (t:=14628) (u:=1280)
      (by decide) (l:=16851200) (h:=18723840) rfl rfl plus4Rate89x minus4Rate162x
      (Fast6.endpoints reduced7 band7_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=89) (k:=162) (s:=14628) (t:=16091) (u:=1280)
      (by decide) (l:=18723840) (h:=20596480) rfl rfl plus4Rate89x minus4Rate162x
      (Fast6.endpoints reduced7 band7_3))
      (Bands.prune (j:=89) (k:=162) (s:=16091) (t:=17554) (u:=1280)
      (by decide) (l:=20596480) (h:=22469120) rfl rfl plus4Rate89x minus4Rate162x
      (Fast6.endpoints reduced7 band7_4)))
      (Bands.join
      (Bands.prune (j:=89) (k:=162) (s:=17554) (t:=19017) (u:=1280)
      (by decide) (l:=22469120) (h:=24341760) rfl rfl plus4Rate89x minus4Rate162x
      (Fast6.endpoints reduced7 band7_5))
      (Bands.prune (j:=89) (k:=162) (s:=19017) (t:=20480) (u:=1280)
      (by decide) (l:=24341760) (h:=26214400) rfl rfl plus4Rate89x minus4Rate162x
      (Fast6.endpoints reduced7 band7_6)))))

theorem wide7 : Bands.Band plus4 minus4 fees4 0 13107200 26214400 :=
  strip7

end Erdos699.Peaks.Eight.FourPoint.P27aFloor
