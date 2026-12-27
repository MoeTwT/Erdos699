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

private theorem plus4Rate141x :
    Bands.exactRates (plus4.take 141) = true := by
  decide +kernel

private theorem minus4Rate165x :
    Bands.exactRates (minus4.take 165) = true := by
  decide +kernel

private theorem reduced7 :
    Fast6.ready (Bands.reduced plus4 minus4 141 165)
      (Bands.reduced minus4 plus4 165 141) 751854063 28361092403376 1176000 = true := by
  decide +kernel

private theorem band7_0 :
    Fast6.band (Bands.reduced plus4 minus4 141 165)
      (Bands.reduced minus4 plus4 165 141) fees4
      ((minus4.take 165).map Term.w).sum 58 2048 9600 10971 751854063 28361092403376 34 1176000 = true := by
  decide +kernel

private theorem band7_1 :
    Fast6.band (Bands.reduced plus4 minus4 141 165)
      (Bands.reduced minus4 plus4 165 141) fees4
      ((minus4.take 165).map Term.w).sum 58 2048 10971 12342 751854063 28361092403376 34 1176000 = true := by
  decide +kernel

private theorem band7_2 :
    Fast6.band (Bands.reduced plus4 minus4 141 165)
      (Bands.reduced minus4 plus4 165 141) fees4
      ((minus4.take 165).map Term.w).sum 58 2048 12342 13714 751854063 28361092403376 34 1176000 = true := by
  decide +kernel

private theorem band7_3 :
    Fast6.band (Bands.reduced plus4 minus4 141 165)
      (Bands.reduced minus4 plus4 165 141) fees4
      ((minus4.take 165).map Term.w).sum 59 2048 13714 15085 751854063 28361092403376 35 1176000 = true := by
  decide +kernel

private theorem band7_4 :
    Fast6.band (Bands.reduced plus4 minus4 141 165)
      (Bands.reduced minus4 plus4 165 141) fees4
      ((minus4.take 165).map Term.w).sum 60 2048 15085 16457 751854063 28361092403376 35 1176000 = true := by
  decide +kernel

private theorem band7_5 :
    Fast6.band (Bands.reduced plus4 minus4 141 165)
      (Bands.reduced minus4 plus4 165 141) fees4
      ((minus4.take 165).map Term.w).sum 60 2048 16457 17828 751854063 28361092403376 35 1176000 = true := by
  decide +kernel

private theorem band7_6 :
    Fast6.band (Bands.reduced plus4 minus4 141 165)
      (Bands.reduced minus4 plus4 165 141) fees4
      ((minus4.take 165).map Term.w).sum 60 2048 17828 19200 751854063 28361092403376 35 1176000 = true := by
  decide +kernel

private theorem strip7 : Bands.Band plus4 minus4 fees4 0 19660800 39321600 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=141) (k:=165) (s:=9600) (t:=10971) (u:=2048)
      (by decide) (l:=19660800) (h:=22468608) rfl rfl plus4Rate141x minus4Rate165x
      (Fast6.endpoints reduced7 band7_0))
      (Bands.join
      (Bands.prune (j:=141) (k:=165) (s:=10971) (t:=12342) (u:=2048)
      (by decide) (l:=22468608) (h:=25276416) rfl rfl plus4Rate141x minus4Rate165x
      (Fast6.endpoints reduced7 band7_1))
      (Bands.prune (j:=141) (k:=165) (s:=12342) (t:=13714) (u:=2048)
      (by decide) (l:=25276416) (h:=28086272) rfl rfl plus4Rate141x minus4Rate165x
      (Fast6.endpoints reduced7 band7_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=141) (k:=165) (s:=13714) (t:=15085) (u:=2048)
      (by decide) (l:=28086272) (h:=30894080) rfl rfl plus4Rate141x minus4Rate165x
      (Fast6.endpoints reduced7 band7_3))
      (Bands.prune (j:=141) (k:=165) (s:=15085) (t:=16457) (u:=2048)
      (by decide) (l:=30894080) (h:=33703936) rfl rfl plus4Rate141x minus4Rate165x
      (Fast6.endpoints reduced7 band7_4)))
      (Bands.join
      (Bands.prune (j:=141) (k:=165) (s:=16457) (t:=17828) (u:=2048)
      (by decide) (l:=33703936) (h:=36511744) rfl rfl plus4Rate141x minus4Rate165x
      (Fast6.endpoints reduced7 band7_5))
      (Bands.prune (j:=141) (k:=165) (s:=17828) (t:=19200) (u:=2048)
      (by decide) (l:=36511744) (h:=39321600) rfl rfl plus4Rate141x minus4Rate165x
      (Fast6.endpoints reduced7 band7_6)))))

theorem wide7 : Bands.Band plus4 minus4 fees4 0 19660800 39321600 :=
  strip7

end Erdos699.Peaks.Eight.FourPoint.P27cFloor
