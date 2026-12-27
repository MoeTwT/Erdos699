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

private theorem plus4Rate24x :
    Bands.exactRates (plus4.take 24) = true := by
  decide +kernel

private theorem minus4Rate32x :
    Bands.exactRates (minus4.take 32) = true := by
  decide +kernel

private theorem reduced6 :
    Fast6.ready (Bands.reduced plus4 minus4 24 32)
      (Bands.reduced minus4 plus4 32 24) 1096214613 28692309697377 1176000 = true := by
  decide +kernel

private theorem band6_0 :
    Fast6.band (Bands.reduced plus4 minus4 24 32)
      (Bands.reduced minus4 plus4 32 24) fees4
      ((minus4.take 32).map Term.w).sum 57 768 12800 14222 1096214613 28692309697377 34 1176000 = true := by
  decide +kernel

private theorem band6_1 :
    Fast6.band (Bands.reduced plus4 minus4 24 32)
      (Bands.reduced minus4 plus4 32 24) fees4
      ((minus4.take 32).map Term.w).sum 58 768 14222 15644 1096214613 28692309697377 35 1176000 = true := by
  decide +kernel

private theorem band6_2 :
    Fast6.band (Bands.reduced plus4 minus4 24 32)
      (Bands.reduced minus4 plus4 32 24) fees4
      ((minus4.take 32).map Term.w).sum 58 768 15644 17066 1096214613 28692309697377 35 1176000 = true := by
  decide +kernel

private theorem band6_3 :
    Fast6.band (Bands.reduced plus4 minus4 24 32)
      (Bands.reduced minus4 plus4 32 24) fees4
      ((minus4.take 32).map Term.w).sum 58 768 17066 18488 1096214613 28692309697377 35 1176000 = true := by
  decide +kernel

private theorem band6_4 :
    Fast6.band (Bands.reduced plus4 minus4 24 32)
      (Bands.reduced minus4 plus4 32 24) fees4
      ((minus4.take 32).map Term.w).sum 58 768 18488 19911 1096214613 28692309697377 35 1176000 = true := by
  decide +kernel

private theorem band6_5 :
    Fast6.band (Bands.reduced plus4 minus4 24 32)
      (Bands.reduced minus4 plus4 32 24) fees4
      ((minus4.take 32).map Term.w).sum 58 768 19911 21333 1096214613 28692309697377 35 1176000 = true := by
  decide +kernel

private theorem band6_6 :
    Fast6.band (Bands.reduced plus4 minus4 24 32)
      (Bands.reduced minus4 plus4 32 24) fees4
      ((minus4.take 32).map Term.w).sum 59 768 21333 22755 1096214613 28692309697377 35 1176000 = true := by
  decide +kernel

private theorem band6_7 :
    Fast6.band (Bands.reduced plus4 minus4 24 32)
      (Bands.reduced minus4 plus4 32 24) fees4
      ((minus4.take 32).map Term.w).sum 59 768 22755 24177 1096214613 28692309697377 35 1176000 = true := by
  decide +kernel

private theorem band6_8 :
    Fast6.band (Bands.reduced plus4 minus4 24 32)
      (Bands.reduced minus4 plus4 32 24) fees4
      ((minus4.take 32).map Term.w).sum 59 768 24177 25600 1096214613 28692309697377 35 1176000 = true := by
  decide +kernel

private theorem strip6 : Bands.Band plus4 minus4 fees4 0 9830400 19660800 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=24) (k:=32) (s:=12800) (t:=14222) (u:=768)
      (by decide) (l:=9830400) (h:=10922496) rfl rfl plus4Rate24x minus4Rate32x
      (Fast6.endpoints reduced6 band6_0))
      (Bands.prune (j:=24) (k:=32) (s:=14222) (t:=15644) (u:=768)
      (by decide) (l:=10922496) (h:=12014592) rfl rfl plus4Rate24x minus4Rate32x
      (Fast6.endpoints reduced6 band6_1)))
      (Bands.join
      (Bands.prune (j:=24) (k:=32) (s:=15644) (t:=17066) (u:=768)
      (by decide) (l:=12014592) (h:=13106688) rfl rfl plus4Rate24x minus4Rate32x
      (Fast6.endpoints reduced6 band6_2))
      (Bands.prune (j:=24) (k:=32) (s:=17066) (t:=18488) (u:=768)
      (by decide) (l:=13106688) (h:=14198784) rfl rfl plus4Rate24x minus4Rate32x
      (Fast6.endpoints reduced6 band6_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=24) (k:=32) (s:=18488) (t:=19911) (u:=768)
      (by decide) (l:=14198784) (h:=15291648) rfl rfl plus4Rate24x minus4Rate32x
      (Fast6.endpoints reduced6 band6_4))
      (Bands.prune (j:=24) (k:=32) (s:=19911) (t:=21333) (u:=768)
      (by decide) (l:=15291648) (h:=16383744) rfl rfl plus4Rate24x minus4Rate32x
      (Fast6.endpoints reduced6 band6_5)))
      (Bands.join
      (Bands.prune (j:=24) (k:=32) (s:=21333) (t:=22755) (u:=768)
      (by decide) (l:=16383744) (h:=17475840) rfl rfl plus4Rate24x minus4Rate32x
      (Fast6.endpoints reduced6 band6_6))
      (Bands.join
      (Bands.prune (j:=24) (k:=32) (s:=22755) (t:=24177) (u:=768)
      (by decide) (l:=17475840) (h:=18567936) rfl rfl plus4Rate24x minus4Rate32x
      (Fast6.endpoints reduced6 band6_7))
      (Bands.prune (j:=24) (k:=32) (s:=24177) (t:=25600) (u:=768)
      (by decide) (l:=18567936) (h:=19660800) rfl rfl plus4Rate24x minus4Rate32x
      (Fast6.endpoints reduced6 band6_8))))))

theorem wide6 : Bands.Band plus4 minus4 fees4 0 9830400 19660800 :=
  strip6

end Erdos699.Peaks.Eight.FourPoint.P27cFloor
