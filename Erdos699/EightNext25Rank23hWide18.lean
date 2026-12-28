module

public import Erdos699.EightNext25Rank23hWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate695x :
    Bands.exactRates (plus4.take 695) = true := by
  decide +kernel

private theorem minus4Rate691x :
    Bands.exactRates (minus4.take 691) = true := by
  decide +kernel

private theorem reduced18 :
    Fast6.ready (Bands.reduced plus4 minus4 695 691)
      (Bands.reduced minus4 plus4 691 695) 235890725 35751068687313 3586198 = true := by
  decide +kernel

private theorem band18_0 :
    Fast6.band (Bands.reduced plus4 minus4 695 691)
      (Bands.reduced minus4 plus4 691 695) fees4
      ((minus4.take 691).map Term.w).sum 64 8192 28672 30105 235890725 35751068687313 37 3586198 = true := by
  decide +kernel

private theorem band18_1 :
    Fast6.band (Bands.reduced plus4 minus4 695 691)
      (Bands.reduced minus4 plus4 691 695) fees4
      ((minus4.take 691).map Term.w).sum 64 8192 30105 31539 235890725 35751068687313 37 3586198 = true := by
  decide +kernel

private theorem band18_2 :
    Fast6.band (Bands.reduced plus4 minus4 695 691)
      (Bands.reduced minus4 plus4 691 695) fees4
      ((minus4.take 691).map Term.w).sum 65 8192 31539 32972 235890725 35751068687313 37 3586198 = true := by
  decide +kernel

private theorem band18_3 :
    Fast6.band (Bands.reduced plus4 minus4 695 691)
      (Bands.reduced minus4 plus4 691 695) fees4
      ((minus4.take 691).map Term.w).sum 65 8192 32972 34406 235890725 35751068687313 37 3586198 = true := by
  decide +kernel

private theorem band18_4 :
    Fast6.band (Bands.reduced plus4 minus4 695 691)
      (Bands.reduced minus4 plus4 691 695) fees4
      ((minus4.take 691).map Term.w).sum 65 8192 34406 35840 235890725 35751068687313 37 3586198 = true := by
  decide +kernel

private theorem band18_5 :
    Fast6.band (Bands.reduced plus4 minus4 695 691)
      (Bands.reduced minus4 plus4 691 695) fees4
      ((minus4.take 691).map Term.w).sum 65 8192 35840 37273 235890725 35751068687313 37 3586198 = true := by
  decide +kernel

private theorem band18_6 :
    Fast6.band (Bands.reduced plus4 minus4 695 691)
      (Bands.reduced minus4 plus4 691 695) fees4
      ((minus4.take 691).map Term.w).sum 66 8192 37273 38707 235890725 35751068687313 38 3586198 = true := by
  decide +kernel

private theorem band18_7 :
    Fast6.band (Bands.reduced plus4 minus4 695 691)
      (Bands.reduced minus4 plus4 691 695) fees4
      ((minus4.take 691).map Term.w).sum 66 8192 38707 40140 235890725 35751068687313 38 3586198 = true := by
  decide +kernel

private theorem band18_8 :
    Fast6.band (Bands.reduced plus4 minus4 695 691)
      (Bands.reduced minus4 plus4 691 695) fees4
      ((minus4.take 691).map Term.w).sum 66 8192 40140 41574 235890725 35751068687313 38 3586198 = true := by
  decide +kernel

private theorem band18_9 :
    Fast6.band (Bands.reduced plus4 minus4 695 691)
      (Bands.reduced minus4 plus4 691 695) fees4
      ((minus4.take 691).map Term.w).sum 66 8192 41574 43008 235890725 35751068687313 38 3586198 = true := by
  decide +kernel

private theorem strip18 : Bands.Band plus4 minus4 fees4 0 234881024 352321536 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=695) (k:=691) (s:=28672) (t:=30105) (u:=8192)
      (by decide) (l:=234881024) (h:=246620160) rfl rfl plus4Rate695x minus4Rate691x
      (Fast6.endpoints reduced18 band18_0))
      (Bands.prune (j:=695) (k:=691) (s:=30105) (t:=31539) (u:=8192)
      (by decide) (l:=246620160) (h:=258367488) rfl rfl plus4Rate695x minus4Rate691x
      (Fast6.endpoints reduced18 band18_1)))
      (Bands.join
      (Bands.prune (j:=695) (k:=691) (s:=31539) (t:=32972) (u:=8192)
      (by decide) (l:=258367488) (h:=270106624) rfl rfl plus4Rate695x minus4Rate691x
      (Fast6.endpoints reduced18 band18_2))
      (Bands.join
      (Bands.prune (j:=695) (k:=691) (s:=32972) (t:=34406) (u:=8192)
      (by decide) (l:=270106624) (h:=281853952) rfl rfl plus4Rate695x minus4Rate691x
      (Fast6.endpoints reduced18 band18_3))
      (Bands.prune (j:=695) (k:=691) (s:=34406) (t:=35840) (u:=8192)
      (by decide) (l:=281853952) (h:=293601280) rfl rfl plus4Rate695x minus4Rate691x
      (Fast6.endpoints reduced18 band18_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=695) (k:=691) (s:=35840) (t:=37273) (u:=8192)
      (by decide) (l:=293601280) (h:=305340416) rfl rfl plus4Rate695x minus4Rate691x
      (Fast6.endpoints reduced18 band18_5))
      (Bands.prune (j:=695) (k:=691) (s:=37273) (t:=38707) (u:=8192)
      (by decide) (l:=305340416) (h:=317087744) rfl rfl plus4Rate695x minus4Rate691x
      (Fast6.endpoints reduced18 band18_6)))
      (Bands.join
      (Bands.prune (j:=695) (k:=691) (s:=38707) (t:=40140) (u:=8192)
      (by decide) (l:=317087744) (h:=328826880) rfl rfl plus4Rate695x minus4Rate691x
      (Fast6.endpoints reduced18 band18_7))
      (Bands.join
      (Bands.prune (j:=695) (k:=691) (s:=40140) (t:=41574) (u:=8192)
      (by decide) (l:=328826880) (h:=340574208) rfl rfl plus4Rate695x minus4Rate691x
      (Fast6.endpoints reduced18 band18_8))
      (Bands.prune (j:=695) (k:=691) (s:=41574) (t:=43008) (u:=8192)
      (by decide) (l:=340574208) (h:=352321536) rfl rfl plus4Rate695x minus4Rate691x
      (Fast6.endpoints reduced18 band18_9))))))

theorem wide18 : Bands.Band plus4 minus4 fees4 0 234881024 352321536 :=
  strip18

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
