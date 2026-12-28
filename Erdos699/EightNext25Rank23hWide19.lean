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

private theorem reduced19 :
    Fast6.ready (Bands.reduced plus4 minus4 695 691)
      (Bands.reduced minus4 plus4 691 695) 235890725 35751068687313 3586198 = true := by
  decide +kernel

private theorem band19_0 :
    Fast6.band (Bands.reduced plus4 minus4 695 691)
      (Bands.reduced minus4 plus4 691 695) fees4
      ((minus4.take 691).map Term.w).sum 66 8192 43008 44441 235890725 35751068687313 38 3586198 = true := by
  decide +kernel

private theorem band19_1 :
    Fast6.band (Bands.reduced plus4 minus4 695 691)
      (Bands.reduced minus4 plus4 691 695) fees4
      ((minus4.take 691).map Term.w).sum 66 8192 44441 45875 235890725 35751068687313 38 3586198 = true := by
  decide +kernel

private theorem band19_2 :
    Fast6.band (Bands.reduced plus4 minus4 695 691)
      (Bands.reduced minus4 plus4 691 695) fees4
      ((minus4.take 691).map Term.w).sum 66 8192 45875 47308 235890725 35751068687313 38 3586198 = true := by
  decide +kernel

private theorem band19_3 :
    Fast6.band (Bands.reduced plus4 minus4 695 691)
      (Bands.reduced minus4 plus4 691 695) fees4
      ((minus4.take 691).map Term.w).sum 66 8192 47308 48742 235890725 35751068687313 38 3586198 = true := by
  decide +kernel

private theorem band19_4 :
    Fast6.band (Bands.reduced plus4 minus4 695 691)
      (Bands.reduced minus4 plus4 691 695) fees4
      ((minus4.take 691).map Term.w).sum 66 8192 48742 50176 235890725 35751068687313 38 3586198 = true := by
  decide +kernel

private theorem band19_5 :
    Fast6.band (Bands.reduced plus4 minus4 695 691)
      (Bands.reduced minus4 plus4 691 695) fees4
      ((minus4.take 691).map Term.w).sum 66 8192 50176 51609 235890725 35751068687313 38 3586198 = true := by
  decide +kernel

private theorem band19_6 :
    Fast6.band (Bands.reduced plus4 minus4 695 691)
      (Bands.reduced minus4 plus4 691 695) fees4
      ((minus4.take 691).map Term.w).sum 66 8192 51609 53043 235890725 35751068687313 38 3586198 = true := by
  decide +kernel

private theorem band19_7 :
    Fast6.band (Bands.reduced plus4 minus4 695 691)
      (Bands.reduced minus4 plus4 691 695) fees4
      ((minus4.take 691).map Term.w).sum 66 8192 53043 54476 235890725 35751068687313 38 3586198 = true := by
  decide +kernel

private theorem band19_8 :
    Fast6.band (Bands.reduced plus4 minus4 695 691)
      (Bands.reduced minus4 plus4 691 695) fees4
      ((minus4.take 691).map Term.w).sum 66 8192 54476 55910 235890725 35751068687313 38 3586198 = true := by
  decide +kernel

private theorem band19_9 :
    Fast6.band (Bands.reduced plus4 minus4 695 691)
      (Bands.reduced minus4 plus4 691 695) fees4
      ((minus4.take 691).map Term.w).sum 66 8192 55910 57344 235890725 35751068687313 38 3586198 = true := by
  decide +kernel

private theorem strip19 : Bands.Band plus4 minus4 fees4 0 352321536 469762048 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=695) (k:=691) (s:=43008) (t:=44441) (u:=8192)
      (by decide) (l:=352321536) (h:=364060672) rfl rfl plus4Rate695x minus4Rate691x
      (Fast6.endpoints reduced19 band19_0))
      (Bands.prune (j:=695) (k:=691) (s:=44441) (t:=45875) (u:=8192)
      (by decide) (l:=364060672) (h:=375808000) rfl rfl plus4Rate695x minus4Rate691x
      (Fast6.endpoints reduced19 band19_1)))
      (Bands.join
      (Bands.prune (j:=695) (k:=691) (s:=45875) (t:=47308) (u:=8192)
      (by decide) (l:=375808000) (h:=387547136) rfl rfl plus4Rate695x minus4Rate691x
      (Fast6.endpoints reduced19 band19_2))
      (Bands.join
      (Bands.prune (j:=695) (k:=691) (s:=47308) (t:=48742) (u:=8192)
      (by decide) (l:=387547136) (h:=399294464) rfl rfl plus4Rate695x minus4Rate691x
      (Fast6.endpoints reduced19 band19_3))
      (Bands.prune (j:=695) (k:=691) (s:=48742) (t:=50176) (u:=8192)
      (by decide) (l:=399294464) (h:=411041792) rfl rfl plus4Rate695x minus4Rate691x
      (Fast6.endpoints reduced19 band19_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=695) (k:=691) (s:=50176) (t:=51609) (u:=8192)
      (by decide) (l:=411041792) (h:=422780928) rfl rfl plus4Rate695x minus4Rate691x
      (Fast6.endpoints reduced19 band19_5))
      (Bands.prune (j:=695) (k:=691) (s:=51609) (t:=53043) (u:=8192)
      (by decide) (l:=422780928) (h:=434528256) rfl rfl plus4Rate695x minus4Rate691x
      (Fast6.endpoints reduced19 band19_6)))
      (Bands.join
      (Bands.prune (j:=695) (k:=691) (s:=53043) (t:=54476) (u:=8192)
      (by decide) (l:=434528256) (h:=446267392) rfl rfl plus4Rate695x minus4Rate691x
      (Fast6.endpoints reduced19 band19_7))
      (Bands.join
      (Bands.prune (j:=695) (k:=691) (s:=54476) (t:=55910) (u:=8192)
      (by decide) (l:=446267392) (h:=458014720) rfl rfl plus4Rate695x minus4Rate691x
      (Fast6.endpoints reduced19 band19_8))
      (Bands.prune (j:=695) (k:=691) (s:=55910) (t:=57344) (u:=8192)
      (by decide) (l:=458014720) (h:=469762048) rfl rfl plus4Rate695x minus4Rate691x
      (Fast6.endpoints reduced19 band19_9))))))

theorem wide19 : Bands.Band plus4 minus4 fees4 0 352321536 469762048 :=
  strip19

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
