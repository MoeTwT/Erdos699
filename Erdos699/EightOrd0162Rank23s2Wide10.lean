module

public import Erdos699.EightOrd0162Rank23s2Weights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s2Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate1161x :
    Bands.exactRates (plus4.take 1161) = true := by
  decide +kernel

private theorem minus4Rate1031x :
    Bands.exactRates (minus4.take 1031) = true := by
  decide +kernel

private theorem reduced10 :
    Fast6.ready (Bands.reduced plus4 minus4 1161 1031)
      (Bands.reduced minus4 plus4 1031 1161) 128490259 21728179502200 2265000 = true := by
  decide +kernel

private theorem band10_0 :
    Fast6.band (Bands.reduced plus4 minus4 1161 1031)
      (Bands.reduced minus4 plus4 1031 1161) fees4
      ((minus4.take 1031).map Term.w).sum 62 16384 12288 13653 128490259 21728179502200 35 2265000 = true := by
  decide +kernel

private theorem band10_1 :
    Fast6.band (Bands.reduced plus4 minus4 1161 1031)
      (Bands.reduced minus4 plus4 1031 1161) fees4
      ((minus4.take 1031).map Term.w).sum 62 16384 13653 15018 128490259 21728179502200 35 2265000 = true := by
  decide +kernel

private theorem band10_2 :
    Fast6.band (Bands.reduced plus4 minus4 1161 1031)
      (Bands.reduced minus4 plus4 1031 1161) fees4
      ((minus4.take 1031).map Term.w).sum 64 16384 15018 16384 128490259 21728179502200 36 2265000 = true := by
  decide +kernel

private theorem band10_3 :
    Fast6.band (Bands.reduced plus4 minus4 1161 1031)
      (Bands.reduced minus4 plus4 1031 1161) fees4
      ((minus4.take 1031).map Term.w).sum 64 16384 16384 17749 128490259 21728179502200 36 2265000 = true := by
  decide +kernel

private theorem band10_4 :
    Fast6.band (Bands.reduced plus4 minus4 1161 1031)
      (Bands.reduced minus4 plus4 1031 1161) fees4
      ((minus4.take 1031).map Term.w).sum 64 16384 17749 19114 128490259 21728179502200 36 2265000 = true := by
  decide +kernel

private theorem band10_5 :
    Fast6.band (Bands.reduced plus4 minus4 1161 1031)
      (Bands.reduced minus4 plus4 1031 1161) fees4
      ((minus4.take 1031).map Term.w).sum 64 16384 19114 20480 128490259 21728179502200 36 2265000 = true := by
  decide +kernel

private theorem band10_6 :
    Fast6.band (Bands.reduced plus4 minus4 1161 1031)
      (Bands.reduced minus4 plus4 1031 1161) fees4
      ((minus4.take 1031).map Term.w).sum 64 16384 20480 21845 128490259 21728179502200 36 2265000 = true := by
  decide +kernel

private theorem band10_7 :
    Fast6.band (Bands.reduced plus4 minus4 1161 1031)
      (Bands.reduced minus4 plus4 1031 1161) fees4
      ((minus4.take 1031).map Term.w).sum 64 16384 21845 23210 128490259 21728179502200 36 2265000 = true := by
  decide +kernel

private theorem band10_8 :
    Fast6.band (Bands.reduced plus4 minus4 1161 1031)
      (Bands.reduced minus4 plus4 1031 1161) fees4
      ((minus4.take 1031).map Term.w).sum 64 16384 23210 24576 128490259 21728179502200 36 2265000 = true := by
  decide +kernel

private theorem strip10 : Bands.Band plus4 minus4 fees4 0 201326592 402653184 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1161) (k:=1031) (s:=12288) (t:=13653) (u:=16384)
      (by decide) (l:=201326592) (h:=223690752) rfl rfl plus4Rate1161x minus4Rate1031x
      (Fast6.endpoints reduced10 band10_0))
      (Bands.prune (j:=1161) (k:=1031) (s:=13653) (t:=15018) (u:=16384)
      (by decide) (l:=223690752) (h:=246054912) rfl rfl plus4Rate1161x minus4Rate1031x
      (Fast6.endpoints reduced10 band10_1)))
      (Bands.join
      (Bands.prune (j:=1161) (k:=1031) (s:=15018) (t:=16384) (u:=16384)
      (by decide) (l:=246054912) (h:=268435456) rfl rfl plus4Rate1161x minus4Rate1031x
      (Fast6.endpoints reduced10 band10_2))
      (Bands.prune (j:=1161) (k:=1031) (s:=16384) (t:=17749) (u:=16384)
      (by decide) (l:=268435456) (h:=290799616) rfl rfl plus4Rate1161x minus4Rate1031x
      (Fast6.endpoints reduced10 band10_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1161) (k:=1031) (s:=17749) (t:=19114) (u:=16384)
      (by decide) (l:=290799616) (h:=313163776) rfl rfl plus4Rate1161x minus4Rate1031x
      (Fast6.endpoints reduced10 band10_4))
      (Bands.prune (j:=1161) (k:=1031) (s:=19114) (t:=20480) (u:=16384)
      (by decide) (l:=313163776) (h:=335544320) rfl rfl plus4Rate1161x minus4Rate1031x
      (Fast6.endpoints reduced10 band10_5)))
      (Bands.join
      (Bands.prune (j:=1161) (k:=1031) (s:=20480) (t:=21845) (u:=16384)
      (by decide) (l:=335544320) (h:=357908480) rfl rfl plus4Rate1161x minus4Rate1031x
      (Fast6.endpoints reduced10 band10_6))
      (Bands.join
      (Bands.prune (j:=1161) (k:=1031) (s:=21845) (t:=23210) (u:=16384)
      (by decide) (l:=357908480) (h:=380272640) rfl rfl plus4Rate1161x minus4Rate1031x
      (Fast6.endpoints reduced10 band10_7))
      (Bands.prune (j:=1161) (k:=1031) (s:=23210) (t:=24576) (u:=16384)
      (by decide) (l:=380272640) (h:=402653184) rfl rfl plus4Rate1161x minus4Rate1031x
      (Fast6.endpoints reduced10 band10_8))))))

theorem wide10 : Bands.Band plus4 minus4 fees4 0 201326592 402653184 :=
  strip10

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s2Floor
