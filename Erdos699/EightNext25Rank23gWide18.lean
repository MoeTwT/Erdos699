module

public import Erdos699.EightNext25Rank23gWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate857x :
    Bands.exactRates (plus4.take 857) = true := by
  decide +kernel

private theorem minus4Rate840x :
    Bands.exactRates (minus4.take 840) = true := by
  decide +kernel

private theorem reduced18 :
    Fast6.ready (Bands.reduced plus4 minus4 857 840)
      (Bands.reduced minus4 plus4 840 857) 208898902 31327892420826 3600000 = true := by
  decide +kernel

private theorem band18_0 :
    Fast6.band (Bands.reduced plus4 minus4 857 840)
      (Bands.reduced minus4 plus4 840 857) fees4
      ((minus4.take 840).map Term.w).sum 64 8192 24576 25941 208898902 31327892420826 37 3600000 = true := by
  decide +kernel

private theorem band18_1 :
    Fast6.band (Bands.reduced plus4 minus4 857 840)
      (Bands.reduced minus4 plus4 840 857) fees4
      ((minus4.take 840).map Term.w).sum 64 8192 25941 27306 208898902 31327892420826 37 3600000 = true := by
  decide +kernel

private theorem band18_2 :
    Fast6.band (Bands.reduced plus4 minus4 857 840)
      (Bands.reduced minus4 plus4 840 857) fees4
      ((minus4.take 840).map Term.w).sum 64 8192 27306 28672 208898902 31327892420826 37 3600000 = true := by
  decide +kernel

private theorem band18_3 :
    Fast6.band (Bands.reduced plus4 minus4 857 840)
      (Bands.reduced minus4 plus4 840 857) fees4
      ((minus4.take 840).map Term.w).sum 64 8192 28672 30037 208898902 31327892420826 37 3600000 = true := by
  decide +kernel

private theorem band18_4 :
    Fast6.band (Bands.reduced plus4 minus4 857 840)
      (Bands.reduced minus4 plus4 840 857) fees4
      ((minus4.take 840).map Term.w).sum 64 8192 30037 31402 208898902 31327892420826 37 3600000 = true := by
  decide +kernel

private theorem band18_5 :
    Fast6.band (Bands.reduced plus4 minus4 857 840)
      (Bands.reduced minus4 plus4 840 857) fees4
      ((minus4.take 840).map Term.w).sum 65 8192 31402 32768 208898902 31327892420826 37 3600000 = true := by
  decide +kernel

private theorem band18_6 :
    Fast6.band (Bands.reduced plus4 minus4 857 840)
      (Bands.reduced minus4 plus4 840 857) fees4
      ((minus4.take 840).map Term.w).sum 65 8192 32768 34133 208898902 31327892420826 37 3600000 = true := by
  decide +kernel

private theorem band18_7 :
    Fast6.band (Bands.reduced plus4 minus4 857 840)
      (Bands.reduced minus4 plus4 840 857) fees4
      ((minus4.take 840).map Term.w).sum 65 8192 34133 35498 208898902 31327892420826 37 3600000 = true := by
  decide +kernel

private theorem band18_8 :
    Fast6.band (Bands.reduced plus4 minus4 857 840)
      (Bands.reduced minus4 plus4 840 857) fees4
      ((minus4.take 840).map Term.w).sum 65 8192 35498 36864 208898902 31327892420826 37 3600000 = true := by
  decide +kernel

private theorem strip18 : Bands.Band plus4 minus4 fees4 0 201326592 301989888 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=857) (k:=840) (s:=24576) (t:=25941) (u:=8192)
      (by decide) (l:=201326592) (h:=212508672) rfl rfl plus4Rate857x minus4Rate840x
      (Fast6.endpoints reduced18 band18_0))
      (Bands.prune (j:=857) (k:=840) (s:=25941) (t:=27306) (u:=8192)
      (by decide) (l:=212508672) (h:=223690752) rfl rfl plus4Rate857x minus4Rate840x
      (Fast6.endpoints reduced18 band18_1)))
      (Bands.join
      (Bands.prune (j:=857) (k:=840) (s:=27306) (t:=28672) (u:=8192)
      (by decide) (l:=223690752) (h:=234881024) rfl rfl plus4Rate857x minus4Rate840x
      (Fast6.endpoints reduced18 band18_2))
      (Bands.prune (j:=857) (k:=840) (s:=28672) (t:=30037) (u:=8192)
      (by decide) (l:=234881024) (h:=246063104) rfl rfl plus4Rate857x minus4Rate840x
      (Fast6.endpoints reduced18 band18_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=857) (k:=840) (s:=30037) (t:=31402) (u:=8192)
      (by decide) (l:=246063104) (h:=257245184) rfl rfl plus4Rate857x minus4Rate840x
      (Fast6.endpoints reduced18 band18_4))
      (Bands.prune (j:=857) (k:=840) (s:=31402) (t:=32768) (u:=8192)
      (by decide) (l:=257245184) (h:=268435456) rfl rfl plus4Rate857x minus4Rate840x
      (Fast6.endpoints reduced18 band18_5)))
      (Bands.join
      (Bands.prune (j:=857) (k:=840) (s:=32768) (t:=34133) (u:=8192)
      (by decide) (l:=268435456) (h:=279617536) rfl rfl plus4Rate857x minus4Rate840x
      (Fast6.endpoints reduced18 band18_6))
      (Bands.join
      (Bands.prune (j:=857) (k:=840) (s:=34133) (t:=35498) (u:=8192)
      (by decide) (l:=279617536) (h:=290799616) rfl rfl plus4Rate857x minus4Rate840x
      (Fast6.endpoints reduced18 band18_7))
      (Bands.prune (j:=857) (k:=840) (s:=35498) (t:=36864) (u:=8192)
      (by decide) (l:=290799616) (h:=301989888) rfl rfl plus4Rate857x minus4Rate840x
      (Fast6.endpoints reduced18 band18_8))))))

theorem wide18 : Bands.Band plus4 minus4 fees4 0 201326592 301989888 :=
  strip18

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
