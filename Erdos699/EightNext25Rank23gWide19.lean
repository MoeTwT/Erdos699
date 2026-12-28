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

private theorem reduced19 :
    Fast6.ready (Bands.reduced plus4 minus4 857 840)
      (Bands.reduced minus4 plus4 840 857) 208898902 31327892420826 3600000 = true := by
  decide +kernel

private theorem band19_0 :
    Fast6.band (Bands.reduced plus4 minus4 857 840)
      (Bands.reduced minus4 plus4 840 857) fees4
      ((minus4.take 840).map Term.w).sum 66 8192 36864 38229 208898902 31327892420826 38 3600000 = true := by
  decide +kernel

private theorem band19_1 :
    Fast6.band (Bands.reduced plus4 minus4 857 840)
      (Bands.reduced minus4 plus4 840 857) fees4
      ((minus4.take 840).map Term.w).sum 66 8192 38229 39594 208898902 31327892420826 38 3600000 = true := by
  decide +kernel

private theorem band19_2 :
    Fast6.band (Bands.reduced plus4 minus4 857 840)
      (Bands.reduced minus4 plus4 840 857) fees4
      ((minus4.take 840).map Term.w).sum 66 8192 39594 40960 208898902 31327892420826 38 3600000 = true := by
  decide +kernel

private theorem band19_3 :
    Fast6.band (Bands.reduced plus4 minus4 857 840)
      (Bands.reduced minus4 plus4 840 857) fees4
      ((minus4.take 840).map Term.w).sum 66 8192 40960 42325 208898902 31327892420826 38 3600000 = true := by
  decide +kernel

private theorem band19_4 :
    Fast6.band (Bands.reduced plus4 minus4 857 840)
      (Bands.reduced minus4 plus4 840 857) fees4
      ((minus4.take 840).map Term.w).sum 66 8192 42325 43690 208898902 31327892420826 38 3600000 = true := by
  decide +kernel

private theorem band19_5 :
    Fast6.band (Bands.reduced plus4 minus4 857 840)
      (Bands.reduced minus4 plus4 840 857) fees4
      ((minus4.take 840).map Term.w).sum 66 8192 43690 45056 208898902 31327892420826 38 3600000 = true := by
  decide +kernel

private theorem band19_6 :
    Fast6.band (Bands.reduced plus4 minus4 857 840)
      (Bands.reduced minus4 plus4 840 857) fees4
      ((minus4.take 840).map Term.w).sum 66 8192 45056 46421 208898902 31327892420826 38 3600000 = true := by
  decide +kernel

private theorem band19_7 :
    Fast6.band (Bands.reduced plus4 minus4 857 840)
      (Bands.reduced minus4 plus4 840 857) fees4
      ((minus4.take 840).map Term.w).sum 66 8192 46421 47786 208898902 31327892420826 38 3600000 = true := by
  decide +kernel

private theorem band19_8 :
    Fast6.band (Bands.reduced plus4 minus4 857 840)
      (Bands.reduced minus4 plus4 840 857) fees4
      ((minus4.take 840).map Term.w).sum 66 8192 47786 49152 208898902 31327892420826 38 3600000 = true := by
  decide +kernel

private theorem strip19 : Bands.Band plus4 minus4 fees4 0 301989888 402653184 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=857) (k:=840) (s:=36864) (t:=38229) (u:=8192)
      (by decide) (l:=301989888) (h:=313171968) rfl rfl plus4Rate857x minus4Rate840x
      (Fast6.endpoints reduced19 band19_0))
      (Bands.prune (j:=857) (k:=840) (s:=38229) (t:=39594) (u:=8192)
      (by decide) (l:=313171968) (h:=324354048) rfl rfl plus4Rate857x minus4Rate840x
      (Fast6.endpoints reduced19 band19_1)))
      (Bands.join
      (Bands.prune (j:=857) (k:=840) (s:=39594) (t:=40960) (u:=8192)
      (by decide) (l:=324354048) (h:=335544320) rfl rfl plus4Rate857x minus4Rate840x
      (Fast6.endpoints reduced19 band19_2))
      (Bands.prune (j:=857) (k:=840) (s:=40960) (t:=42325) (u:=8192)
      (by decide) (l:=335544320) (h:=346726400) rfl rfl plus4Rate857x minus4Rate840x
      (Fast6.endpoints reduced19 band19_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=857) (k:=840) (s:=42325) (t:=43690) (u:=8192)
      (by decide) (l:=346726400) (h:=357908480) rfl rfl plus4Rate857x minus4Rate840x
      (Fast6.endpoints reduced19 band19_4))
      (Bands.prune (j:=857) (k:=840) (s:=43690) (t:=45056) (u:=8192)
      (by decide) (l:=357908480) (h:=369098752) rfl rfl plus4Rate857x minus4Rate840x
      (Fast6.endpoints reduced19 band19_5)))
      (Bands.join
      (Bands.prune (j:=857) (k:=840) (s:=45056) (t:=46421) (u:=8192)
      (by decide) (l:=369098752) (h:=380280832) rfl rfl plus4Rate857x minus4Rate840x
      (Fast6.endpoints reduced19 band19_6))
      (Bands.join
      (Bands.prune (j:=857) (k:=840) (s:=46421) (t:=47786) (u:=8192)
      (by decide) (l:=380280832) (h:=391462912) rfl rfl plus4Rate857x minus4Rate840x
      (Fast6.endpoints reduced19 band19_7))
      (Bands.prune (j:=857) (k:=840) (s:=47786) (t:=49152) (u:=8192)
      (by decide) (l:=391462912) (h:=402653184) rfl rfl plus4Rate857x minus4Rate840x
      (Fast6.endpoints reduced19 band19_8))))))

theorem wide19 : Bands.Band plus4 minus4 fees4 0 301989888 402653184 :=
  strip19

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
