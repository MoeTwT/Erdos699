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

private theorem plus4Rate29x :
    Bands.exactRates (plus4.take 29) = true := by
  decide +kernel

private theorem minus4Rate62x :
    Bands.exactRates (minus4.take 62) = true := by
  decide +kernel

private theorem reduced13 :
    Fast6.ready (Bands.reduced plus4 minus4 29 62)
      (Bands.reduced minus4 plus4 62 29) 568881788 32339328161376 3600000 = true := by
  decide +kernel

private theorem band13_0 :
    Fast6.band (Bands.reduced plus4 minus4 29 62)
      (Bands.reduced minus4 plus4 62 29) fees4
      ((minus4.take 62).map Term.w).sum 63 1024 36864 38229 568881788 32339328161376 38 3600000 = true := by
  decide +kernel

private theorem band13_1 :
    Fast6.band (Bands.reduced plus4 minus4 29 62)
      (Bands.reduced minus4 plus4 62 29) fees4
      ((minus4.take 62).map Term.w).sum 63 1024 38229 39594 568881788 32339328161376 38 3600000 = true := by
  decide +kernel

private theorem band13_2 :
    Fast6.band (Bands.reduced plus4 minus4 29 62)
      (Bands.reduced minus4 plus4 62 29) fees4
      ((minus4.take 62).map Term.w).sum 63 1024 39594 40960 568881788 32339328161376 38 3600000 = true := by
  decide +kernel

private theorem band13_3 :
    Fast6.band (Bands.reduced plus4 minus4 29 62)
      (Bands.reduced minus4 plus4 62 29) fees4
      ((minus4.take 62).map Term.w).sum 63 1024 40960 42325 568881788 32339328161376 38 3600000 = true := by
  decide +kernel

private theorem band13_4 :
    Fast6.band (Bands.reduced plus4 minus4 29 62)
      (Bands.reduced minus4 plus4 62 29) fees4
      ((minus4.take 62).map Term.w).sum 63 1024 42325 43690 568881788 32339328161376 38 3600000 = true := by
  decide +kernel

private theorem band13_5 :
    Fast6.band (Bands.reduced plus4 minus4 29 62)
      (Bands.reduced minus4 plus4 62 29) fees4
      ((minus4.take 62).map Term.w).sum 63 1024 43690 45056 568881788 32339328161376 38 3600000 = true := by
  decide +kernel

private theorem band13_6 :
    Fast6.band (Bands.reduced plus4 minus4 29 62)
      (Bands.reduced minus4 plus4 62 29) fees4
      ((minus4.take 62).map Term.w).sum 63 1024 45056 46421 568881788 32339328161376 38 3600000 = true := by
  decide +kernel

private theorem band13_7 :
    Fast6.band (Bands.reduced plus4 minus4 29 62)
      (Bands.reduced minus4 plus4 62 29) fees4
      ((minus4.take 62).map Term.w).sum 63 1024 46421 47786 568881788 32339328161376 38 3600000 = true := by
  decide +kernel

private theorem band13_8 :
    Fast6.band (Bands.reduced plus4 minus4 29 62)
      (Bands.reduced minus4 plus4 62 29) fees4
      ((minus4.take 62).map Term.w).sum 63 1024 47786 49152 568881788 32339328161376 38 3600000 = true := by
  decide +kernel

private theorem strip13 : Bands.Band plus4 minus4 fees4 0 37748736 50331648 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=29) (k:=62) (s:=36864) (t:=38229) (u:=1024)
      (by decide) (l:=37748736) (h:=39146496) rfl rfl plus4Rate29x minus4Rate62x
      (Fast6.endpoints reduced13 band13_0))
      (Bands.prune (j:=29) (k:=62) (s:=38229) (t:=39594) (u:=1024)
      (by decide) (l:=39146496) (h:=40544256) rfl rfl plus4Rate29x minus4Rate62x
      (Fast6.endpoints reduced13 band13_1)))
      (Bands.join
      (Bands.prune (j:=29) (k:=62) (s:=39594) (t:=40960) (u:=1024)
      (by decide) (l:=40544256) (h:=41943040) rfl rfl plus4Rate29x minus4Rate62x
      (Fast6.endpoints reduced13 band13_2))
      (Bands.prune (j:=29) (k:=62) (s:=40960) (t:=42325) (u:=1024)
      (by decide) (l:=41943040) (h:=43340800) rfl rfl plus4Rate29x minus4Rate62x
      (Fast6.endpoints reduced13 band13_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=29) (k:=62) (s:=42325) (t:=43690) (u:=1024)
      (by decide) (l:=43340800) (h:=44738560) rfl rfl plus4Rate29x minus4Rate62x
      (Fast6.endpoints reduced13 band13_4))
      (Bands.prune (j:=29) (k:=62) (s:=43690) (t:=45056) (u:=1024)
      (by decide) (l:=44738560) (h:=46137344) rfl rfl plus4Rate29x minus4Rate62x
      (Fast6.endpoints reduced13 band13_5)))
      (Bands.join
      (Bands.prune (j:=29) (k:=62) (s:=45056) (t:=46421) (u:=1024)
      (by decide) (l:=46137344) (h:=47535104) rfl rfl plus4Rate29x minus4Rate62x
      (Fast6.endpoints reduced13 band13_6))
      (Bands.join
      (Bands.prune (j:=29) (k:=62) (s:=46421) (t:=47786) (u:=1024)
      (by decide) (l:=47535104) (h:=48932864) rfl rfl plus4Rate29x minus4Rate62x
      (Fast6.endpoints reduced13 band13_7))
      (Bands.prune (j:=29) (k:=62) (s:=47786) (t:=49152) (u:=1024)
      (by decide) (l:=48932864) (h:=50331648) rfl rfl plus4Rate29x minus4Rate62x
      (Fast6.endpoints reduced13 band13_8))))))

theorem wide13 : Bands.Band plus4 minus4 fees4 0 37748736 50331648 :=
  strip13

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
