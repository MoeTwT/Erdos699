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

private theorem plus4Rate0x :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0x :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced11 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 691896248 32438249546901 3600000 = true := by
  decide +kernel

private theorem band11_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 36864 38229 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band11_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 38229 39594 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band11_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 39594 40960 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band11_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 40960 42325 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band11_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 42325 43690 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band11_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 43690 45056 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band11_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 45056 46421 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band11_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 46421 47786 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem band11_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 47786 49152 691896248 32438249546901 38 3600000 = true := by
  decide +kernel

private theorem strip11 : Bands.Band plus4 minus4 fees4 0 18874368 25165824 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=36864) (t:=38229) (u:=512)
      (by decide) (l:=18874368) (h:=19573248) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced11 band11_0))
      (Bands.prune (j:=0) (k:=0) (s:=38229) (t:=39594) (u:=512)
      (by decide) (l:=19573248) (h:=20272128) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced11 band11_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=39594) (t:=40960) (u:=512)
      (by decide) (l:=20272128) (h:=20971520) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced11 band11_2))
      (Bands.prune (j:=0) (k:=0) (s:=40960) (t:=42325) (u:=512)
      (by decide) (l:=20971520) (h:=21670400) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced11 band11_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=42325) (t:=43690) (u:=512)
      (by decide) (l:=21670400) (h:=22369280) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced11 band11_4))
      (Bands.prune (j:=0) (k:=0) (s:=43690) (t:=45056) (u:=512)
      (by decide) (l:=22369280) (h:=23068672) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced11 band11_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=45056) (t:=46421) (u:=512)
      (by decide) (l:=23068672) (h:=23767552) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced11 band11_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=46421) (t:=47786) (u:=512)
      (by decide) (l:=23767552) (h:=24466432) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced11 band11_7))
      (Bands.prune (j:=0) (k:=0) (s:=47786) (t:=49152) (u:=512)
      (by decide) (l:=24466432) (h:=25165824) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced11 band11_8))))))

theorem wide11 : Bands.Band plus4 minus4 fees4 0 18874368 25165824 :=
  strip11

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
