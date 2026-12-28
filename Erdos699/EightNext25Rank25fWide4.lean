module

public import Erdos699.EightNext25Rank25fWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25fFloor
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

private theorem reduced4 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1378152196 31420909068512 1176000 = true := by
  decide +kernel

private theorem band4_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 192 12288 13653 1378152196 31420909068512 34 1176000 = true := by
  decide +kernel

private theorem band4_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 192 13653 15018 1378152196 31420909068512 35 1176000 = true := by
  decide +kernel

private theorem band4_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 192 15018 16384 1378152196 31420909068512 35 1176000 = true := by
  decide +kernel

private theorem band4_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 192 16384 17749 1378152196 31420909068512 35 1176000 = true := by
  decide +kernel

private theorem band4_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 192 17749 19114 1378152196 31420909068512 35 1176000 = true := by
  decide +kernel

private theorem band4_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 192 19114 20480 1378152196 31420909068512 35 1176000 = true := by
  decide +kernel

private theorem band4_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 192 20480 21845 1378152196 31420909068512 35 1176000 = true := by
  decide +kernel

private theorem band4_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 192 21845 23210 1378152196 31420909068512 35 1176000 = true := by
  decide +kernel

private theorem band4_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 192 23210 24576 1378152196 31420909068512 35 1176000 = true := by
  decide +kernel

private theorem strip4 : Bands.Band plus4 minus4 fees4 0 2359296 4718592 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12288) (t:=13653) (u:=192)
      (by decide) (l:=2359296) (h:=2621376) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_0))
      (Bands.prune (j:=0) (k:=0) (s:=13653) (t:=15018) (u:=192)
      (by decide) (l:=2621376) (h:=2883456) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15018) (t:=16384) (u:=192)
      (by decide) (l:=2883456) (h:=3145728) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_2))
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17749) (u:=192)
      (by decide) (l:=3145728) (h:=3407808) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17749) (t:=19114) (u:=192)
      (by decide) (l:=3407808) (h:=3669888) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_4))
      (Bands.prune (j:=0) (k:=0) (s:=19114) (t:=20480) (u:=192)
      (by decide) (l:=3669888) (h:=3932160) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21845) (u:=192)
      (by decide) (l:=3932160) (h:=4194240) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21845) (t:=23210) (u:=192)
      (by decide) (l:=4194240) (h:=4456320) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_7))
      (Bands.prune (j:=0) (k:=0) (s:=23210) (t:=24576) (u:=192)
      (by decide) (l:=4456320) (h:=4718592) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_8))))))

theorem wide4 : Bands.Band plus4 minus4 fees4 0 2359296 4718592 :=
  strip4

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25fFloor
