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

private theorem reduced0 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1378152196 31420909068512 1176000 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 12 12288 13653 1378152196 31420909068512 34 1176000 = true := by
  decide +kernel

private theorem band0_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 12 13653 15018 1378152196 31420909068512 35 1176000 = true := by
  decide +kernel

private theorem band0_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 12 15018 16384 1378152196 31420909068512 35 1176000 = true := by
  decide +kernel

private theorem band0_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 12 16384 17749 1378152196 31420909068512 35 1176000 = true := by
  decide +kernel

private theorem band0_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 12 17749 19114 1378152196 31420909068512 35 1176000 = true := by
  decide +kernel

private theorem band0_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 12 19114 20480 1378152196 31420909068512 35 1176000 = true := by
  decide +kernel

private theorem band0_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 12 20480 21845 1378152196 31420909068512 35 1176000 = true := by
  decide +kernel

private theorem band0_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 12 21845 23210 1378152196 31420909068512 35 1176000 = true := by
  decide +kernel

private theorem band0_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 12 23210 24576 1378152196 31420909068512 35 1176000 = true := by
  decide +kernel

private theorem strip0 : Bands.Band plus4 minus4 fees4 0 147456 294912 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12288) (t:=13653) (u:=12)
      (by decide) (l:=147456) (h:=163836) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_0))
      (Bands.prune (j:=0) (k:=0) (s:=13653) (t:=15018) (u:=12)
      (by decide) (l:=163836) (h:=180216) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15018) (t:=16384) (u:=12)
      (by decide) (l:=180216) (h:=196608) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_2))
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17749) (u:=12)
      (by decide) (l:=196608) (h:=212988) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17749) (t:=19114) (u:=12)
      (by decide) (l:=212988) (h:=229368) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_4))
      (Bands.prune (j:=0) (k:=0) (s:=19114) (t:=20480) (u:=12)
      (by decide) (l:=229368) (h:=245760) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21845) (u:=12)
      (by decide) (l:=245760) (h:=262140) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21845) (t:=23210) (u:=12)
      (by decide) (l:=262140) (h:=278520) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_7))
      (Bands.prune (j:=0) (k:=0) (s:=23210) (t:=24576) (u:=12)
      (by decide) (l:=278520) (h:=294912) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_8))))))

theorem wide0 : Bands.Band plus4 minus4 fees4 0 147456 294912 :=
  strip0

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25fFloor
