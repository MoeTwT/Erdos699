module

public import Erdos699.EightOrd0162Rank23s42Weights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s42Floor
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

private theorem reduced2 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 596065086 34232342778768 3565334 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 64 12288 13653 596065086 34232342778768 36 3565334 = true := by
  decide +kernel

private theorem band2_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 64 13653 15018 596065086 34232342778768 36 3565334 = true := by
  decide +kernel

private theorem band2_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 64 15018 16384 596065086 34232342778768 36 3565334 = true := by
  decide +kernel

private theorem band2_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 64 16384 17749 596065086 34232342778768 36 3565334 = true := by
  decide +kernel

private theorem band2_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 64 17749 19114 596065086 34232342778768 36 3565334 = true := by
  decide +kernel

private theorem band2_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 19114 20480 596065086 34232342778768 37 3565334 = true := by
  decide +kernel

private theorem band2_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 20480 21845 596065086 34232342778768 37 3565334 = true := by
  decide +kernel

private theorem band2_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 21845 23210 596065086 34232342778768 37 3565334 = true := by
  decide +kernel

private theorem band2_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 23210 24576 596065086 34232342778768 37 3565334 = true := by
  decide +kernel

private theorem strip2 : Bands.Band plus4 minus4 fees4 0 786432 1572864 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12288) (t:=13653) (u:=64)
      (by decide) (l:=786432) (h:=873792) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_0))
      (Bands.prune (j:=0) (k:=0) (s:=13653) (t:=15018) (u:=64)
      (by decide) (l:=873792) (h:=961152) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15018) (t:=16384) (u:=64)
      (by decide) (l:=961152) (h:=1048576) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_2))
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17749) (u:=64)
      (by decide) (l:=1048576) (h:=1135936) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17749) (t:=19114) (u:=64)
      (by decide) (l:=1135936) (h:=1223296) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_4))
      (Bands.prune (j:=0) (k:=0) (s:=19114) (t:=20480) (u:=64)
      (by decide) (l:=1223296) (h:=1310720) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21845) (u:=64)
      (by decide) (l:=1310720) (h:=1398080) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21845) (t:=23210) (u:=64)
      (by decide) (l:=1398080) (h:=1485440) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_7))
      (Bands.prune (j:=0) (k:=0) (s:=23210) (t:=24576) (u:=64)
      (by decide) (l:=1485440) (h:=1572864) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_8))))))

theorem wide2 : Bands.Band plus4 minus4 fees4 0 786432 1572864 :=
  strip2

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s42Floor
