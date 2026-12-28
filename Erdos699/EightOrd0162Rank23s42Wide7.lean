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

private theorem plus4Rate97x :
    Bands.exactRates (plus4.take 97) = true := by
  decide +kernel

private theorem minus4Rate127x :
    Bands.exactRates (minus4.take 127) = true := by
  decide +kernel

private theorem reduced7 :
    Fast6.ready (Bands.reduced plus4 minus4 97 127)
      (Bands.reduced minus4 plus4 127 97) 424774175 34030143546614 3565334 = true := by
  decide +kernel

private theorem band7_0 :
    Fast6.band (Bands.reduced plus4 minus4 97 127)
      (Bands.reduced minus4 plus4 127 97) fees4
      ((minus4.take 127).map Term.w).sum 60 2048 12288 13653 424774175 34030143546614 36 3565334 = true := by
  decide +kernel

private theorem band7_1 :
    Fast6.band (Bands.reduced plus4 minus4 97 127)
      (Bands.reduced minus4 plus4 127 97) fees4
      ((minus4.take 127).map Term.w).sum 60 2048 13653 15018 424774175 34030143546614 36 3565334 = true := by
  decide +kernel

private theorem band7_2 :
    Fast6.band (Bands.reduced plus4 minus4 97 127)
      (Bands.reduced minus4 plus4 127 97) fees4
      ((minus4.take 127).map Term.w).sum 61 2048 15018 16384 424774175 34030143546614 36 3565334 = true := by
  decide +kernel

private theorem band7_3 :
    Fast6.band (Bands.reduced plus4 minus4 97 127)
      (Bands.reduced minus4 plus4 127 97) fees4
      ((minus4.take 127).map Term.w).sum 61 2048 16384 17749 424774175 34030143546614 36 3565334 = true := by
  decide +kernel

private theorem band7_4 :
    Fast6.band (Bands.reduced plus4 minus4 97 127)
      (Bands.reduced minus4 plus4 127 97) fees4
      ((minus4.take 127).map Term.w).sum 61 2048 17749 19114 424774175 34030143546614 36 3565334 = true := by
  decide +kernel

private theorem band7_5 :
    Fast6.band (Bands.reduced plus4 minus4 97 127)
      (Bands.reduced minus4 plus4 127 97) fees4
      ((minus4.take 127).map Term.w).sum 62 2048 19114 20480 424774175 34030143546614 37 3565334 = true := by
  decide +kernel

private theorem band7_6 :
    Fast6.band (Bands.reduced plus4 minus4 97 127)
      (Bands.reduced minus4 plus4 127 97) fees4
      ((minus4.take 127).map Term.w).sum 62 2048 20480 21845 424774175 34030143546614 37 3565334 = true := by
  decide +kernel

private theorem band7_7 :
    Fast6.band (Bands.reduced plus4 minus4 97 127)
      (Bands.reduced minus4 plus4 127 97) fees4
      ((minus4.take 127).map Term.w).sum 62 2048 21845 23210 424774175 34030143546614 37 3565334 = true := by
  decide +kernel

private theorem band7_8 :
    Fast6.band (Bands.reduced plus4 minus4 97 127)
      (Bands.reduced minus4 plus4 127 97) fees4
      ((minus4.take 127).map Term.w).sum 62 2048 23210 24576 424774175 34030143546614 37 3565334 = true := by
  decide +kernel

private theorem strip7 : Bands.Band plus4 minus4 fees4 0 25165824 50331648 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=97) (k:=127) (s:=12288) (t:=13653) (u:=2048)
      (by decide) (l:=25165824) (h:=27961344) rfl rfl plus4Rate97x minus4Rate127x
      (Fast6.endpoints reduced7 band7_0))
      (Bands.prune (j:=97) (k:=127) (s:=13653) (t:=15018) (u:=2048)
      (by decide) (l:=27961344) (h:=30756864) rfl rfl plus4Rate97x minus4Rate127x
      (Fast6.endpoints reduced7 band7_1)))
      (Bands.join
      (Bands.prune (j:=97) (k:=127) (s:=15018) (t:=16384) (u:=2048)
      (by decide) (l:=30756864) (h:=33554432) rfl rfl plus4Rate97x minus4Rate127x
      (Fast6.endpoints reduced7 band7_2))
      (Bands.prune (j:=97) (k:=127) (s:=16384) (t:=17749) (u:=2048)
      (by decide) (l:=33554432) (h:=36349952) rfl rfl plus4Rate97x minus4Rate127x
      (Fast6.endpoints reduced7 band7_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=97) (k:=127) (s:=17749) (t:=19114) (u:=2048)
      (by decide) (l:=36349952) (h:=39145472) rfl rfl plus4Rate97x minus4Rate127x
      (Fast6.endpoints reduced7 band7_4))
      (Bands.prune (j:=97) (k:=127) (s:=19114) (t:=20480) (u:=2048)
      (by decide) (l:=39145472) (h:=41943040) rfl rfl plus4Rate97x minus4Rate127x
      (Fast6.endpoints reduced7 band7_5)))
      (Bands.join
      (Bands.prune (j:=97) (k:=127) (s:=20480) (t:=21845) (u:=2048)
      (by decide) (l:=41943040) (h:=44738560) rfl rfl plus4Rate97x minus4Rate127x
      (Fast6.endpoints reduced7 band7_6))
      (Bands.join
      (Bands.prune (j:=97) (k:=127) (s:=21845) (t:=23210) (u:=2048)
      (by decide) (l:=44738560) (h:=47534080) rfl rfl plus4Rate97x minus4Rate127x
      (Fast6.endpoints reduced7 band7_7))
      (Bands.prune (j:=97) (k:=127) (s:=23210) (t:=24576) (u:=2048)
      (by decide) (l:=47534080) (h:=50331648) rfl rfl plus4Rate97x minus4Rate127x
      (Fast6.endpoints reduced7 band7_8))))))

theorem wide7 : Bands.Band plus4 minus4 fees4 0 25165824 50331648 :=
  strip7

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s42Floor
