module

public import Erdos699.EightOrd0162Rank23s46Weights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s46Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate163x :
    Bands.exactRates (plus4.take 163) = true := by
  decide +kernel

private theorem minus4Rate230x :
    Bands.exactRates (minus4.take 230) = true := by
  decide +kernel

private theorem reduced7 :
    Fast6.ready (Bands.reduced plus4 minus4 163 230)
      (Bands.reduced minus4 plus4 230 163) 429833420 12964082154593 1176000 = true := by
  decide +kernel

private theorem band7_0 :
    Fast6.band (Bands.reduced plus4 minus4 163 230)
      (Bands.reduced minus4 plus4 230 163) fees4
      ((minus4.take 230).map Term.w).sum 58 1536 12288 13653 429833420 12964082154593 34 1176000 = true := by
  decide +kernel

private theorem band7_1 :
    Fast6.band (Bands.reduced plus4 minus4 163 230)
      (Bands.reduced minus4 plus4 230 163) fees4
      ((minus4.take 230).map Term.w).sum 59 1536 13653 15018 429833420 12964082154593 35 1176000 = true := by
  decide +kernel

private theorem band7_2 :
    Fast6.band (Bands.reduced plus4 minus4 163 230)
      (Bands.reduced minus4 plus4 230 163) fees4
      ((minus4.take 230).map Term.w).sum 59 1536 15018 16384 429833420 12964082154593 35 1176000 = true := by
  decide +kernel

private theorem band7_3 :
    Fast6.band (Bands.reduced plus4 minus4 163 230)
      (Bands.reduced minus4 plus4 230 163) fees4
      ((minus4.take 230).map Term.w).sum 59 1536 16384 17749 429833420 12964082154593 35 1176000 = true := by
  decide +kernel

private theorem band7_4 :
    Fast6.band (Bands.reduced plus4 minus4 163 230)
      (Bands.reduced minus4 plus4 230 163) fees4
      ((minus4.take 230).map Term.w).sum 59 1536 17749 19114 429833420 12964082154593 35 1176000 = true := by
  decide +kernel

private theorem band7_5 :
    Fast6.band (Bands.reduced plus4 minus4 163 230)
      (Bands.reduced minus4 plus4 230 163) fees4
      ((minus4.take 230).map Term.w).sum 59 1536 19114 20480 429833420 12964082154593 35 1176000 = true := by
  decide +kernel

private theorem band7_6 :
    Fast6.band (Bands.reduced plus4 minus4 163 230)
      (Bands.reduced minus4 plus4 230 163) fees4
      ((minus4.take 230).map Term.w).sum 59 1536 20480 21845 429833420 12964082154593 35 1176000 = true := by
  decide +kernel

private theorem band7_7 :
    Fast6.band (Bands.reduced plus4 minus4 163 230)
      (Bands.reduced minus4 plus4 230 163) fees4
      ((minus4.take 230).map Term.w).sum 60 1536 21845 23210 429833420 12964082154593 35 1176000 = true := by
  decide +kernel

private theorem band7_8 :
    Fast6.band (Bands.reduced plus4 minus4 163 230)
      (Bands.reduced minus4 plus4 230 163) fees4
      ((minus4.take 230).map Term.w).sum 60 1536 23210 24576 429833420 12964082154593 35 1176000 = true := by
  decide +kernel

private theorem strip7 : Bands.Band plus4 minus4 fees4 0 18874368 37748736 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=163) (k:=230) (s:=12288) (t:=13653) (u:=1536)
      (by decide) (l:=18874368) (h:=20971008) rfl rfl plus4Rate163x minus4Rate230x
      (Fast6.endpoints reduced7 band7_0))
      (Bands.prune (j:=163) (k:=230) (s:=13653) (t:=15018) (u:=1536)
      (by decide) (l:=20971008) (h:=23067648) rfl rfl plus4Rate163x minus4Rate230x
      (Fast6.endpoints reduced7 band7_1)))
      (Bands.join
      (Bands.prune (j:=163) (k:=230) (s:=15018) (t:=16384) (u:=1536)
      (by decide) (l:=23067648) (h:=25165824) rfl rfl plus4Rate163x minus4Rate230x
      (Fast6.endpoints reduced7 band7_2))
      (Bands.prune (j:=163) (k:=230) (s:=16384) (t:=17749) (u:=1536)
      (by decide) (l:=25165824) (h:=27262464) rfl rfl plus4Rate163x minus4Rate230x
      (Fast6.endpoints reduced7 band7_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=163) (k:=230) (s:=17749) (t:=19114) (u:=1536)
      (by decide) (l:=27262464) (h:=29359104) rfl rfl plus4Rate163x minus4Rate230x
      (Fast6.endpoints reduced7 band7_4))
      (Bands.prune (j:=163) (k:=230) (s:=19114) (t:=20480) (u:=1536)
      (by decide) (l:=29359104) (h:=31457280) rfl rfl plus4Rate163x minus4Rate230x
      (Fast6.endpoints reduced7 band7_5)))
      (Bands.join
      (Bands.prune (j:=163) (k:=230) (s:=20480) (t:=21845) (u:=1536)
      (by decide) (l:=31457280) (h:=33553920) rfl rfl plus4Rate163x minus4Rate230x
      (Fast6.endpoints reduced7 band7_6))
      (Bands.join
      (Bands.prune (j:=163) (k:=230) (s:=21845) (t:=23210) (u:=1536)
      (by decide) (l:=33553920) (h:=35650560) rfl rfl plus4Rate163x minus4Rate230x
      (Fast6.endpoints reduced7 band7_7))
      (Bands.prune (j:=163) (k:=230) (s:=23210) (t:=24576) (u:=1536)
      (by decide) (l:=35650560) (h:=37748736) rfl rfl plus4Rate163x minus4Rate230x
      (Fast6.endpoints reduced7 band7_8))))))

theorem wide7 : Bands.Band plus4 minus4 fees4 0 18874368 37748736 :=
  strip7

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s46Floor
