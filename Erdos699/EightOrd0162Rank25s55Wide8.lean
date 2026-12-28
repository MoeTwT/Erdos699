module

public import Erdos699.EightOrd0162Rank25s55Weights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s55Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate166x :
    Bands.exactRates (plus4.take 166) = true := by
  decide +kernel

private theorem minus4Rate214x :
    Bands.exactRates (minus4.take 214) = true := by
  decide +kernel

private theorem reduced8 :
    Fast6.ready (Bands.reduced plus4 minus4 166 214)
      (Bands.reduced minus4 plus4 214 166) 413382291 25897137294349 1176000 = true := by
  decide +kernel

private theorem band8_0 :
    Fast6.band (Bands.reduced plus4 minus4 166 214)
      (Bands.reduced minus4 plus4 214 166) fees4
      ((minus4.take 214).map Term.w).sum 59 3840 8192 9557 413382291 25897137294349 34 1176000 = true := by
  decide +kernel

private theorem band8_1 :
    Fast6.band (Bands.reduced plus4 minus4 166 214)
      (Bands.reduced minus4 plus4 214 166) fees4
      ((minus4.take 214).map Term.w).sum 59 3840 9557 10922 413382291 25897137294349 34 1176000 = true := by
  decide +kernel

private theorem band8_2 :
    Fast6.band (Bands.reduced plus4 minus4 166 214)
      (Bands.reduced minus4 plus4 214 166) fees4
      ((minus4.take 214).map Term.w).sum 59 3840 10922 12288 413382291 25897137294349 34 1176000 = true := by
  decide +kernel

private theorem band8_3 :
    Fast6.band (Bands.reduced plus4 minus4 166 214)
      (Bands.reduced minus4 plus4 214 166) fees4
      ((minus4.take 214).map Term.w).sum 59 3840 12288 13653 413382291 25897137294349 34 1176000 = true := by
  decide +kernel

private theorem band8_4 :
    Fast6.band (Bands.reduced plus4 minus4 166 214)
      (Bands.reduced minus4 plus4 214 166) fees4
      ((minus4.take 214).map Term.w).sum 60 3840 13653 15018 413382291 25897137294349 35 1176000 = true := by
  decide +kernel

private theorem band8_5 :
    Fast6.band (Bands.reduced plus4 minus4 166 214)
      (Bands.reduced minus4 plus4 214 166) fees4
      ((minus4.take 214).map Term.w).sum 60 3840 15018 16384 413382291 25897137294349 35 1176000 = true := by
  decide +kernel

private theorem strip8 : Bands.Band plus4 minus4 fees4 0 31457280 62914560 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=166) (k:=214) (s:=8192) (t:=9557) (u:=3840)
      (by decide) (l:=31457280) (h:=36698880) rfl rfl plus4Rate166x minus4Rate214x
      (Fast6.endpoints reduced8 band8_0))
      (Bands.join
      (Bands.prune (j:=166) (k:=214) (s:=9557) (t:=10922) (u:=3840)
      (by decide) (l:=36698880) (h:=41940480) rfl rfl plus4Rate166x minus4Rate214x
      (Fast6.endpoints reduced8 band8_1))
      (Bands.prune (j:=166) (k:=214) (s:=10922) (t:=12288) (u:=3840)
      (by decide) (l:=41940480) (h:=47185920) rfl rfl plus4Rate166x minus4Rate214x
      (Fast6.endpoints reduced8 band8_2))))
      (Bands.join
      (Bands.prune (j:=166) (k:=214) (s:=12288) (t:=13653) (u:=3840)
      (by decide) (l:=47185920) (h:=52427520) rfl rfl plus4Rate166x minus4Rate214x
      (Fast6.endpoints reduced8 band8_3))
      (Bands.join
      (Bands.prune (j:=166) (k:=214) (s:=13653) (t:=15018) (u:=3840)
      (by decide) (l:=52427520) (h:=57669120) rfl rfl plus4Rate166x minus4Rate214x
      (Fast6.endpoints reduced8 band8_4))
      (Bands.prune (j:=166) (k:=214) (s:=15018) (t:=16384) (u:=3840)
      (by decide) (l:=57669120) (h:=62914560) rfl rfl plus4Rate166x minus4Rate214x
      (Fast6.endpoints reduced8 band8_5)))))

theorem wide8 : Bands.Band plus4 minus4 fees4 0 31457280 62914560 :=
  strip8

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s55Floor
