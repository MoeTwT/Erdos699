module

public import Erdos699.EightOrd0162Rank23s52Weights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate579x :
    Bands.exactRates (plus4.take 579) = true := by
  decide +kernel

private theorem minus4Rate577x :
    Bands.exactRates (minus4.take 577) = true := by
  decide +kernel

private theorem reduced8 :
    Fast6.ready (Bands.reduced plus4 minus4 579 577)
      (Bands.reduced minus4 plus4 577 579) 309059076 22817317191407 2255882 = true := by
  decide +kernel

private theorem band8_0 :
    Fast6.band (Bands.reduced plus4 minus4 579 577)
      (Bands.reduced minus4 plus4 577 579) fees4
      ((minus4.take 577).map Term.w).sum 62 4096 15360 16756 309059076 22817317191407 36 2255882 = true := by
  decide +kernel

private theorem band8_1 :
    Fast6.band (Bands.reduced plus4 minus4 579 577)
      (Bands.reduced minus4 plus4 577 579) fees4
      ((minus4.take 577).map Term.w).sum 62 4096 16756 18152 309059076 22817317191407 36 2255882 = true := by
  decide +kernel

private theorem band8_2 :
    Fast6.band (Bands.reduced plus4 minus4 579 577)
      (Bands.reduced minus4 plus4 577 579) fees4
      ((minus4.take 577).map Term.w).sum 62 4096 18152 19549 309059076 22817317191407 36 2255882 = true := by
  decide +kernel

private theorem band8_3 :
    Fast6.band (Bands.reduced plus4 minus4 579 577)
      (Bands.reduced minus4 plus4 577 579) fees4
      ((minus4.take 577).map Term.w).sum 62 4096 19549 20945 309059076 22817317191407 36 2255882 = true := by
  decide +kernel

private theorem band8_4 :
    Fast6.band (Bands.reduced plus4 minus4 579 577)
      (Bands.reduced minus4 plus4 577 579) fees4
      ((minus4.take 577).map Term.w).sum 62 4096 20945 22341 309059076 22817317191407 36 2255882 = true := by
  decide +kernel

private theorem band8_5 :
    Fast6.band (Bands.reduced plus4 minus4 579 577)
      (Bands.reduced minus4 plus4 577 579) fees4
      ((minus4.take 577).map Term.w).sum 62 4096 22341 23738 309059076 22817317191407 36 2255882 = true := by
  decide +kernel

private theorem band8_6 :
    Fast6.band (Bands.reduced plus4 minus4 579 577)
      (Bands.reduced minus4 plus4 577 579) fees4
      ((minus4.take 577).map Term.w).sum 62 4096 23738 25134 309059076 22817317191407 36 2255882 = true := by
  decide +kernel

private theorem band8_7 :
    Fast6.band (Bands.reduced plus4 minus4 579 577)
      (Bands.reduced minus4 plus4 577 579) fees4
      ((minus4.take 577).map Term.w).sum 62 4096 25134 26530 309059076 22817317191407 36 2255882 = true := by
  decide +kernel

private theorem band8_8 :
    Fast6.band (Bands.reduced plus4 minus4 579 577)
      (Bands.reduced minus4 plus4 577 579) fees4
      ((minus4.take 577).map Term.w).sum 62 4096 26530 27927 309059076 22817317191407 36 2255882 = true := by
  decide +kernel

private theorem band8_9 :
    Fast6.band (Bands.reduced plus4 minus4 579 577)
      (Bands.reduced minus4 plus4 577 579) fees4
      ((minus4.take 577).map Term.w).sum 62 4096 27927 29323 309059076 22817317191407 36 2255882 = true := by
  decide +kernel

private theorem band8_10 :
    Fast6.band (Bands.reduced plus4 minus4 579 577)
      (Bands.reduced minus4 plus4 577 579) fees4
      ((minus4.take 577).map Term.w).sum 63 4096 29323 30720 309059076 22817317191407 37 2255882 = true := by
  decide +kernel

private theorem strip8 : Bands.Band plus4 minus4 fees4 0 62914560 125829120 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=579) (k:=577) (s:=15360) (t:=16756) (u:=4096)
      (by decide) (l:=62914560) (h:=68632576) rfl rfl plus4Rate579x minus4Rate577x
      (Fast6.endpoints reduced8 band8_0))
      (Bands.prune (j:=579) (k:=577) (s:=16756) (t:=18152) (u:=4096)
      (by decide) (l:=68632576) (h:=74350592) rfl rfl plus4Rate579x minus4Rate577x
      (Fast6.endpoints reduced8 band8_1)))
      (Bands.join
      (Bands.prune (j:=579) (k:=577) (s:=18152) (t:=19549) (u:=4096)
      (by decide) (l:=74350592) (h:=80072704) rfl rfl plus4Rate579x minus4Rate577x
      (Fast6.endpoints reduced8 band8_2))
      (Bands.join
      (Bands.prune (j:=579) (k:=577) (s:=19549) (t:=20945) (u:=4096)
      (by decide) (l:=80072704) (h:=85790720) rfl rfl plus4Rate579x minus4Rate577x
      (Fast6.endpoints reduced8 band8_3))
      (Bands.prune (j:=579) (k:=577) (s:=20945) (t:=22341) (u:=4096)
      (by decide) (l:=85790720) (h:=91508736) rfl rfl plus4Rate579x minus4Rate577x
      (Fast6.endpoints reduced8 band8_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=579) (k:=577) (s:=22341) (t:=23738) (u:=4096)
      (by decide) (l:=91508736) (h:=97230848) rfl rfl plus4Rate579x minus4Rate577x
      (Fast6.endpoints reduced8 band8_5))
      (Bands.join
      (Bands.prune (j:=579) (k:=577) (s:=23738) (t:=25134) (u:=4096)
      (by decide) (l:=97230848) (h:=102948864) rfl rfl plus4Rate579x minus4Rate577x
      (Fast6.endpoints reduced8 band8_6))
      (Bands.prune (j:=579) (k:=577) (s:=25134) (t:=26530) (u:=4096)
      (by decide) (l:=102948864) (h:=108666880) rfl rfl plus4Rate579x minus4Rate577x
      (Fast6.endpoints reduced8 band8_7))))
      (Bands.join
      (Bands.prune (j:=579) (k:=577) (s:=26530) (t:=27927) (u:=4096)
      (by decide) (l:=108666880) (h:=114388992) rfl rfl plus4Rate579x minus4Rate577x
      (Fast6.endpoints reduced8 band8_8))
      (Bands.join
      (Bands.prune (j:=579) (k:=577) (s:=27927) (t:=29323) (u:=4096)
      (by decide) (l:=114388992) (h:=120107008) rfl rfl plus4Rate579x minus4Rate577x
      (Fast6.endpoints reduced8 band8_9))
      (Bands.prune (j:=579) (k:=577) (s:=29323) (t:=30720) (u:=4096)
      (by decide) (l:=120107008) (h:=125829120) rfl rfl plus4Rate579x minus4Rate577x
      (Fast6.endpoints reduced8 band8_10))))))

theorem wide8 : Bands.Band plus4 minus4 fees4 0 62914560 125829120 :=
  strip8

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
