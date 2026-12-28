module

public import Erdos699.EightOrd0162Rank25s48Weights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate70x :
    Bands.exactRates (plus4.take 70) = true := by
  decide +kernel

private theorem minus4Rate79x :
    Bands.exactRates (minus4.take 79) = true := by
  decide +kernel

private theorem reduced7 :
    Fast6.ready (Bands.reduced plus4 minus4 70 79)
      (Bands.reduced minus4 plus4 79 70) 575155519 46393922840892 3600000 = true := by
  decide +kernel

private theorem band7_0 :
    Fast6.band (Bands.reduced plus4 minus4 70 79)
      (Bands.reduced minus4 plus4 79 70) fees4
      ((minus4.take 79).map Term.w).sum 61 2304 16384 17873 575155519 46393922840892 36 3600000 = true := by
  decide +kernel

private theorem band7_1 :
    Fast6.band (Bands.reduced plus4 minus4 70 79)
      (Bands.reduced minus4 plus4 79 70) fees4
      ((minus4.take 79).map Term.w).sum 62 2304 17873 19362 575155519 46393922840892 37 3600000 = true := by
  decide +kernel

private theorem band7_2 :
    Fast6.band (Bands.reduced plus4 minus4 70 79)
      (Bands.reduced minus4 plus4 79 70) fees4
      ((minus4.take 79).map Term.w).sum 62 2304 19362 20852 575155519 46393922840892 37 3600000 = true := by
  decide +kernel

private theorem band7_3 :
    Fast6.band (Bands.reduced plus4 minus4 70 79)
      (Bands.reduced minus4 plus4 79 70) fees4
      ((minus4.take 79).map Term.w).sum 62 2304 20852 22341 575155519 46393922840892 37 3600000 = true := by
  decide +kernel

private theorem band7_4 :
    Fast6.band (Bands.reduced plus4 minus4 70 79)
      (Bands.reduced minus4 plus4 79 70) fees4
      ((minus4.take 79).map Term.w).sum 62 2304 22341 23831 575155519 46393922840892 37 3600000 = true := by
  decide +kernel

private theorem band7_5 :
    Fast6.band (Bands.reduced plus4 minus4 70 79)
      (Bands.reduced minus4 plus4 79 70) fees4
      ((minus4.take 79).map Term.w).sum 62 2304 23831 25320 575155519 46393922840892 37 3600000 = true := by
  decide +kernel

private theorem band7_6 :
    Fast6.band (Bands.reduced plus4 minus4 70 79)
      (Bands.reduced minus4 plus4 79 70) fees4
      ((minus4.take 79).map Term.w).sum 62 2304 25320 26810 575155519 46393922840892 37 3600000 = true := by
  decide +kernel

private theorem band7_7 :
    Fast6.band (Bands.reduced plus4 minus4 70 79)
      (Bands.reduced minus4 plus4 79 70) fees4
      ((minus4.take 79).map Term.w).sum 62 2304 26810 28299 575155519 46393922840892 37 3600000 = true := by
  decide +kernel

private theorem band7_8 :
    Fast6.band (Bands.reduced plus4 minus4 70 79)
      (Bands.reduced minus4 plus4 79 70) fees4
      ((minus4.take 79).map Term.w).sum 63 2304 28299 29789 575155519 46393922840892 37 3600000 = true := by
  decide +kernel

private theorem band7_9 :
    Fast6.band (Bands.reduced plus4 minus4 70 79)
      (Bands.reduced minus4 plus4 79 70) fees4
      ((minus4.take 79).map Term.w).sum 63 2304 29789 31278 575155519 46393922840892 37 3600000 = true := by
  decide +kernel

private theorem band7_10 :
    Fast6.band (Bands.reduced plus4 minus4 70 79)
      (Bands.reduced minus4 plus4 79 70) fees4
      ((minus4.take 79).map Term.w).sum 63 2304 31278 32768 575155519 46393922840892 37 3600000 = true := by
  decide +kernel

private theorem strip7 : Bands.Band plus4 minus4 fees4 0 37748736 75497472 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=70) (k:=79) (s:=16384) (t:=17873) (u:=2304)
      (by decide) (l:=37748736) (h:=41179392) rfl rfl plus4Rate70x minus4Rate79x
      (Fast6.endpoints reduced7 band7_0))
      (Bands.prune (j:=70) (k:=79) (s:=17873) (t:=19362) (u:=2304)
      (by decide) (l:=41179392) (h:=44610048) rfl rfl plus4Rate70x minus4Rate79x
      (Fast6.endpoints reduced7 band7_1)))
      (Bands.join
      (Bands.prune (j:=70) (k:=79) (s:=19362) (t:=20852) (u:=2304)
      (by decide) (l:=44610048) (h:=48043008) rfl rfl plus4Rate70x minus4Rate79x
      (Fast6.endpoints reduced7 band7_2))
      (Bands.join
      (Bands.prune (j:=70) (k:=79) (s:=20852) (t:=22341) (u:=2304)
      (by decide) (l:=48043008) (h:=51473664) rfl rfl plus4Rate70x minus4Rate79x
      (Fast6.endpoints reduced7 band7_3))
      (Bands.prune (j:=70) (k:=79) (s:=22341) (t:=23831) (u:=2304)
      (by decide) (l:=51473664) (h:=54906624) rfl rfl plus4Rate70x minus4Rate79x
      (Fast6.endpoints reduced7 band7_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=70) (k:=79) (s:=23831) (t:=25320) (u:=2304)
      (by decide) (l:=54906624) (h:=58337280) rfl rfl plus4Rate70x minus4Rate79x
      (Fast6.endpoints reduced7 band7_5))
      (Bands.join
      (Bands.prune (j:=70) (k:=79) (s:=25320) (t:=26810) (u:=2304)
      (by decide) (l:=58337280) (h:=61770240) rfl rfl plus4Rate70x minus4Rate79x
      (Fast6.endpoints reduced7 band7_6))
      (Bands.prune (j:=70) (k:=79) (s:=26810) (t:=28299) (u:=2304)
      (by decide) (l:=61770240) (h:=65200896) rfl rfl plus4Rate70x minus4Rate79x
      (Fast6.endpoints reduced7 band7_7))))
      (Bands.join
      (Bands.prune (j:=70) (k:=79) (s:=28299) (t:=29789) (u:=2304)
      (by decide) (l:=65200896) (h:=68633856) rfl rfl plus4Rate70x minus4Rate79x
      (Fast6.endpoints reduced7 band7_8))
      (Bands.join
      (Bands.prune (j:=70) (k:=79) (s:=29789) (t:=31278) (u:=2304)
      (by decide) (l:=68633856) (h:=72064512) rfl rfl plus4Rate70x minus4Rate79x
      (Fast6.endpoints reduced7 band7_9))
      (Bands.prune (j:=70) (k:=79) (s:=31278) (t:=32768) (u:=2304)
      (by decide) (l:=72064512) (h:=75497472) rfl rfl plus4Rate70x minus4Rate79x
      (Fast6.endpoints reduced7 band7_10))))))

theorem wide7 : Bands.Band plus4 minus4 fees4 0 37748736 75497472 :=
  strip7

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
