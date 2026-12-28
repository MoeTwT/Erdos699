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

private theorem plus4Rate958x :
    Bands.exactRates (plus4.take 958) = true := by
  decide +kernel

private theorem minus4Rate1008x :
    Bands.exactRates (minus4.take 1008) = true := by
  decide +kernel

private theorem reduced10 :
    Fast6.ready (Bands.reduced plus4 minus4 958 1008)
      (Bands.reduced minus4 plus4 1008 958) 217067006 43886878269372 3600000 = true := by
  decide +kernel

private theorem band10_0 :
    Fast6.band (Bands.reduced plus4 minus4 958 1008)
      (Bands.reduced minus4 plus4 1008 958) fees4
      ((minus4.take 1008).map Term.w).sum 64 18432 16384 17873 217067006 43886878269372 36 3600000 = true := by
  decide +kernel

private theorem band10_1 :
    Fast6.band (Bands.reduced plus4 minus4 958 1008)
      (Bands.reduced minus4 plus4 1008 958) fees4
      ((minus4.take 1008).map Term.w).sum 65 18432 17873 19362 217067006 43886878269372 37 3600000 = true := by
  decide +kernel

private theorem band10_2 :
    Fast6.band (Bands.reduced plus4 minus4 958 1008)
      (Bands.reduced minus4 plus4 1008 958) fees4
      ((minus4.take 1008).map Term.w).sum 65 18432 19362 20852 217067006 43886878269372 37 3600000 = true := by
  decide +kernel

private theorem band10_3 :
    Fast6.band (Bands.reduced plus4 minus4 958 1008)
      (Bands.reduced minus4 plus4 1008 958) fees4
      ((minus4.take 1008).map Term.w).sum 65 18432 20852 22341 217067006 43886878269372 37 3600000 = true := by
  decide +kernel

private theorem band10_4 :
    Fast6.band (Bands.reduced plus4 minus4 958 1008)
      (Bands.reduced minus4 plus4 1008 958) fees4
      ((minus4.take 1008).map Term.w).sum 65 18432 22341 23831 217067006 43886878269372 37 3600000 = true := by
  decide +kernel

private theorem band10_5 :
    Fast6.band (Bands.reduced plus4 minus4 958 1008)
      (Bands.reduced minus4 plus4 1008 958) fees4
      ((minus4.take 1008).map Term.w).sum 65 18432 23831 25320 217067006 43886878269372 37 3600000 = true := by
  decide +kernel

private theorem band10_6 :
    Fast6.band (Bands.reduced plus4 minus4 958 1008)
      (Bands.reduced minus4 plus4 1008 958) fees4
      ((minus4.take 1008).map Term.w).sum 65 18432 25320 26810 217067006 43886878269372 37 3600000 = true := by
  decide +kernel

private theorem band10_7 :
    Fast6.band (Bands.reduced plus4 minus4 958 1008)
      (Bands.reduced minus4 plus4 1008 958) fees4
      ((minus4.take 1008).map Term.w).sum 65 18432 26810 28299 217067006 43886878269372 37 3600000 = true := by
  decide +kernel

private theorem band10_8 :
    Fast6.band (Bands.reduced plus4 minus4 958 1008)
      (Bands.reduced minus4 plus4 1008 958) fees4
      ((minus4.take 1008).map Term.w).sum 66 18432 28299 29789 217067006 43886878269372 37 3600000 = true := by
  decide +kernel

private theorem band10_9 :
    Fast6.band (Bands.reduced plus4 minus4 958 1008)
      (Bands.reduced minus4 plus4 1008 958) fees4
      ((minus4.take 1008).map Term.w).sum 66 18432 29789 31278 217067006 43886878269372 37 3600000 = true := by
  decide +kernel

private theorem band10_10 :
    Fast6.band (Bands.reduced plus4 minus4 958 1008)
      (Bands.reduced minus4 plus4 1008 958) fees4
      ((minus4.take 1008).map Term.w).sum 66 18432 31278 32768 217067006 43886878269372 37 3600000 = true := by
  decide +kernel

private theorem strip10 : Bands.Band plus4 minus4 fees4 0 301989888 603979776 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=958) (k:=1008) (s:=16384) (t:=17873) (u:=18432)
      (by decide) (l:=301989888) (h:=329435136) rfl rfl plus4Rate958x minus4Rate1008x
      (Fast6.endpoints reduced10 band10_0))
      (Bands.prune (j:=958) (k:=1008) (s:=17873) (t:=19362) (u:=18432)
      (by decide) (l:=329435136) (h:=356880384) rfl rfl plus4Rate958x minus4Rate1008x
      (Fast6.endpoints reduced10 band10_1)))
      (Bands.join
      (Bands.prune (j:=958) (k:=1008) (s:=19362) (t:=20852) (u:=18432)
      (by decide) (l:=356880384) (h:=384344064) rfl rfl plus4Rate958x minus4Rate1008x
      (Fast6.endpoints reduced10 band10_2))
      (Bands.join
      (Bands.prune (j:=958) (k:=1008) (s:=20852) (t:=22341) (u:=18432)
      (by decide) (l:=384344064) (h:=411789312) rfl rfl plus4Rate958x minus4Rate1008x
      (Fast6.endpoints reduced10 band10_3))
      (Bands.prune (j:=958) (k:=1008) (s:=22341) (t:=23831) (u:=18432)
      (by decide) (l:=411789312) (h:=439252992) rfl rfl plus4Rate958x minus4Rate1008x
      (Fast6.endpoints reduced10 band10_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=958) (k:=1008) (s:=23831) (t:=25320) (u:=18432)
      (by decide) (l:=439252992) (h:=466698240) rfl rfl plus4Rate958x minus4Rate1008x
      (Fast6.endpoints reduced10 band10_5))
      (Bands.join
      (Bands.prune (j:=958) (k:=1008) (s:=25320) (t:=26810) (u:=18432)
      (by decide) (l:=466698240) (h:=494161920) rfl rfl plus4Rate958x minus4Rate1008x
      (Fast6.endpoints reduced10 band10_6))
      (Bands.prune (j:=958) (k:=1008) (s:=26810) (t:=28299) (u:=18432)
      (by decide) (l:=494161920) (h:=521607168) rfl rfl plus4Rate958x minus4Rate1008x
      (Fast6.endpoints reduced10 band10_7))))
      (Bands.join
      (Bands.prune (j:=958) (k:=1008) (s:=28299) (t:=29789) (u:=18432)
      (by decide) (l:=521607168) (h:=549070848) rfl rfl plus4Rate958x minus4Rate1008x
      (Fast6.endpoints reduced10 band10_8))
      (Bands.join
      (Bands.prune (j:=958) (k:=1008) (s:=29789) (t:=31278) (u:=18432)
      (by decide) (l:=549070848) (h:=576516096) rfl rfl plus4Rate958x minus4Rate1008x
      (Fast6.endpoints reduced10 band10_9))
      (Bands.prune (j:=958) (k:=1008) (s:=31278) (t:=32768) (u:=18432)
      (by decide) (l:=576516096) (h:=603979776) rfl rfl plus4Rate958x minus4Rate1008x
      (Fast6.endpoints reduced10 band10_10))))))

theorem wide10 : Bands.Band plus4 minus4 fees4 0 301989888 603979776 :=
  strip10

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
