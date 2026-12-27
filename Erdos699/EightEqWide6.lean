module

public import Erdos699.EightEqWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.EqualFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate7x :
    Bands.exactRates (plus4.take 7) = true := by
  decide +kernel

private theorem minus4Rate0x :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced6 :
    Fast6.ready (Bands.reduced plus4 minus4 7 0)
      (Bands.reduced minus4 plus4 0 7) 2266189922 17676934929008 162027 = true := by
  decide +kernel

private theorem band6_0 :
    Fast6.band (Bands.reduced plus4 minus4 7 0)
      (Bands.reduced minus4 plus4 0 7) fees4
      ((minus4.take 0).map Term.w).sum 51 256 6400 7680 2266189922 17676934929008 31 162027 = true := by
  decide +kernel

private theorem band6_1 :
    Fast6.band (Bands.reduced plus4 minus4 7 0)
      (Bands.reduced minus4 plus4 0 7) fees4
      ((minus4.take 0).map Term.w).sum 52 256 7680 8960 2266189922 17676934929008 31 162027 = true := by
  decide +kernel

private theorem band6_2 :
    Fast6.band (Bands.reduced plus4 minus4 7 0)
      (Bands.reduced minus4 plus4 0 7) fees4
      ((minus4.take 0).map Term.w).sum 52 256 8960 10240 2266189922 17676934929008 31 162027 = true := by
  decide +kernel

private theorem band6_3 :
    Fast6.band (Bands.reduced plus4 minus4 7 0)
      (Bands.reduced minus4 plus4 0 7) fees4
      ((minus4.take 0).map Term.w).sum 52 256 10240 11520 2266189922 17676934929008 31 162027 = true := by
  decide +kernel

private theorem band6_4 :
    Fast6.band (Bands.reduced plus4 minus4 7 0)
      (Bands.reduced minus4 plus4 0 7) fees4
      ((minus4.take 0).map Term.w).sum 52 256 11520 12800 2266189922 17676934929008 31 162027 = true := by
  decide +kernel

private theorem strip6 : Bands.Band plus4 minus4 fees4 0 1638400 3276800 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=7) (k:=0) (s:=6400) (t:=7680) (u:=256)
      (by decide) (l:=1638400) (h:=1966080) rfl rfl plus4Rate7x minus4Rate0x
      (Fast6.endpoints reduced6 band6_0))
      (Bands.prune (j:=7) (k:=0) (s:=7680) (t:=8960) (u:=256)
      (by decide) (l:=1966080) (h:=2293760) rfl rfl plus4Rate7x minus4Rate0x
      (Fast6.endpoints reduced6 band6_1)))
      (Bands.join
      (Bands.prune (j:=7) (k:=0) (s:=8960) (t:=10240) (u:=256)
      (by decide) (l:=2293760) (h:=2621440) rfl rfl plus4Rate7x minus4Rate0x
      (Fast6.endpoints reduced6 band6_2))
      (Bands.join
      (Bands.prune (j:=7) (k:=0) (s:=10240) (t:=11520) (u:=256)
      (by decide) (l:=2621440) (h:=2949120) rfl rfl plus4Rate7x minus4Rate0x
      (Fast6.endpoints reduced6 band6_3))
      (Bands.prune (j:=7) (k:=0) (s:=11520) (t:=12800) (u:=256)
      (by decide) (l:=2949120) (h:=3276800) rfl rfl plus4Rate7x minus4Rate0x
      (Fast6.endpoints reduced6 band6_4)))))

theorem wide6 : Bands.Band plus4 minus4 fees4 0 1638400 3276800 :=
  strip6

end Erdos699.Peaks.Eight.FourPoint.EqualFloor
