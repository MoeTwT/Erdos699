module

public import Erdos699.EightP27bWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27bFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate0x :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0x :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced5 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 718334518 14502108001305 1171792 = true := by
  decide +kernel

private theorem band5_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 64 9600 10971 718334518 14502108001305 34 1171792 = true := by
  decide +kernel

private theorem band5_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 64 10971 12342 718334518 14502108001305 34 1171792 = true := by
  decide +kernel

private theorem band5_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 64 12342 13714 718334518 14502108001305 34 1171792 = true := by
  decide +kernel

private theorem band5_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 64 13714 15085 718334518 14502108001305 35 1171792 = true := by
  decide +kernel

private theorem band5_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 64 15085 16457 718334518 14502108001305 35 1171792 = true := by
  decide +kernel

private theorem band5_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 64 16457 17828 718334518 14502108001305 35 1171792 = true := by
  decide +kernel

private theorem band5_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 64 17828 19200 718334518 14502108001305 35 1171792 = true := by
  decide +kernel

private theorem strip5 : Bands.Band plus4 minus4 fees4 0 614400 1228800 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=9600) (t:=10971) (u:=64)
      (by decide) (l:=614400) (h:=702144) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=10971) (t:=12342) (u:=64)
      (by decide) (l:=702144) (h:=789888) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_1))
      (Bands.prune (j:=0) (k:=0) (s:=12342) (t:=13714) (u:=64)
      (by decide) (l:=789888) (h:=877696) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=13714) (t:=15085) (u:=64)
      (by decide) (l:=877696) (h:=965440) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_3))
      (Bands.prune (j:=0) (k:=0) (s:=15085) (t:=16457) (u:=64)
      (by decide) (l:=965440) (h:=1053248) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_4)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=16457) (t:=17828) (u:=64)
      (by decide) (l:=1053248) (h:=1140992) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_5))
      (Bands.prune (j:=0) (k:=0) (s:=17828) (t:=19200) (u:=64)
      (by decide) (l:=1140992) (h:=1228800) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_6)))))

theorem wide5 : Bands.Band plus4 minus4 fees4 0 614400 1228800 :=
  strip5

end Erdos699.Peaks.Eight.FourPoint.P27bFloor
