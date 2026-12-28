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

private theorem plus4Rate1407x :
    Bands.exactRates (plus4.take 1407) = true := by
  decide +kernel

private theorem minus4Rate1352x :
    Bands.exactRates (minus4.take 1352) = true := by
  decide +kernel

private theorem reduced11 :
    Fast6.ready (Bands.reduced plus4 minus4 1407 1352)
      (Bands.reduced minus4 plus4 1352 1407) 142356932 41899470887077 3600000 = true := by
  decide +kernel

private theorem band11_0 :
    Fast6.band (Bands.reduced plus4 minus4 1407 1352)
      (Bands.reduced minus4 plus4 1352 1407) fees4
      ((minus4.take 1352).map Term.w).sum 65 36864 16384 17873 142356932 41899470887077 36 3600000 = true := by
  decide +kernel

private theorem band11_1 :
    Fast6.band (Bands.reduced plus4 minus4 1407 1352)
      (Bands.reduced minus4 plus4 1352 1407) fees4
      ((minus4.take 1352).map Term.w).sum 66 36864 17873 19362 142356932 41899470887077 37 3600000 = true := by
  decide +kernel

private theorem band11_2 :
    Fast6.band (Bands.reduced plus4 minus4 1407 1352)
      (Bands.reduced minus4 plus4 1352 1407) fees4
      ((minus4.take 1352).map Term.w).sum 66 36864 19362 20852 142356932 41899470887077 37 3600000 = true := by
  decide +kernel

private theorem band11_3 :
    Fast6.band (Bands.reduced plus4 minus4 1407 1352)
      (Bands.reduced minus4 plus4 1352 1407) fees4
      ((minus4.take 1352).map Term.w).sum 66 36864 20852 22341 142356932 41899470887077 37 3600000 = true := by
  decide +kernel

private theorem band11_4 :
    Fast6.band (Bands.reduced plus4 minus4 1407 1352)
      (Bands.reduced minus4 plus4 1352 1407) fees4
      ((minus4.take 1352).map Term.w).sum 66 36864 22341 23831 142356932 41899470887077 37 3600000 = true := by
  decide +kernel

private theorem band11_5 :
    Fast6.band (Bands.reduced plus4 minus4 1407 1352)
      (Bands.reduced minus4 plus4 1352 1407) fees4
      ((minus4.take 1352).map Term.w).sum 66 36864 23831 25320 142356932 41899470887077 37 3600000 = true := by
  decide +kernel

private theorem band11_6 :
    Fast6.band (Bands.reduced plus4 minus4 1407 1352)
      (Bands.reduced minus4 plus4 1352 1407) fees4
      ((minus4.take 1352).map Term.w).sum 66 36864 25320 26810 142356932 41899470887077 37 3600000 = true := by
  decide +kernel

private theorem band11_7 :
    Fast6.band (Bands.reduced plus4 minus4 1407 1352)
      (Bands.reduced minus4 plus4 1352 1407) fees4
      ((minus4.take 1352).map Term.w).sum 66 36864 26810 28299 142356932 41899470887077 37 3600000 = true := by
  decide +kernel

private theorem band11_8 :
    Fast6.band (Bands.reduced plus4 minus4 1407 1352)
      (Bands.reduced minus4 plus4 1352 1407) fees4
      ((minus4.take 1352).map Term.w).sum 67 36864 28299 29789 142356932 41899470887077 37 3600000 = true := by
  decide +kernel

private theorem band11_9 :
    Fast6.band (Bands.reduced plus4 minus4 1407 1352)
      (Bands.reduced minus4 plus4 1352 1407) fees4
      ((minus4.take 1352).map Term.w).sum 67 36864 29789 31278 142356932 41899470887077 37 3600000 = true := by
  decide +kernel

private theorem band11_10 :
    Fast6.band (Bands.reduced plus4 minus4 1407 1352)
      (Bands.reduced minus4 plus4 1352 1407) fees4
      ((minus4.take 1352).map Term.w).sum 67 36864 31278 32768 142356932 41899470887077 37 3600000 = true := by
  decide +kernel

private theorem strip11 : Bands.Band plus4 minus4 fees4 0 603979776 1207959552 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1407) (k:=1352) (s:=16384) (t:=17873) (u:=36864)
      (by decide) (l:=603979776) (h:=658870272) rfl rfl plus4Rate1407x minus4Rate1352x
      (Fast6.endpoints reduced11 band11_0))
      (Bands.prune (j:=1407) (k:=1352) (s:=17873) (t:=19362) (u:=36864)
      (by decide) (l:=658870272) (h:=713760768) rfl rfl plus4Rate1407x minus4Rate1352x
      (Fast6.endpoints reduced11 band11_1)))
      (Bands.join
      (Bands.prune (j:=1407) (k:=1352) (s:=19362) (t:=20852) (u:=36864)
      (by decide) (l:=713760768) (h:=768688128) rfl rfl plus4Rate1407x minus4Rate1352x
      (Fast6.endpoints reduced11 band11_2))
      (Bands.join
      (Bands.prune (j:=1407) (k:=1352) (s:=20852) (t:=22341) (u:=36864)
      (by decide) (l:=768688128) (h:=823578624) rfl rfl plus4Rate1407x minus4Rate1352x
      (Fast6.endpoints reduced11 band11_3))
      (Bands.prune (j:=1407) (k:=1352) (s:=22341) (t:=23831) (u:=36864)
      (by decide) (l:=823578624) (h:=878505984) rfl rfl plus4Rate1407x minus4Rate1352x
      (Fast6.endpoints reduced11 band11_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1407) (k:=1352) (s:=23831) (t:=25320) (u:=36864)
      (by decide) (l:=878505984) (h:=933396480) rfl rfl plus4Rate1407x minus4Rate1352x
      (Fast6.endpoints reduced11 band11_5))
      (Bands.join
      (Bands.prune (j:=1407) (k:=1352) (s:=25320) (t:=26810) (u:=36864)
      (by decide) (l:=933396480) (h:=988323840) rfl rfl plus4Rate1407x minus4Rate1352x
      (Fast6.endpoints reduced11 band11_6))
      (Bands.prune (j:=1407) (k:=1352) (s:=26810) (t:=28299) (u:=36864)
      (by decide) (l:=988323840) (h:=1043214336) rfl rfl plus4Rate1407x minus4Rate1352x
      (Fast6.endpoints reduced11 band11_7))))
      (Bands.join
      (Bands.prune (j:=1407) (k:=1352) (s:=28299) (t:=29789) (u:=36864)
      (by decide) (l:=1043214336) (h:=1098141696) rfl rfl plus4Rate1407x minus4Rate1352x
      (Fast6.endpoints reduced11 band11_8))
      (Bands.join
      (Bands.prune (j:=1407) (k:=1352) (s:=29789) (t:=31278) (u:=36864)
      (by decide) (l:=1098141696) (h:=1153032192) rfl rfl plus4Rate1407x minus4Rate1352x
      (Fast6.endpoints reduced11 band11_9))
      (Bands.prune (j:=1407) (k:=1352) (s:=31278) (t:=32768) (u:=36864)
      (by decide) (l:=1153032192) (h:=1207959552) rfl rfl plus4Rate1407x minus4Rate1352x
      (Fast6.endpoints reduced11 band11_10))))))

theorem wide11 : Bands.Band plus4 minus4 fees4 0 603979776 1207959552 :=
  strip11

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
