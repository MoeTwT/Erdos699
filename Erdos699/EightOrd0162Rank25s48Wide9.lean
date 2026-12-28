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

private theorem plus4Rate553x :
    Bands.exactRates (plus4.take 553) = true := by
  decide +kernel

private theorem minus4Rate587x :
    Bands.exactRates (minus4.take 587) = true := by
  decide +kernel

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 553 587)
      (Bands.reduced minus4 plus4 587 553) 328490509 45215775346616 3600000 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 553 587)
      (Bands.reduced minus4 plus4 587 553) fees4
      ((minus4.take 587).map Term.w).sum 63 9216 16384 17873 328490509 45215775346616 36 3600000 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 553 587)
      (Bands.reduced minus4 plus4 587 553) fees4
      ((minus4.take 587).map Term.w).sum 64 9216 17873 19362 328490509 45215775346616 37 3600000 = true := by
  decide +kernel

private theorem band9_2 :
    Fast6.band (Bands.reduced plus4 minus4 553 587)
      (Bands.reduced minus4 plus4 587 553) fees4
      ((minus4.take 587).map Term.w).sum 64 9216 19362 20852 328490509 45215775346616 37 3600000 = true := by
  decide +kernel

private theorem band9_3 :
    Fast6.band (Bands.reduced plus4 minus4 553 587)
      (Bands.reduced minus4 plus4 587 553) fees4
      ((minus4.take 587).map Term.w).sum 64 9216 20852 22341 328490509 45215775346616 37 3600000 = true := by
  decide +kernel

private theorem band9_4 :
    Fast6.band (Bands.reduced plus4 minus4 553 587)
      (Bands.reduced minus4 plus4 587 553) fees4
      ((minus4.take 587).map Term.w).sum 64 9216 22341 23831 328490509 45215775346616 37 3600000 = true := by
  decide +kernel

private theorem band9_5 :
    Fast6.band (Bands.reduced plus4 minus4 553 587)
      (Bands.reduced minus4 plus4 587 553) fees4
      ((minus4.take 587).map Term.w).sum 64 9216 23831 25320 328490509 45215775346616 37 3600000 = true := by
  decide +kernel

private theorem band9_6 :
    Fast6.band (Bands.reduced plus4 minus4 553 587)
      (Bands.reduced minus4 plus4 587 553) fees4
      ((minus4.take 587).map Term.w).sum 64 9216 25320 26810 328490509 45215775346616 37 3600000 = true := by
  decide +kernel

private theorem band9_7 :
    Fast6.band (Bands.reduced plus4 minus4 553 587)
      (Bands.reduced minus4 plus4 587 553) fees4
      ((minus4.take 587).map Term.w).sum 64 9216 26810 28299 328490509 45215775346616 37 3600000 = true := by
  decide +kernel

private theorem band9_8 :
    Fast6.band (Bands.reduced plus4 minus4 553 587)
      (Bands.reduced minus4 plus4 587 553) fees4
      ((minus4.take 587).map Term.w).sum 65 9216 28299 29789 328490509 45215775346616 37 3600000 = true := by
  decide +kernel

private theorem band9_9 :
    Fast6.band (Bands.reduced plus4 minus4 553 587)
      (Bands.reduced minus4 plus4 587 553) fees4
      ((minus4.take 587).map Term.w).sum 65 9216 29789 31278 328490509 45215775346616 37 3600000 = true := by
  decide +kernel

private theorem band9_10 :
    Fast6.band (Bands.reduced plus4 minus4 553 587)
      (Bands.reduced minus4 plus4 587 553) fees4
      ((minus4.take 587).map Term.w).sum 65 9216 31278 32768 328490509 45215775346616 37 3600000 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 150994944 301989888 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=553) (k:=587) (s:=16384) (t:=17873) (u:=9216)
      (by decide) (l:=150994944) (h:=164717568) rfl rfl plus4Rate553x minus4Rate587x
      (Fast6.endpoints reduced9 band9_0))
      (Bands.prune (j:=553) (k:=587) (s:=17873) (t:=19362) (u:=9216)
      (by decide) (l:=164717568) (h:=178440192) rfl rfl plus4Rate553x minus4Rate587x
      (Fast6.endpoints reduced9 band9_1)))
      (Bands.join
      (Bands.prune (j:=553) (k:=587) (s:=19362) (t:=20852) (u:=9216)
      (by decide) (l:=178440192) (h:=192172032) rfl rfl plus4Rate553x minus4Rate587x
      (Fast6.endpoints reduced9 band9_2))
      (Bands.join
      (Bands.prune (j:=553) (k:=587) (s:=20852) (t:=22341) (u:=9216)
      (by decide) (l:=192172032) (h:=205894656) rfl rfl plus4Rate553x minus4Rate587x
      (Fast6.endpoints reduced9 band9_3))
      (Bands.prune (j:=553) (k:=587) (s:=22341) (t:=23831) (u:=9216)
      (by decide) (l:=205894656) (h:=219626496) rfl rfl plus4Rate553x minus4Rate587x
      (Fast6.endpoints reduced9 band9_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=553) (k:=587) (s:=23831) (t:=25320) (u:=9216)
      (by decide) (l:=219626496) (h:=233349120) rfl rfl plus4Rate553x minus4Rate587x
      (Fast6.endpoints reduced9 band9_5))
      (Bands.join
      (Bands.prune (j:=553) (k:=587) (s:=25320) (t:=26810) (u:=9216)
      (by decide) (l:=233349120) (h:=247080960) rfl rfl plus4Rate553x minus4Rate587x
      (Fast6.endpoints reduced9 band9_6))
      (Bands.prune (j:=553) (k:=587) (s:=26810) (t:=28299) (u:=9216)
      (by decide) (l:=247080960) (h:=260803584) rfl rfl plus4Rate553x minus4Rate587x
      (Fast6.endpoints reduced9 band9_7))))
      (Bands.join
      (Bands.prune (j:=553) (k:=587) (s:=28299) (t:=29789) (u:=9216)
      (by decide) (l:=260803584) (h:=274535424) rfl rfl plus4Rate553x minus4Rate587x
      (Fast6.endpoints reduced9 band9_8))
      (Bands.join
      (Bands.prune (j:=553) (k:=587) (s:=29789) (t:=31278) (u:=9216)
      (by decide) (l:=274535424) (h:=288258048) rfl rfl plus4Rate553x minus4Rate587x
      (Fast6.endpoints reduced9 band9_9))
      (Bands.prune (j:=553) (k:=587) (s:=31278) (t:=32768) (u:=9216)
      (by decide) (l:=288258048) (h:=301989888) rfl rfl plus4Rate553x minus4Rate587x
      (Fast6.endpoints reduced9 band9_10))))))

theorem wide9 : Bands.Band plus4 minus4 fees4 0 150994944 301989888 :=
  strip9

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
