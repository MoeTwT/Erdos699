module

public import Erdos699.EightNext25Rank27eWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate544x :
    Bands.exactRates (plus4.take 544) = true := by
  decide +kernel

private theorem minus4Rate532x :
    Bands.exactRates (minus4.take 532) = true := by
  decide +kernel

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 544 532)
      (Bands.reduced minus4 plus4 532 544) 265896433 14285901613299 1176000 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 544 532)
      (Bands.reduced minus4 plus4 532 544) fees4
      ((minus4.take 532).map Term.w).sum 61 4096 24576 26021 265896433 14285901613299 35 1176000 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 544 532)
      (Bands.reduced minus4 plus4 532 544) fees4
      ((minus4.take 532).map Term.w).sum 61 4096 26021 27467 265896433 14285901613299 35 1176000 = true := by
  decide +kernel

private theorem band9_2 :
    Fast6.band (Bands.reduced plus4 minus4 544 532)
      (Bands.reduced minus4 plus4 532 544) fees4
      ((minus4.take 532).map Term.w).sum 61 4096 27467 28912 265896433 14285901613299 35 1176000 = true := by
  decide +kernel

private theorem band9_3 :
    Fast6.band (Bands.reduced plus4 minus4 544 532)
      (Bands.reduced minus4 plus4 532 544) fees4
      ((minus4.take 532).map Term.w).sum 62 4096 28912 30358 265896433 14285901613299 36 1176000 = true := by
  decide +kernel

private theorem band9_4 :
    Fast6.band (Bands.reduced plus4 minus4 544 532)
      (Bands.reduced minus4 plus4 532 544) fees4
      ((minus4.take 532).map Term.w).sum 62 4096 30358 31804 265896433 14285901613299 36 1176000 = true := by
  decide +kernel

private theorem band9_5 :
    Fast6.band (Bands.reduced plus4 minus4 544 532)
      (Bands.reduced minus4 plus4 532 544) fees4
      ((minus4.take 532).map Term.w).sum 63 4096 31804 33249 265896433 14285901613299 36 1176000 = true := by
  decide +kernel

private theorem band9_6 :
    Fast6.band (Bands.reduced plus4 minus4 544 532)
      (Bands.reduced minus4 plus4 532 544) fees4
      ((minus4.take 532).map Term.w).sum 63 4096 33249 34695 265896433 14285901613299 36 1176000 = true := by
  decide +kernel

private theorem band9_7 :
    Fast6.band (Bands.reduced plus4 minus4 544 532)
      (Bands.reduced minus4 plus4 532 544) fees4
      ((minus4.take 532).map Term.w).sum 63 4096 34695 36141 265896433 14285901613299 36 1176000 = true := by
  decide +kernel

private theorem band9_8 :
    Fast6.band (Bands.reduced plus4 minus4 544 532)
      (Bands.reduced minus4 plus4 532 544) fees4
      ((minus4.take 532).map Term.w).sum 63 4096 36141 37586 265896433 14285901613299 36 1176000 = true := by
  decide +kernel

private theorem band9_9 :
    Fast6.band (Bands.reduced plus4 minus4 544 532)
      (Bands.reduced minus4 plus4 532 544) fees4
      ((minus4.take 532).map Term.w).sum 63 4096 37586 39032 265896433 14285901613299 36 1176000 = true := by
  decide +kernel

private theorem band9_10 :
    Fast6.band (Bands.reduced plus4 minus4 544 532)
      (Bands.reduced minus4 plus4 532 544) fees4
      ((minus4.take 532).map Term.w).sum 63 4096 39032 40478 265896433 14285901613299 36 1176000 = true := by
  decide +kernel

private theorem band9_11 :
    Fast6.band (Bands.reduced plus4 minus4 544 532)
      (Bands.reduced minus4 plus4 532 544) fees4
      ((minus4.take 532).map Term.w).sum 63 4096 40478 41923 265896433 14285901613299 36 1176000 = true := by
  decide +kernel

private theorem band9_12 :
    Fast6.band (Bands.reduced plus4 minus4 544 532)
      (Bands.reduced minus4 plus4 532 544) fees4
      ((minus4.take 532).map Term.w).sum 63 4096 41923 43369 265896433 14285901613299 36 1176000 = true := by
  decide +kernel

private theorem band9_13 :
    Fast6.band (Bands.reduced plus4 minus4 544 532)
      (Bands.reduced minus4 plus4 532 544) fees4
      ((minus4.take 532).map Term.w).sum 63 4096 43369 44815 265896433 14285901613299 36 1176000 = true := by
  decide +kernel

private theorem band9_14 :
    Fast6.band (Bands.reduced plus4 minus4 544 532)
      (Bands.reduced minus4 plus4 532 544) fees4
      ((minus4.take 532).map Term.w).sum 63 4096 44815 46260 265896433 14285901613299 36 1176000 = true := by
  decide +kernel

private theorem band9_15 :
    Fast6.band (Bands.reduced plus4 minus4 544 532)
      (Bands.reduced minus4 plus4 532 544) fees4
      ((minus4.take 532).map Term.w).sum 63 4096 46260 47706 265896433 14285901613299 36 1176000 = true := by
  decide +kernel

private theorem band9_16 :
    Fast6.band (Bands.reduced plus4 minus4 544 532)
      (Bands.reduced minus4 plus4 532 544) fees4
      ((minus4.take 532).map Term.w).sum 63 4096 47706 49152 265896433 14285901613299 36 1176000 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 100663296 201326592 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=544) (k:=532) (s:=24576) (t:=26021) (u:=4096)
      (by decide) (l:=100663296) (h:=106582016) rfl rfl plus4Rate544x minus4Rate532x
      (Fast6.endpoints reduced9 band9_0))
      (Bands.prune (j:=544) (k:=532) (s:=26021) (t:=27467) (u:=4096)
      (by decide) (l:=106582016) (h:=112504832) rfl rfl plus4Rate544x minus4Rate532x
      (Fast6.endpoints reduced9 band9_1)))
      (Bands.join
      (Bands.prune (j:=544) (k:=532) (s:=27467) (t:=28912) (u:=4096)
      (by decide) (l:=112504832) (h:=118423552) rfl rfl plus4Rate544x minus4Rate532x
      (Fast6.endpoints reduced9 band9_2))
      (Bands.prune (j:=544) (k:=532) (s:=28912) (t:=30358) (u:=4096)
      (by decide) (l:=118423552) (h:=124346368) rfl rfl plus4Rate544x minus4Rate532x
      (Fast6.endpoints reduced9 band9_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=544) (k:=532) (s:=30358) (t:=31804) (u:=4096)
      (by decide) (l:=124346368) (h:=130269184) rfl rfl plus4Rate544x minus4Rate532x
      (Fast6.endpoints reduced9 band9_4))
      (Bands.prune (j:=544) (k:=532) (s:=31804) (t:=33249) (u:=4096)
      (by decide) (l:=130269184) (h:=136187904) rfl rfl plus4Rate544x minus4Rate532x
      (Fast6.endpoints reduced9 band9_5)))
      (Bands.join
      (Bands.prune (j:=544) (k:=532) (s:=33249) (t:=34695) (u:=4096)
      (by decide) (l:=136187904) (h:=142110720) rfl rfl plus4Rate544x minus4Rate532x
      (Fast6.endpoints reduced9 band9_6))
      (Bands.prune (j:=544) (k:=532) (s:=34695) (t:=36141) (u:=4096)
      (by decide) (l:=142110720) (h:=148033536) rfl rfl plus4Rate544x minus4Rate532x
      (Fast6.endpoints reduced9 band9_7)))))
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=544) (k:=532) (s:=36141) (t:=37586) (u:=4096)
      (by decide) (l:=148033536) (h:=153952256) rfl rfl plus4Rate544x minus4Rate532x
      (Fast6.endpoints reduced9 band9_8))
      (Bands.prune (j:=544) (k:=532) (s:=37586) (t:=39032) (u:=4096)
      (by decide) (l:=153952256) (h:=159875072) rfl rfl plus4Rate544x minus4Rate532x
      (Fast6.endpoints reduced9 band9_9)))
      (Bands.join
      (Bands.prune (j:=544) (k:=532) (s:=39032) (t:=40478) (u:=4096)
      (by decide) (l:=159875072) (h:=165797888) rfl rfl plus4Rate544x minus4Rate532x
      (Fast6.endpoints reduced9 band9_10))
      (Bands.prune (j:=544) (k:=532) (s:=40478) (t:=41923) (u:=4096)
      (by decide) (l:=165797888) (h:=171716608) rfl rfl plus4Rate544x minus4Rate532x
      (Fast6.endpoints reduced9 band9_11))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=544) (k:=532) (s:=41923) (t:=43369) (u:=4096)
      (by decide) (l:=171716608) (h:=177639424) rfl rfl plus4Rate544x minus4Rate532x
      (Fast6.endpoints reduced9 band9_12))
      (Bands.prune (j:=544) (k:=532) (s:=43369) (t:=44815) (u:=4096)
      (by decide) (l:=177639424) (h:=183562240) rfl rfl plus4Rate544x minus4Rate532x
      (Fast6.endpoints reduced9 band9_13)))
      (Bands.join
      (Bands.prune (j:=544) (k:=532) (s:=44815) (t:=46260) (u:=4096)
      (by decide) (l:=183562240) (h:=189480960) rfl rfl plus4Rate544x minus4Rate532x
      (Fast6.endpoints reduced9 band9_14))
      (Bands.join
      (Bands.prune (j:=544) (k:=532) (s:=46260) (t:=47706) (u:=4096)
      (by decide) (l:=189480960) (h:=195403776) rfl rfl plus4Rate544x minus4Rate532x
      (Fast6.endpoints reduced9 band9_15))
      (Bands.prune (j:=544) (k:=532) (s:=47706) (t:=49152) (u:=4096)
      (by decide) (l:=195403776) (h:=201326592) rfl rfl plus4Rate544x minus4Rate532x
      (Fast6.endpoints reduced9 band9_16)))))))

theorem wide9 : Bands.Band plus4 minus4 fees4 0 100663296 201326592 :=
  strip9

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
