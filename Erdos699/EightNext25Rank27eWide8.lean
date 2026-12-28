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

private theorem plus4Rate244x :
    Bands.exactRates (plus4.take 244) = true := by
  decide +kernel

private theorem minus4Rate289x :
    Bands.exactRates (minus4.take 289) = true := by
  decide +kernel

private theorem reduced8 :
    Fast6.ready (Bands.reduced plus4 minus4 244 289)
      (Bands.reduced minus4 plus4 289 244) 387386208 14604800951330 1176000 = true := by
  decide +kernel

private theorem band8_0 :
    Fast6.band (Bands.reduced plus4 minus4 244 289)
      (Bands.reduced minus4 plus4 289 244) fees4
      ((minus4.take 289).map Term.w).sum 60 2048 24576 26021 387386208 14604800951330 35 1176000 = true := by
  decide +kernel

private theorem band8_1 :
    Fast6.band (Bands.reduced plus4 minus4 244 289)
      (Bands.reduced minus4 plus4 289 244) fees4
      ((minus4.take 289).map Term.w).sum 60 2048 26021 27467 387386208 14604800951330 35 1176000 = true := by
  decide +kernel

private theorem band8_2 :
    Fast6.band (Bands.reduced plus4 minus4 244 289)
      (Bands.reduced minus4 plus4 289 244) fees4
      ((minus4.take 289).map Term.w).sum 60 2048 27467 28912 387386208 14604800951330 35 1176000 = true := by
  decide +kernel

private theorem band8_3 :
    Fast6.band (Bands.reduced plus4 minus4 244 289)
      (Bands.reduced minus4 plus4 289 244) fees4
      ((minus4.take 289).map Term.w).sum 61 2048 28912 30358 387386208 14604800951330 36 1176000 = true := by
  decide +kernel

private theorem band8_4 :
    Fast6.band (Bands.reduced plus4 minus4 244 289)
      (Bands.reduced minus4 plus4 289 244) fees4
      ((minus4.take 289).map Term.w).sum 61 2048 30358 31804 387386208 14604800951330 36 1176000 = true := by
  decide +kernel

private theorem band8_5 :
    Fast6.band (Bands.reduced plus4 minus4 244 289)
      (Bands.reduced minus4 plus4 289 244) fees4
      ((minus4.take 289).map Term.w).sum 62 2048 31804 33249 387386208 14604800951330 36 1176000 = true := by
  decide +kernel

private theorem band8_6 :
    Fast6.band (Bands.reduced plus4 minus4 244 289)
      (Bands.reduced minus4 plus4 289 244) fees4
      ((minus4.take 289).map Term.w).sum 62 2048 33249 34695 387386208 14604800951330 36 1176000 = true := by
  decide +kernel

private theorem band8_7 :
    Fast6.band (Bands.reduced plus4 minus4 244 289)
      (Bands.reduced minus4 plus4 289 244) fees4
      ((minus4.take 289).map Term.w).sum 62 2048 34695 36141 387386208 14604800951330 36 1176000 = true := by
  decide +kernel

private theorem band8_8 :
    Fast6.band (Bands.reduced plus4 minus4 244 289)
      (Bands.reduced minus4 plus4 289 244) fees4
      ((minus4.take 289).map Term.w).sum 62 2048 36141 37586 387386208 14604800951330 36 1176000 = true := by
  decide +kernel

private theorem band8_9 :
    Fast6.band (Bands.reduced plus4 minus4 244 289)
      (Bands.reduced minus4 plus4 289 244) fees4
      ((minus4.take 289).map Term.w).sum 62 2048 37586 39032 387386208 14604800951330 36 1176000 = true := by
  decide +kernel

private theorem band8_10 :
    Fast6.band (Bands.reduced plus4 minus4 244 289)
      (Bands.reduced minus4 plus4 289 244) fees4
      ((minus4.take 289).map Term.w).sum 62 2048 39032 40478 387386208 14604800951330 36 1176000 = true := by
  decide +kernel

private theorem band8_11 :
    Fast6.band (Bands.reduced plus4 minus4 244 289)
      (Bands.reduced minus4 plus4 289 244) fees4
      ((minus4.take 289).map Term.w).sum 62 2048 40478 41923 387386208 14604800951330 36 1176000 = true := by
  decide +kernel

private theorem band8_12 :
    Fast6.band (Bands.reduced plus4 minus4 244 289)
      (Bands.reduced minus4 plus4 289 244) fees4
      ((minus4.take 289).map Term.w).sum 62 2048 41923 43369 387386208 14604800951330 36 1176000 = true := by
  decide +kernel

private theorem band8_13 :
    Fast6.band (Bands.reduced plus4 minus4 244 289)
      (Bands.reduced minus4 plus4 289 244) fees4
      ((minus4.take 289).map Term.w).sum 62 2048 43369 44815 387386208 14604800951330 36 1176000 = true := by
  decide +kernel

private theorem band8_14 :
    Fast6.band (Bands.reduced plus4 minus4 244 289)
      (Bands.reduced minus4 plus4 289 244) fees4
      ((minus4.take 289).map Term.w).sum 62 2048 44815 46260 387386208 14604800951330 36 1176000 = true := by
  decide +kernel

private theorem band8_15 :
    Fast6.band (Bands.reduced plus4 minus4 244 289)
      (Bands.reduced minus4 plus4 289 244) fees4
      ((minus4.take 289).map Term.w).sum 62 2048 46260 47706 387386208 14604800951330 36 1176000 = true := by
  decide +kernel

private theorem band8_16 :
    Fast6.band (Bands.reduced plus4 minus4 244 289)
      (Bands.reduced minus4 plus4 289 244) fees4
      ((minus4.take 289).map Term.w).sum 62 2048 47706 49152 387386208 14604800951330 36 1176000 = true := by
  decide +kernel

private theorem strip8 : Bands.Band plus4 minus4 fees4 0 50331648 100663296 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=244) (k:=289) (s:=24576) (t:=26021) (u:=2048)
      (by decide) (l:=50331648) (h:=53291008) rfl rfl plus4Rate244x minus4Rate289x
      (Fast6.endpoints reduced8 band8_0))
      (Bands.prune (j:=244) (k:=289) (s:=26021) (t:=27467) (u:=2048)
      (by decide) (l:=53291008) (h:=56252416) rfl rfl plus4Rate244x minus4Rate289x
      (Fast6.endpoints reduced8 band8_1)))
      (Bands.join
      (Bands.prune (j:=244) (k:=289) (s:=27467) (t:=28912) (u:=2048)
      (by decide) (l:=56252416) (h:=59211776) rfl rfl plus4Rate244x minus4Rate289x
      (Fast6.endpoints reduced8 band8_2))
      (Bands.prune (j:=244) (k:=289) (s:=28912) (t:=30358) (u:=2048)
      (by decide) (l:=59211776) (h:=62173184) rfl rfl plus4Rate244x minus4Rate289x
      (Fast6.endpoints reduced8 band8_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=244) (k:=289) (s:=30358) (t:=31804) (u:=2048)
      (by decide) (l:=62173184) (h:=65134592) rfl rfl plus4Rate244x minus4Rate289x
      (Fast6.endpoints reduced8 band8_4))
      (Bands.prune (j:=244) (k:=289) (s:=31804) (t:=33249) (u:=2048)
      (by decide) (l:=65134592) (h:=68093952) rfl rfl plus4Rate244x minus4Rate289x
      (Fast6.endpoints reduced8 band8_5)))
      (Bands.join
      (Bands.prune (j:=244) (k:=289) (s:=33249) (t:=34695) (u:=2048)
      (by decide) (l:=68093952) (h:=71055360) rfl rfl plus4Rate244x minus4Rate289x
      (Fast6.endpoints reduced8 band8_6))
      (Bands.prune (j:=244) (k:=289) (s:=34695) (t:=36141) (u:=2048)
      (by decide) (l:=71055360) (h:=74016768) rfl rfl plus4Rate244x minus4Rate289x
      (Fast6.endpoints reduced8 band8_7)))))
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=244) (k:=289) (s:=36141) (t:=37586) (u:=2048)
      (by decide) (l:=74016768) (h:=76976128) rfl rfl plus4Rate244x minus4Rate289x
      (Fast6.endpoints reduced8 band8_8))
      (Bands.prune (j:=244) (k:=289) (s:=37586) (t:=39032) (u:=2048)
      (by decide) (l:=76976128) (h:=79937536) rfl rfl plus4Rate244x minus4Rate289x
      (Fast6.endpoints reduced8 band8_9)))
      (Bands.join
      (Bands.prune (j:=244) (k:=289) (s:=39032) (t:=40478) (u:=2048)
      (by decide) (l:=79937536) (h:=82898944) rfl rfl plus4Rate244x minus4Rate289x
      (Fast6.endpoints reduced8 band8_10))
      (Bands.prune (j:=244) (k:=289) (s:=40478) (t:=41923) (u:=2048)
      (by decide) (l:=82898944) (h:=85858304) rfl rfl plus4Rate244x minus4Rate289x
      (Fast6.endpoints reduced8 band8_11))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=244) (k:=289) (s:=41923) (t:=43369) (u:=2048)
      (by decide) (l:=85858304) (h:=88819712) rfl rfl plus4Rate244x minus4Rate289x
      (Fast6.endpoints reduced8 band8_12))
      (Bands.prune (j:=244) (k:=289) (s:=43369) (t:=44815) (u:=2048)
      (by decide) (l:=88819712) (h:=91781120) rfl rfl plus4Rate244x minus4Rate289x
      (Fast6.endpoints reduced8 band8_13)))
      (Bands.join
      (Bands.prune (j:=244) (k:=289) (s:=44815) (t:=46260) (u:=2048)
      (by decide) (l:=91781120) (h:=94740480) rfl rfl plus4Rate244x minus4Rate289x
      (Fast6.endpoints reduced8 band8_14))
      (Bands.join
      (Bands.prune (j:=244) (k:=289) (s:=46260) (t:=47706) (u:=2048)
      (by decide) (l:=94740480) (h:=97701888) rfl rfl plus4Rate244x minus4Rate289x
      (Fast6.endpoints reduced8 band8_15))
      (Bands.prune (j:=244) (k:=289) (s:=47706) (t:=49152) (u:=2048)
      (by decide) (l:=97701888) (h:=100663296) rfl rfl plus4Rate244x minus4Rate289x
      (Fast6.endpoints reduced8 band8_16)))))))

theorem wide8 : Bands.Band plus4 minus4 fees4 0 50331648 100663296 :=
  strip8

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
