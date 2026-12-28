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

private theorem plus4Rate36x :
    Bands.exactRates (plus4.take 36) = true := by
  decide +kernel

private theorem minus4Rate82x :
    Bands.exactRates (minus4.take 82) = true := by
  decide +kernel

private theorem reduced7 :
    Fast6.ready (Bands.reduced plus4 minus4 36 82)
      (Bands.reduced minus4 plus4 82 36) 568177285 14840376910333 1176000 = true := by
  decide +kernel

private theorem band7_0 :
    Fast6.band (Bands.reduced plus4 minus4 36 82)
      (Bands.reduced minus4 plus4 82 36) fees4
      ((minus4.take 82).map Term.w).sum 59 1024 24576 26021 568177285 14840376910333 35 1176000 = true := by
  decide +kernel

private theorem band7_1 :
    Fast6.band (Bands.reduced plus4 minus4 36 82)
      (Bands.reduced minus4 plus4 82 36) fees4
      ((minus4.take 82).map Term.w).sum 59 1024 26021 27467 568177285 14840376910333 35 1176000 = true := by
  decide +kernel

private theorem band7_2 :
    Fast6.band (Bands.reduced plus4 minus4 36 82)
      (Bands.reduced minus4 plus4 82 36) fees4
      ((minus4.take 82).map Term.w).sum 59 1024 27467 28912 568177285 14840376910333 35 1176000 = true := by
  decide +kernel

private theorem band7_3 :
    Fast6.band (Bands.reduced plus4 minus4 36 82)
      (Bands.reduced minus4 plus4 82 36) fees4
      ((minus4.take 82).map Term.w).sum 60 1024 28912 30358 568177285 14840376910333 36 1176000 = true := by
  decide +kernel

private theorem band7_4 :
    Fast6.band (Bands.reduced plus4 minus4 36 82)
      (Bands.reduced minus4 plus4 82 36) fees4
      ((minus4.take 82).map Term.w).sum 60 1024 30358 31804 568177285 14840376910333 36 1176000 = true := by
  decide +kernel

private theorem band7_5 :
    Fast6.band (Bands.reduced plus4 minus4 36 82)
      (Bands.reduced minus4 plus4 82 36) fees4
      ((minus4.take 82).map Term.w).sum 61 1024 31804 33249 568177285 14840376910333 36 1176000 = true := by
  decide +kernel

private theorem band7_6 :
    Fast6.band (Bands.reduced plus4 minus4 36 82)
      (Bands.reduced minus4 plus4 82 36) fees4
      ((minus4.take 82).map Term.w).sum 61 1024 33249 34695 568177285 14840376910333 36 1176000 = true := by
  decide +kernel

private theorem band7_7 :
    Fast6.band (Bands.reduced plus4 minus4 36 82)
      (Bands.reduced minus4 plus4 82 36) fees4
      ((minus4.take 82).map Term.w).sum 61 1024 34695 36141 568177285 14840376910333 36 1176000 = true := by
  decide +kernel

private theorem band7_8 :
    Fast6.band (Bands.reduced plus4 minus4 36 82)
      (Bands.reduced minus4 plus4 82 36) fees4
      ((minus4.take 82).map Term.w).sum 61 1024 36141 37586 568177285 14840376910333 36 1176000 = true := by
  decide +kernel

private theorem band7_9 :
    Fast6.band (Bands.reduced plus4 minus4 36 82)
      (Bands.reduced minus4 plus4 82 36) fees4
      ((minus4.take 82).map Term.w).sum 61 1024 37586 39032 568177285 14840376910333 36 1176000 = true := by
  decide +kernel

private theorem band7_10 :
    Fast6.band (Bands.reduced plus4 minus4 36 82)
      (Bands.reduced minus4 plus4 82 36) fees4
      ((minus4.take 82).map Term.w).sum 61 1024 39032 40478 568177285 14840376910333 36 1176000 = true := by
  decide +kernel

private theorem band7_11 :
    Fast6.band (Bands.reduced plus4 minus4 36 82)
      (Bands.reduced minus4 plus4 82 36) fees4
      ((minus4.take 82).map Term.w).sum 61 1024 40478 41923 568177285 14840376910333 36 1176000 = true := by
  decide +kernel

private theorem band7_12 :
    Fast6.band (Bands.reduced plus4 minus4 36 82)
      (Bands.reduced minus4 plus4 82 36) fees4
      ((minus4.take 82).map Term.w).sum 61 1024 41923 43369 568177285 14840376910333 36 1176000 = true := by
  decide +kernel

private theorem band7_13 :
    Fast6.band (Bands.reduced plus4 minus4 36 82)
      (Bands.reduced minus4 plus4 82 36) fees4
      ((minus4.take 82).map Term.w).sum 61 1024 43369 44815 568177285 14840376910333 36 1176000 = true := by
  decide +kernel

private theorem band7_14 :
    Fast6.band (Bands.reduced plus4 minus4 36 82)
      (Bands.reduced minus4 plus4 82 36) fees4
      ((minus4.take 82).map Term.w).sum 61 1024 44815 46260 568177285 14840376910333 36 1176000 = true := by
  decide +kernel

private theorem band7_15 :
    Fast6.band (Bands.reduced plus4 minus4 36 82)
      (Bands.reduced minus4 plus4 82 36) fees4
      ((minus4.take 82).map Term.w).sum 61 1024 46260 47706 568177285 14840376910333 36 1176000 = true := by
  decide +kernel

private theorem band7_16 :
    Fast6.band (Bands.reduced plus4 minus4 36 82)
      (Bands.reduced minus4 plus4 82 36) fees4
      ((minus4.take 82).map Term.w).sum 61 1024 47706 49152 568177285 14840376910333 36 1176000 = true := by
  decide +kernel

private theorem strip7 : Bands.Band plus4 minus4 fees4 0 25165824 50331648 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=36) (k:=82) (s:=24576) (t:=26021) (u:=1024)
      (by decide) (l:=25165824) (h:=26645504) rfl rfl plus4Rate36x minus4Rate82x
      (Fast6.endpoints reduced7 band7_0))
      (Bands.prune (j:=36) (k:=82) (s:=26021) (t:=27467) (u:=1024)
      (by decide) (l:=26645504) (h:=28126208) rfl rfl plus4Rate36x minus4Rate82x
      (Fast6.endpoints reduced7 band7_1)))
      (Bands.join
      (Bands.prune (j:=36) (k:=82) (s:=27467) (t:=28912) (u:=1024)
      (by decide) (l:=28126208) (h:=29605888) rfl rfl plus4Rate36x minus4Rate82x
      (Fast6.endpoints reduced7 band7_2))
      (Bands.prune (j:=36) (k:=82) (s:=28912) (t:=30358) (u:=1024)
      (by decide) (l:=29605888) (h:=31086592) rfl rfl plus4Rate36x minus4Rate82x
      (Fast6.endpoints reduced7 band7_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=36) (k:=82) (s:=30358) (t:=31804) (u:=1024)
      (by decide) (l:=31086592) (h:=32567296) rfl rfl plus4Rate36x minus4Rate82x
      (Fast6.endpoints reduced7 band7_4))
      (Bands.prune (j:=36) (k:=82) (s:=31804) (t:=33249) (u:=1024)
      (by decide) (l:=32567296) (h:=34046976) rfl rfl plus4Rate36x minus4Rate82x
      (Fast6.endpoints reduced7 band7_5)))
      (Bands.join
      (Bands.prune (j:=36) (k:=82) (s:=33249) (t:=34695) (u:=1024)
      (by decide) (l:=34046976) (h:=35527680) rfl rfl plus4Rate36x minus4Rate82x
      (Fast6.endpoints reduced7 band7_6))
      (Bands.prune (j:=36) (k:=82) (s:=34695) (t:=36141) (u:=1024)
      (by decide) (l:=35527680) (h:=37008384) rfl rfl plus4Rate36x minus4Rate82x
      (Fast6.endpoints reduced7 band7_7)))))
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=36) (k:=82) (s:=36141) (t:=37586) (u:=1024)
      (by decide) (l:=37008384) (h:=38488064) rfl rfl plus4Rate36x minus4Rate82x
      (Fast6.endpoints reduced7 band7_8))
      (Bands.prune (j:=36) (k:=82) (s:=37586) (t:=39032) (u:=1024)
      (by decide) (l:=38488064) (h:=39968768) rfl rfl plus4Rate36x minus4Rate82x
      (Fast6.endpoints reduced7 band7_9)))
      (Bands.join
      (Bands.prune (j:=36) (k:=82) (s:=39032) (t:=40478) (u:=1024)
      (by decide) (l:=39968768) (h:=41449472) rfl rfl plus4Rate36x minus4Rate82x
      (Fast6.endpoints reduced7 band7_10))
      (Bands.prune (j:=36) (k:=82) (s:=40478) (t:=41923) (u:=1024)
      (by decide) (l:=41449472) (h:=42929152) rfl rfl plus4Rate36x minus4Rate82x
      (Fast6.endpoints reduced7 band7_11))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=36) (k:=82) (s:=41923) (t:=43369) (u:=1024)
      (by decide) (l:=42929152) (h:=44409856) rfl rfl plus4Rate36x minus4Rate82x
      (Fast6.endpoints reduced7 band7_12))
      (Bands.prune (j:=36) (k:=82) (s:=43369) (t:=44815) (u:=1024)
      (by decide) (l:=44409856) (h:=45890560) rfl rfl plus4Rate36x minus4Rate82x
      (Fast6.endpoints reduced7 band7_13)))
      (Bands.join
      (Bands.prune (j:=36) (k:=82) (s:=44815) (t:=46260) (u:=1024)
      (by decide) (l:=45890560) (h:=47370240) rfl rfl plus4Rate36x minus4Rate82x
      (Fast6.endpoints reduced7 band7_14))
      (Bands.join
      (Bands.prune (j:=36) (k:=82) (s:=46260) (t:=47706) (u:=1024)
      (by decide) (l:=47370240) (h:=48850944) rfl rfl plus4Rate36x minus4Rate82x
      (Fast6.endpoints reduced7 band7_15))
      (Bands.prune (j:=36) (k:=82) (s:=47706) (t:=49152) (u:=1024)
      (by decide) (l:=48850944) (h:=50331648) rfl rfl plus4Rate36x minus4Rate82x
      (Fast6.endpoints reduced7 band7_16)))))))

theorem wide7 : Bands.Band plus4 minus4 fees4 0 25165824 50331648 :=
  strip7

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
