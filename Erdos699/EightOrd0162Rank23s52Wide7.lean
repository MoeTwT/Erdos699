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

private theorem plus4Rate181x :
    Bands.exactRates (plus4.take 181) = true := by
  decide +kernel

private theorem minus4Rate345x :
    Bands.exactRates (minus4.take 345) = true := by
  decide +kernel

private theorem reduced7 :
    Fast6.ready (Bands.reduced plus4 minus4 181 345)
      (Bands.reduced minus4 plus4 345 181) 444814955 23238428035768 2255882 = true := by
  decide +kernel

private theorem band7_0 :
    Fast6.band (Bands.reduced plus4 minus4 181 345)
      (Bands.reduced minus4 plus4 345 181) fees4
      ((minus4.take 345).map Term.w).sum 61 2048 15360 16756 444814955 23238428035768 36 2255882 = true := by
  decide +kernel

private theorem band7_1 :
    Fast6.band (Bands.reduced plus4 minus4 181 345)
      (Bands.reduced minus4 plus4 345 181) fees4
      ((minus4.take 345).map Term.w).sum 61 2048 16756 18152 444814955 23238428035768 36 2255882 = true := by
  decide +kernel

private theorem band7_2 :
    Fast6.band (Bands.reduced plus4 minus4 181 345)
      (Bands.reduced minus4 plus4 345 181) fees4
      ((minus4.take 345).map Term.w).sum 61 2048 18152 19549 444814955 23238428035768 36 2255882 = true := by
  decide +kernel

private theorem band7_3 :
    Fast6.band (Bands.reduced plus4 minus4 181 345)
      (Bands.reduced minus4 plus4 345 181) fees4
      ((minus4.take 345).map Term.w).sum 61 2048 19549 20945 444814955 23238428035768 36 2255882 = true := by
  decide +kernel

private theorem band7_4 :
    Fast6.band (Bands.reduced plus4 minus4 181 345)
      (Bands.reduced minus4 plus4 345 181) fees4
      ((minus4.take 345).map Term.w).sum 61 2048 20945 22341 444814955 23238428035768 36 2255882 = true := by
  decide +kernel

private theorem band7_5 :
    Fast6.band (Bands.reduced plus4 minus4 181 345)
      (Bands.reduced minus4 plus4 345 181) fees4
      ((minus4.take 345).map Term.w).sum 61 2048 22341 23738 444814955 23238428035768 36 2255882 = true := by
  decide +kernel

private theorem band7_6 :
    Fast6.band (Bands.reduced plus4 minus4 181 345)
      (Bands.reduced minus4 plus4 345 181) fees4
      ((minus4.take 345).map Term.w).sum 61 2048 23738 25134 444814955 23238428035768 36 2255882 = true := by
  decide +kernel

private theorem band7_7 :
    Fast6.band (Bands.reduced plus4 minus4 181 345)
      (Bands.reduced minus4 plus4 345 181) fees4
      ((minus4.take 345).map Term.w).sum 61 2048 25134 26530 444814955 23238428035768 36 2255882 = true := by
  decide +kernel

private theorem band7_8 :
    Fast6.band (Bands.reduced plus4 minus4 181 345)
      (Bands.reduced minus4 plus4 345 181) fees4
      ((minus4.take 345).map Term.w).sum 61 2048 26530 27927 444814955 23238428035768 36 2255882 = true := by
  decide +kernel

private theorem band7_9 :
    Fast6.band (Bands.reduced plus4 minus4 181 345)
      (Bands.reduced minus4 plus4 345 181) fees4
      ((minus4.take 345).map Term.w).sum 61 2048 27927 29323 444814955 23238428035768 36 2255882 = true := by
  decide +kernel

private theorem band7_10 :
    Fast6.band (Bands.reduced plus4 minus4 181 345)
      (Bands.reduced minus4 plus4 345 181) fees4
      ((minus4.take 345).map Term.w).sum 62 2048 29323 30720 444814955 23238428035768 37 2255882 = true := by
  decide +kernel

private theorem strip7 : Bands.Band plus4 minus4 fees4 0 31457280 62914560 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=181) (k:=345) (s:=15360) (t:=16756) (u:=2048)
      (by decide) (l:=31457280) (h:=34316288) rfl rfl plus4Rate181x minus4Rate345x
      (Fast6.endpoints reduced7 band7_0))
      (Bands.prune (j:=181) (k:=345) (s:=16756) (t:=18152) (u:=2048)
      (by decide) (l:=34316288) (h:=37175296) rfl rfl plus4Rate181x minus4Rate345x
      (Fast6.endpoints reduced7 band7_1)))
      (Bands.join
      (Bands.prune (j:=181) (k:=345) (s:=18152) (t:=19549) (u:=2048)
      (by decide) (l:=37175296) (h:=40036352) rfl rfl plus4Rate181x minus4Rate345x
      (Fast6.endpoints reduced7 band7_2))
      (Bands.join
      (Bands.prune (j:=181) (k:=345) (s:=19549) (t:=20945) (u:=2048)
      (by decide) (l:=40036352) (h:=42895360) rfl rfl plus4Rate181x minus4Rate345x
      (Fast6.endpoints reduced7 band7_3))
      (Bands.prune (j:=181) (k:=345) (s:=20945) (t:=22341) (u:=2048)
      (by decide) (l:=42895360) (h:=45754368) rfl rfl plus4Rate181x minus4Rate345x
      (Fast6.endpoints reduced7 band7_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=181) (k:=345) (s:=22341) (t:=23738) (u:=2048)
      (by decide) (l:=45754368) (h:=48615424) rfl rfl plus4Rate181x minus4Rate345x
      (Fast6.endpoints reduced7 band7_5))
      (Bands.join
      (Bands.prune (j:=181) (k:=345) (s:=23738) (t:=25134) (u:=2048)
      (by decide) (l:=48615424) (h:=51474432) rfl rfl plus4Rate181x minus4Rate345x
      (Fast6.endpoints reduced7 band7_6))
      (Bands.prune (j:=181) (k:=345) (s:=25134) (t:=26530) (u:=2048)
      (by decide) (l:=51474432) (h:=54333440) rfl rfl plus4Rate181x minus4Rate345x
      (Fast6.endpoints reduced7 band7_7))))
      (Bands.join
      (Bands.prune (j:=181) (k:=345) (s:=26530) (t:=27927) (u:=2048)
      (by decide) (l:=54333440) (h:=57194496) rfl rfl plus4Rate181x minus4Rate345x
      (Fast6.endpoints reduced7 band7_8))
      (Bands.join
      (Bands.prune (j:=181) (k:=345) (s:=27927) (t:=29323) (u:=2048)
      (by decide) (l:=57194496) (h:=60053504) rfl rfl plus4Rate181x minus4Rate345x
      (Fast6.endpoints reduced7 band7_9))
      (Bands.prune (j:=181) (k:=345) (s:=29323) (t:=30720) (u:=2048)
      (by decide) (l:=60053504) (h:=62914560) rfl rfl plus4Rate181x minus4Rate345x
      (Fast6.endpoints reduced7 band7_10))))))

theorem wide7 : Bands.Band plus4 minus4 fees4 0 31457280 62914560 :=
  strip7

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
