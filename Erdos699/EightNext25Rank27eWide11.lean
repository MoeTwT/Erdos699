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

private theorem plus4Rate1133x :
    Bands.exactRates (plus4.take 1133) = true := by
  decide +kernel

private theorem minus4Rate1037x :
    Bands.exactRates (minus4.take 1037) = true := by
  decide +kernel

private theorem reduced11 :
    Fast6.ready (Bands.reduced plus4 minus4 1133 1037)
      (Bands.reduced minus4 plus4 1037 1133) 113405595 13070346015074 1176000 = true := by
  decide +kernel

private theorem band11_0 :
    Fast6.band (Bands.reduced plus4 minus4 1133 1037)
      (Bands.reduced minus4 plus4 1037 1133) fees4
      ((minus4.take 1037).map Term.w).sum 63 16384 24576 26021 113405595 13070346015074 35 1176000 = true := by
  decide +kernel

private theorem band11_1 :
    Fast6.band (Bands.reduced plus4 minus4 1133 1037)
      (Bands.reduced minus4 plus4 1037 1133) fees4
      ((minus4.take 1037).map Term.w).sum 63 16384 26021 27467 113405595 13070346015074 35 1176000 = true := by
  decide +kernel

private theorem band11_2 :
    Fast6.band (Bands.reduced plus4 minus4 1133 1037)
      (Bands.reduced minus4 plus4 1037 1133) fees4
      ((minus4.take 1037).map Term.w).sum 63 16384 27467 28912 113405595 13070346015074 35 1176000 = true := by
  decide +kernel

private theorem band11_3 :
    Fast6.band (Bands.reduced plus4 minus4 1133 1037)
      (Bands.reduced minus4 plus4 1037 1133) fees4
      ((minus4.take 1037).map Term.w).sum 64 16384 28912 30358 113405595 13070346015074 36 1176000 = true := by
  decide +kernel

private theorem band11_4 :
    Fast6.band (Bands.reduced plus4 minus4 1133 1037)
      (Bands.reduced minus4 plus4 1037 1133) fees4
      ((minus4.take 1037).map Term.w).sum 64 16384 30358 31804 113405595 13070346015074 36 1176000 = true := by
  decide +kernel

private theorem band11_5 :
    Fast6.band (Bands.reduced plus4 minus4 1133 1037)
      (Bands.reduced minus4 plus4 1037 1133) fees4
      ((minus4.take 1037).map Term.w).sum 65 16384 31804 33249 113405595 13070346015074 36 1176000 = true := by
  decide +kernel

private theorem band11_6 :
    Fast6.band (Bands.reduced plus4 minus4 1133 1037)
      (Bands.reduced minus4 plus4 1037 1133) fees4
      ((minus4.take 1037).map Term.w).sum 65 16384 33249 34695 113405595 13070346015074 36 1176000 = true := by
  decide +kernel

private theorem band11_7 :
    Fast6.band (Bands.reduced plus4 minus4 1133 1037)
      (Bands.reduced minus4 plus4 1037 1133) fees4
      ((minus4.take 1037).map Term.w).sum 65 16384 34695 36141 113405595 13070346015074 36 1176000 = true := by
  decide +kernel

private theorem band11_8 :
    Fast6.band (Bands.reduced plus4 minus4 1133 1037)
      (Bands.reduced minus4 plus4 1037 1133) fees4
      ((minus4.take 1037).map Term.w).sum 65 16384 36141 37586 113405595 13070346015074 36 1176000 = true := by
  decide +kernel

private theorem band11_9 :
    Fast6.band (Bands.reduced plus4 minus4 1133 1037)
      (Bands.reduced minus4 plus4 1037 1133) fees4
      ((minus4.take 1037).map Term.w).sum 65 16384 37586 39032 113405595 13070346015074 36 1176000 = true := by
  decide +kernel

private theorem band11_10 :
    Fast6.band (Bands.reduced plus4 minus4 1133 1037)
      (Bands.reduced minus4 plus4 1037 1133) fees4
      ((minus4.take 1037).map Term.w).sum 65 16384 39032 40478 113405595 13070346015074 36 1176000 = true := by
  decide +kernel

private theorem band11_11 :
    Fast6.band (Bands.reduced plus4 minus4 1133 1037)
      (Bands.reduced minus4 plus4 1037 1133) fees4
      ((minus4.take 1037).map Term.w).sum 65 16384 40478 41923 113405595 13070346015074 36 1176000 = true := by
  decide +kernel

private theorem band11_12 :
    Fast6.band (Bands.reduced plus4 minus4 1133 1037)
      (Bands.reduced minus4 plus4 1037 1133) fees4
      ((minus4.take 1037).map Term.w).sum 65 16384 41923 43369 113405595 13070346015074 36 1176000 = true := by
  decide +kernel

private theorem band11_13 :
    Fast6.band (Bands.reduced plus4 minus4 1133 1037)
      (Bands.reduced minus4 plus4 1037 1133) fees4
      ((minus4.take 1037).map Term.w).sum 65 16384 43369 44815 113405595 13070346015074 36 1176000 = true := by
  decide +kernel

private theorem band11_14 :
    Fast6.band (Bands.reduced plus4 minus4 1133 1037)
      (Bands.reduced minus4 plus4 1037 1133) fees4
      ((minus4.take 1037).map Term.w).sum 65 16384 44815 46260 113405595 13070346015074 36 1176000 = true := by
  decide +kernel

private theorem band11_15 :
    Fast6.band (Bands.reduced plus4 minus4 1133 1037)
      (Bands.reduced minus4 plus4 1037 1133) fees4
      ((minus4.take 1037).map Term.w).sum 65 16384 46260 47706 113405595 13070346015074 36 1176000 = true := by
  decide +kernel

private theorem band11_16 :
    Fast6.band (Bands.reduced plus4 minus4 1133 1037)
      (Bands.reduced minus4 plus4 1037 1133) fees4
      ((minus4.take 1037).map Term.w).sum 65 16384 47706 49152 113405595 13070346015074 36 1176000 = true := by
  decide +kernel

private theorem strip11 : Bands.Band plus4 minus4 fees4 0 402653184 805306368 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1133) (k:=1037) (s:=24576) (t:=26021) (u:=16384)
      (by decide) (l:=402653184) (h:=426328064) rfl rfl plus4Rate1133x minus4Rate1037x
      (Fast6.endpoints reduced11 band11_0))
      (Bands.prune (j:=1133) (k:=1037) (s:=26021) (t:=27467) (u:=16384)
      (by decide) (l:=426328064) (h:=450019328) rfl rfl plus4Rate1133x minus4Rate1037x
      (Fast6.endpoints reduced11 band11_1)))
      (Bands.join
      (Bands.prune (j:=1133) (k:=1037) (s:=27467) (t:=28912) (u:=16384)
      (by decide) (l:=450019328) (h:=473694208) rfl rfl plus4Rate1133x minus4Rate1037x
      (Fast6.endpoints reduced11 band11_2))
      (Bands.prune (j:=1133) (k:=1037) (s:=28912) (t:=30358) (u:=16384)
      (by decide) (l:=473694208) (h:=497385472) rfl rfl plus4Rate1133x minus4Rate1037x
      (Fast6.endpoints reduced11 band11_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1133) (k:=1037) (s:=30358) (t:=31804) (u:=16384)
      (by decide) (l:=497385472) (h:=521076736) rfl rfl plus4Rate1133x minus4Rate1037x
      (Fast6.endpoints reduced11 band11_4))
      (Bands.prune (j:=1133) (k:=1037) (s:=31804) (t:=33249) (u:=16384)
      (by decide) (l:=521076736) (h:=544751616) rfl rfl plus4Rate1133x minus4Rate1037x
      (Fast6.endpoints reduced11 band11_5)))
      (Bands.join
      (Bands.prune (j:=1133) (k:=1037) (s:=33249) (t:=34695) (u:=16384)
      (by decide) (l:=544751616) (h:=568442880) rfl rfl plus4Rate1133x minus4Rate1037x
      (Fast6.endpoints reduced11 band11_6))
      (Bands.prune (j:=1133) (k:=1037) (s:=34695) (t:=36141) (u:=16384)
      (by decide) (l:=568442880) (h:=592134144) rfl rfl plus4Rate1133x minus4Rate1037x
      (Fast6.endpoints reduced11 band11_7)))))
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1133) (k:=1037) (s:=36141) (t:=37586) (u:=16384)
      (by decide) (l:=592134144) (h:=615809024) rfl rfl plus4Rate1133x minus4Rate1037x
      (Fast6.endpoints reduced11 band11_8))
      (Bands.prune (j:=1133) (k:=1037) (s:=37586) (t:=39032) (u:=16384)
      (by decide) (l:=615809024) (h:=639500288) rfl rfl plus4Rate1133x minus4Rate1037x
      (Fast6.endpoints reduced11 band11_9)))
      (Bands.join
      (Bands.prune (j:=1133) (k:=1037) (s:=39032) (t:=40478) (u:=16384)
      (by decide) (l:=639500288) (h:=663191552) rfl rfl plus4Rate1133x minus4Rate1037x
      (Fast6.endpoints reduced11 band11_10))
      (Bands.prune (j:=1133) (k:=1037) (s:=40478) (t:=41923) (u:=16384)
      (by decide) (l:=663191552) (h:=686866432) rfl rfl plus4Rate1133x minus4Rate1037x
      (Fast6.endpoints reduced11 band11_11))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1133) (k:=1037) (s:=41923) (t:=43369) (u:=16384)
      (by decide) (l:=686866432) (h:=710557696) rfl rfl plus4Rate1133x minus4Rate1037x
      (Fast6.endpoints reduced11 band11_12))
      (Bands.prune (j:=1133) (k:=1037) (s:=43369) (t:=44815) (u:=16384)
      (by decide) (l:=710557696) (h:=734248960) rfl rfl plus4Rate1133x minus4Rate1037x
      (Fast6.endpoints reduced11 band11_13)))
      (Bands.join
      (Bands.prune (j:=1133) (k:=1037) (s:=44815) (t:=46260) (u:=16384)
      (by decide) (l:=734248960) (h:=757923840) rfl rfl plus4Rate1133x minus4Rate1037x
      (Fast6.endpoints reduced11 band11_14))
      (Bands.join
      (Bands.prune (j:=1133) (k:=1037) (s:=46260) (t:=47706) (u:=16384)
      (by decide) (l:=757923840) (h:=781615104) rfl rfl plus4Rate1133x minus4Rate1037x
      (Fast6.endpoints reduced11 band11_15))
      (Bands.prune (j:=1133) (k:=1037) (s:=47706) (t:=49152) (u:=16384)
      (by decide) (l:=781615104) (h:=805306368) rfl rfl plus4Rate1133x minus4Rate1037x
      (Fast6.endpoints reduced11 band11_16)))))))

theorem wide11 : Bands.Band plus4 minus4 fees4 0 402653184 805306368 :=
  strip11

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
