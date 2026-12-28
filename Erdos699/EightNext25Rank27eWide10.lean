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

private theorem plus4Rate885x :
    Bands.exactRates (plus4.take 885) = true := by
  decide +kernel

private theorem minus4Rate771x :
    Bands.exactRates (minus4.take 771) = true := by
  decide +kernel

private theorem reduced10 :
    Fast6.ready (Bands.reduced plus4 minus4 885 771)
      (Bands.reduced minus4 plus4 771 885) 179298533 13695912433960 1176000 = true := by
  decide +kernel

private theorem band10_0 :
    Fast6.band (Bands.reduced plus4 minus4 885 771)
      (Bands.reduced minus4 plus4 771 885) fees4
      ((minus4.take 771).map Term.w).sum 62 8192 24576 26021 179298533 13695912433960 35 1176000 = true := by
  decide +kernel

private theorem band10_1 :
    Fast6.band (Bands.reduced plus4 minus4 885 771)
      (Bands.reduced minus4 plus4 771 885) fees4
      ((minus4.take 771).map Term.w).sum 62 8192 26021 27467 179298533 13695912433960 35 1176000 = true := by
  decide +kernel

private theorem band10_2 :
    Fast6.band (Bands.reduced plus4 minus4 885 771)
      (Bands.reduced minus4 plus4 771 885) fees4
      ((minus4.take 771).map Term.w).sum 62 8192 27467 28912 179298533 13695912433960 35 1176000 = true := by
  decide +kernel

private theorem band10_3 :
    Fast6.band (Bands.reduced plus4 minus4 885 771)
      (Bands.reduced minus4 plus4 771 885) fees4
      ((minus4.take 771).map Term.w).sum 63 8192 28912 30358 179298533 13695912433960 36 1176000 = true := by
  decide +kernel

private theorem band10_4 :
    Fast6.band (Bands.reduced plus4 minus4 885 771)
      (Bands.reduced minus4 plus4 771 885) fees4
      ((minus4.take 771).map Term.w).sum 63 8192 30358 31804 179298533 13695912433960 36 1176000 = true := by
  decide +kernel

private theorem band10_5 :
    Fast6.band (Bands.reduced plus4 minus4 885 771)
      (Bands.reduced minus4 plus4 771 885) fees4
      ((minus4.take 771).map Term.w).sum 64 8192 31804 33249 179298533 13695912433960 36 1176000 = true := by
  decide +kernel

private theorem band10_6 :
    Fast6.band (Bands.reduced plus4 minus4 885 771)
      (Bands.reduced minus4 plus4 771 885) fees4
      ((minus4.take 771).map Term.w).sum 64 8192 33249 34695 179298533 13695912433960 36 1176000 = true := by
  decide +kernel

private theorem band10_7 :
    Fast6.band (Bands.reduced plus4 minus4 885 771)
      (Bands.reduced minus4 plus4 771 885) fees4
      ((minus4.take 771).map Term.w).sum 64 8192 34695 36141 179298533 13695912433960 36 1176000 = true := by
  decide +kernel

private theorem band10_8 :
    Fast6.band (Bands.reduced plus4 minus4 885 771)
      (Bands.reduced minus4 plus4 771 885) fees4
      ((minus4.take 771).map Term.w).sum 64 8192 36141 37586 179298533 13695912433960 36 1176000 = true := by
  decide +kernel

private theorem band10_9 :
    Fast6.band (Bands.reduced plus4 minus4 885 771)
      (Bands.reduced minus4 plus4 771 885) fees4
      ((minus4.take 771).map Term.w).sum 64 8192 37586 39032 179298533 13695912433960 36 1176000 = true := by
  decide +kernel

private theorem band10_10 :
    Fast6.band (Bands.reduced plus4 minus4 885 771)
      (Bands.reduced minus4 plus4 771 885) fees4
      ((minus4.take 771).map Term.w).sum 64 8192 39032 40478 179298533 13695912433960 36 1176000 = true := by
  decide +kernel

private theorem band10_11 :
    Fast6.band (Bands.reduced plus4 minus4 885 771)
      (Bands.reduced minus4 plus4 771 885) fees4
      ((minus4.take 771).map Term.w).sum 64 8192 40478 41923 179298533 13695912433960 36 1176000 = true := by
  decide +kernel

private theorem band10_12 :
    Fast6.band (Bands.reduced plus4 minus4 885 771)
      (Bands.reduced minus4 plus4 771 885) fees4
      ((minus4.take 771).map Term.w).sum 64 8192 41923 43369 179298533 13695912433960 36 1176000 = true := by
  decide +kernel

private theorem band10_13 :
    Fast6.band (Bands.reduced plus4 minus4 885 771)
      (Bands.reduced minus4 plus4 771 885) fees4
      ((minus4.take 771).map Term.w).sum 64 8192 43369 44815 179298533 13695912433960 36 1176000 = true := by
  decide +kernel

private theorem band10_14 :
    Fast6.band (Bands.reduced plus4 minus4 885 771)
      (Bands.reduced minus4 plus4 771 885) fees4
      ((minus4.take 771).map Term.w).sum 64 8192 44815 46260 179298533 13695912433960 36 1176000 = true := by
  decide +kernel

private theorem band10_15 :
    Fast6.band (Bands.reduced plus4 minus4 885 771)
      (Bands.reduced minus4 plus4 771 885) fees4
      ((minus4.take 771).map Term.w).sum 64 8192 46260 47706 179298533 13695912433960 36 1176000 = true := by
  decide +kernel

private theorem band10_16 :
    Fast6.band (Bands.reduced plus4 minus4 885 771)
      (Bands.reduced minus4 plus4 771 885) fees4
      ((minus4.take 771).map Term.w).sum 64 8192 47706 49152 179298533 13695912433960 36 1176000 = true := by
  decide +kernel

private theorem strip10 : Bands.Band plus4 minus4 fees4 0 201326592 402653184 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=885) (k:=771) (s:=24576) (t:=26021) (u:=8192)
      (by decide) (l:=201326592) (h:=213164032) rfl rfl plus4Rate885x minus4Rate771x
      (Fast6.endpoints reduced10 band10_0))
      (Bands.prune (j:=885) (k:=771) (s:=26021) (t:=27467) (u:=8192)
      (by decide) (l:=213164032) (h:=225009664) rfl rfl plus4Rate885x minus4Rate771x
      (Fast6.endpoints reduced10 band10_1)))
      (Bands.join
      (Bands.prune (j:=885) (k:=771) (s:=27467) (t:=28912) (u:=8192)
      (by decide) (l:=225009664) (h:=236847104) rfl rfl plus4Rate885x minus4Rate771x
      (Fast6.endpoints reduced10 band10_2))
      (Bands.prune (j:=885) (k:=771) (s:=28912) (t:=30358) (u:=8192)
      (by decide) (l:=236847104) (h:=248692736) rfl rfl plus4Rate885x minus4Rate771x
      (Fast6.endpoints reduced10 band10_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=885) (k:=771) (s:=30358) (t:=31804) (u:=8192)
      (by decide) (l:=248692736) (h:=260538368) rfl rfl plus4Rate885x minus4Rate771x
      (Fast6.endpoints reduced10 band10_4))
      (Bands.prune (j:=885) (k:=771) (s:=31804) (t:=33249) (u:=8192)
      (by decide) (l:=260538368) (h:=272375808) rfl rfl plus4Rate885x minus4Rate771x
      (Fast6.endpoints reduced10 band10_5)))
      (Bands.join
      (Bands.prune (j:=885) (k:=771) (s:=33249) (t:=34695) (u:=8192)
      (by decide) (l:=272375808) (h:=284221440) rfl rfl plus4Rate885x minus4Rate771x
      (Fast6.endpoints reduced10 band10_6))
      (Bands.prune (j:=885) (k:=771) (s:=34695) (t:=36141) (u:=8192)
      (by decide) (l:=284221440) (h:=296067072) rfl rfl plus4Rate885x minus4Rate771x
      (Fast6.endpoints reduced10 band10_7)))))
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=885) (k:=771) (s:=36141) (t:=37586) (u:=8192)
      (by decide) (l:=296067072) (h:=307904512) rfl rfl plus4Rate885x minus4Rate771x
      (Fast6.endpoints reduced10 band10_8))
      (Bands.prune (j:=885) (k:=771) (s:=37586) (t:=39032) (u:=8192)
      (by decide) (l:=307904512) (h:=319750144) rfl rfl plus4Rate885x minus4Rate771x
      (Fast6.endpoints reduced10 band10_9)))
      (Bands.join
      (Bands.prune (j:=885) (k:=771) (s:=39032) (t:=40478) (u:=8192)
      (by decide) (l:=319750144) (h:=331595776) rfl rfl plus4Rate885x minus4Rate771x
      (Fast6.endpoints reduced10 band10_10))
      (Bands.prune (j:=885) (k:=771) (s:=40478) (t:=41923) (u:=8192)
      (by decide) (l:=331595776) (h:=343433216) rfl rfl plus4Rate885x minus4Rate771x
      (Fast6.endpoints reduced10 band10_11))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=885) (k:=771) (s:=41923) (t:=43369) (u:=8192)
      (by decide) (l:=343433216) (h:=355278848) rfl rfl plus4Rate885x minus4Rate771x
      (Fast6.endpoints reduced10 band10_12))
      (Bands.prune (j:=885) (k:=771) (s:=43369) (t:=44815) (u:=8192)
      (by decide) (l:=355278848) (h:=367124480) rfl rfl plus4Rate885x minus4Rate771x
      (Fast6.endpoints reduced10 band10_13)))
      (Bands.join
      (Bands.prune (j:=885) (k:=771) (s:=44815) (t:=46260) (u:=8192)
      (by decide) (l:=367124480) (h:=378961920) rfl rfl plus4Rate885x minus4Rate771x
      (Fast6.endpoints reduced10 band10_14))
      (Bands.join
      (Bands.prune (j:=885) (k:=771) (s:=46260) (t:=47706) (u:=8192)
      (by decide) (l:=378961920) (h:=390807552) rfl rfl plus4Rate885x minus4Rate771x
      (Fast6.endpoints reduced10 band10_15))
      (Bands.prune (j:=885) (k:=771) (s:=47706) (t:=49152) (u:=8192)
      (by decide) (l:=390807552) (h:=402653184) rfl rfl plus4Rate885x minus4Rate771x
      (Fast6.endpoints reduced10 band10_16)))))))

theorem wide10 : Bands.Band plus4 minus4 fees4 0 201326592 402653184 :=
  strip10

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
