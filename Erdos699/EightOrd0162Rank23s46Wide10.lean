module

public import Erdos699.EightOrd0162Rank23s46Weights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s46Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate1058x :
    Bands.exactRates (plus4.take 1058) = true := by
  decide +kernel

private theorem minus4Rate912x :
    Bands.exactRates (minus4.take 912) = true := by
  decide +kernel

private theorem reduced10 :
    Fast6.ready (Bands.reduced plus4 minus4 1058 912)
      (Bands.reduced minus4 plus4 912 1058) 115137049 11600732665490 1176000 = true := by
  decide +kernel

private theorem band10_0 :
    Fast6.band (Bands.reduced plus4 minus4 1058 912)
      (Bands.reduced minus4 plus4 912 1058) fees4
      ((minus4.take 912).map Term.w).sum 61 12288 12288 13653 115137049 11600732665490 34 1176000 = true := by
  decide +kernel

private theorem band10_1 :
    Fast6.band (Bands.reduced plus4 minus4 1058 912)
      (Bands.reduced minus4 plus4 912 1058) fees4
      ((minus4.take 912).map Term.w).sum 62 12288 13653 15018 115137049 11600732665490 35 1176000 = true := by
  decide +kernel

private theorem band10_2 :
    Fast6.band (Bands.reduced plus4 minus4 1058 912)
      (Bands.reduced minus4 plus4 912 1058) fees4
      ((minus4.take 912).map Term.w).sum 62 12288 15018 16384 115137049 11600732665490 35 1176000 = true := by
  decide +kernel

private theorem band10_3 :
    Fast6.band (Bands.reduced plus4 minus4 1058 912)
      (Bands.reduced minus4 plus4 912 1058) fees4
      ((minus4.take 912).map Term.w).sum 62 12288 16384 17749 115137049 11600732665490 35 1176000 = true := by
  decide +kernel

private theorem band10_4 :
    Fast6.band (Bands.reduced plus4 minus4 1058 912)
      (Bands.reduced minus4 plus4 912 1058) fees4
      ((minus4.take 912).map Term.w).sum 62 12288 17749 19114 115137049 11600732665490 35 1176000 = true := by
  decide +kernel

private theorem band10_5 :
    Fast6.band (Bands.reduced plus4 minus4 1058 912)
      (Bands.reduced minus4 plus4 912 1058) fees4
      ((minus4.take 912).map Term.w).sum 62 12288 19114 20480 115137049 11600732665490 35 1176000 = true := by
  decide +kernel

private theorem band10_6 :
    Fast6.band (Bands.reduced plus4 minus4 1058 912)
      (Bands.reduced minus4 plus4 912 1058) fees4
      ((minus4.take 912).map Term.w).sum 62 12288 20480 21845 115137049 11600732665490 35 1176000 = true := by
  decide +kernel

private theorem band10_7 :
    Fast6.band (Bands.reduced plus4 minus4 1058 912)
      (Bands.reduced minus4 plus4 912 1058) fees4
      ((minus4.take 912).map Term.w).sum 63 12288 21845 23210 115137049 11600732665490 35 1176000 = true := by
  decide +kernel

private theorem band10_8 :
    Fast6.band (Bands.reduced plus4 minus4 1058 912)
      (Bands.reduced minus4 plus4 912 1058) fees4
      ((minus4.take 912).map Term.w).sum 63 12288 23210 24576 115137049 11600732665490 35 1176000 = true := by
  decide +kernel

private theorem strip10 : Bands.Band plus4 minus4 fees4 0 150994944 301989888 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1058) (k:=912) (s:=12288) (t:=13653) (u:=12288)
      (by decide) (l:=150994944) (h:=167768064) rfl rfl plus4Rate1058x minus4Rate912x
      (Fast6.endpoints reduced10 band10_0))
      (Bands.prune (j:=1058) (k:=912) (s:=13653) (t:=15018) (u:=12288)
      (by decide) (l:=167768064) (h:=184541184) rfl rfl plus4Rate1058x minus4Rate912x
      (Fast6.endpoints reduced10 band10_1)))
      (Bands.join
      (Bands.prune (j:=1058) (k:=912) (s:=15018) (t:=16384) (u:=12288)
      (by decide) (l:=184541184) (h:=201326592) rfl rfl plus4Rate1058x minus4Rate912x
      (Fast6.endpoints reduced10 band10_2))
      (Bands.prune (j:=1058) (k:=912) (s:=16384) (t:=17749) (u:=12288)
      (by decide) (l:=201326592) (h:=218099712) rfl rfl plus4Rate1058x minus4Rate912x
      (Fast6.endpoints reduced10 band10_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1058) (k:=912) (s:=17749) (t:=19114) (u:=12288)
      (by decide) (l:=218099712) (h:=234872832) rfl rfl plus4Rate1058x minus4Rate912x
      (Fast6.endpoints reduced10 band10_4))
      (Bands.prune (j:=1058) (k:=912) (s:=19114) (t:=20480) (u:=12288)
      (by decide) (l:=234872832) (h:=251658240) rfl rfl plus4Rate1058x minus4Rate912x
      (Fast6.endpoints reduced10 band10_5)))
      (Bands.join
      (Bands.prune (j:=1058) (k:=912) (s:=20480) (t:=21845) (u:=12288)
      (by decide) (l:=251658240) (h:=268431360) rfl rfl plus4Rate1058x minus4Rate912x
      (Fast6.endpoints reduced10 band10_6))
      (Bands.join
      (Bands.prune (j:=1058) (k:=912) (s:=21845) (t:=23210) (u:=12288)
      (by decide) (l:=268431360) (h:=285204480) rfl rfl plus4Rate1058x minus4Rate912x
      (Fast6.endpoints reduced10 band10_7))
      (Bands.prune (j:=1058) (k:=912) (s:=23210) (t:=24576) (u:=12288)
      (by decide) (l:=285204480) (h:=301989888) rfl rfl plus4Rate1058x minus4Rate912x
      (Fast6.endpoints reduced10 band10_8))))))

theorem wide10 : Bands.Band plus4 minus4 fees4 0 150994944 301989888 :=
  strip10

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s46Floor
