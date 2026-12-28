module

public import Erdos699.EightNext25Rank27gWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate893x :
    Bands.exactRates (plus4.take 893) = true := by
  decide +kernel

private theorem minus4Rate842x :
    Bands.exactRates (minus4.take 842) = true := by
  decide +kernel

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 893 842)
      (Bands.reduced minus4 plus4 842 893) 136038917 20820572605378 2560000 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 893 842)
      (Bands.reduced minus4 plus4 842 893) fees4
      ((minus4.take 842).map Term.w).sum 63 12288 12288 13653 136038917 20820572605378 36 2560000 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 893 842)
      (Bands.reduced minus4 plus4 842 893) fees4
      ((minus4.take 842).map Term.w).sum 63 12288 13653 15018 136038917 20820572605378 36 2560000 = true := by
  decide +kernel

private theorem band9_2 :
    Fast6.band (Bands.reduced plus4 minus4 893 842)
      (Bands.reduced minus4 plus4 842 893) fees4
      ((minus4.take 842).map Term.w).sum 63 12288 15018 16384 136038917 20820572605378 36 2560000 = true := by
  decide +kernel

private theorem band9_3 :
    Fast6.band (Bands.reduced plus4 minus4 893 842)
      (Bands.reduced minus4 plus4 842 893) fees4
      ((minus4.take 842).map Term.w).sum 63 12288 16384 17749 136038917 20820572605378 36 2560000 = true := by
  decide +kernel

private theorem band9_4 :
    Fast6.band (Bands.reduced plus4 minus4 893 842)
      (Bands.reduced minus4 plus4 842 893) fees4
      ((minus4.take 842).map Term.w).sum 63 12288 17749 19114 136038917 20820572605378 36 2560000 = true := by
  decide +kernel

private theorem band9_5 :
    Fast6.band (Bands.reduced plus4 minus4 893 842)
      (Bands.reduced minus4 plus4 842 893) fees4
      ((minus4.take 842).map Term.w).sum 63 12288 19114 20480 136038917 20820572605378 36 2560000 = true := by
  decide +kernel

private theorem band9_6 :
    Fast6.band (Bands.reduced plus4 minus4 893 842)
      (Bands.reduced minus4 plus4 842 893) fees4
      ((minus4.take 842).map Term.w).sum 63 12288 20480 21845 136038917 20820572605378 36 2560000 = true := by
  decide +kernel

private theorem band9_7 :
    Fast6.band (Bands.reduced plus4 minus4 893 842)
      (Bands.reduced minus4 plus4 842 893) fees4
      ((minus4.take 842).map Term.w).sum 64 12288 21845 23210 136038917 20820572605378 36 2560000 = true := by
  decide +kernel

private theorem band9_8 :
    Fast6.band (Bands.reduced plus4 minus4 893 842)
      (Bands.reduced minus4 plus4 842 893) fees4
      ((minus4.take 842).map Term.w).sum 64 12288 23210 24576 136038917 20820572605378 36 2560000 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 150994944 301989888 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=893) (k:=842) (s:=12288) (t:=13653) (u:=12288)
      (by decide) (l:=150994944) (h:=167768064) rfl rfl plus4Rate893x minus4Rate842x
      (Fast6.endpoints reduced9 band9_0))
      (Bands.prune (j:=893) (k:=842) (s:=13653) (t:=15018) (u:=12288)
      (by decide) (l:=167768064) (h:=184541184) rfl rfl plus4Rate893x minus4Rate842x
      (Fast6.endpoints reduced9 band9_1)))
      (Bands.join
      (Bands.prune (j:=893) (k:=842) (s:=15018) (t:=16384) (u:=12288)
      (by decide) (l:=184541184) (h:=201326592) rfl rfl plus4Rate893x minus4Rate842x
      (Fast6.endpoints reduced9 band9_2))
      (Bands.prune (j:=893) (k:=842) (s:=16384) (t:=17749) (u:=12288)
      (by decide) (l:=201326592) (h:=218099712) rfl rfl plus4Rate893x minus4Rate842x
      (Fast6.endpoints reduced9 band9_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=893) (k:=842) (s:=17749) (t:=19114) (u:=12288)
      (by decide) (l:=218099712) (h:=234872832) rfl rfl plus4Rate893x minus4Rate842x
      (Fast6.endpoints reduced9 band9_4))
      (Bands.prune (j:=893) (k:=842) (s:=19114) (t:=20480) (u:=12288)
      (by decide) (l:=234872832) (h:=251658240) rfl rfl plus4Rate893x minus4Rate842x
      (Fast6.endpoints reduced9 band9_5)))
      (Bands.join
      (Bands.prune (j:=893) (k:=842) (s:=20480) (t:=21845) (u:=12288)
      (by decide) (l:=251658240) (h:=268431360) rfl rfl plus4Rate893x minus4Rate842x
      (Fast6.endpoints reduced9 band9_6))
      (Bands.join
      (Bands.prune (j:=893) (k:=842) (s:=21845) (t:=23210) (u:=12288)
      (by decide) (l:=268431360) (h:=285204480) rfl rfl plus4Rate893x minus4Rate842x
      (Fast6.endpoints reduced9 band9_7))
      (Bands.prune (j:=893) (k:=842) (s:=23210) (t:=24576) (u:=12288)
      (by decide) (l:=285204480) (h:=301989888) rfl rfl plus4Rate893x minus4Rate842x
      (Fast6.endpoints reduced9 band9_8))))))

theorem wide9 : Bands.Band plus4 minus4 fees4 0 150994944 301989888 :=
  strip9

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
