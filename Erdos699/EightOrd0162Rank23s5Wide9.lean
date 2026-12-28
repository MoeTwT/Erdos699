module

public import Erdos699.EightOrd0162Rank23s5Weights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate840x :
    Bands.exactRates (plus4.take 840) = true := by
  decide +kernel

private theorem minus4Rate812x :
    Bands.exactRates (minus4.take 812) = true := by
  decide +kernel

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 840 812)
      (Bands.reduced minus4 plus4 812 840) 238092832 34790306066457 3600000 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 840 812)
      (Bands.reduced minus4 plus4 812 840) fees4
      ((minus4.take 812).map Term.w).sum 64 8192 20480 21942 238092832 34790306066457 37 3600000 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 840 812)
      (Bands.reduced minus4 plus4 812 840) fees4
      ((minus4.take 812).map Term.w).sum 64 8192 21942 23405 238092832 34790306066457 37 3600000 = true := by
  decide +kernel

private theorem band9_2 :
    Fast6.band (Bands.reduced plus4 minus4 840 812)
      (Bands.reduced minus4 plus4 812 840) fees4
      ((minus4.take 812).map Term.w).sum 64 8192 23405 24868 238092832 34790306066457 37 3600000 = true := by
  decide +kernel

private theorem band9_3 :
    Fast6.band (Bands.reduced plus4 minus4 840 812)
      (Bands.reduced minus4 plus4 812 840) fees4
      ((minus4.take 812).map Term.w).sum 64 8192 24868 26331 238092832 34790306066457 37 3600000 = true := by
  decide +kernel

private theorem band9_4 :
    Fast6.band (Bands.reduced plus4 minus4 840 812)
      (Bands.reduced minus4 plus4 812 840) fees4
      ((minus4.take 812).map Term.w).sum 64 8192 26331 27794 238092832 34790306066457 37 3600000 = true := by
  decide +kernel

private theorem band9_5 :
    Fast6.band (Bands.reduced plus4 minus4 840 812)
      (Bands.reduced minus4 plus4 812 840) fees4
      ((minus4.take 812).map Term.w).sum 64 8192 27794 29257 238092832 34790306066457 37 3600000 = true := by
  decide +kernel

private theorem band9_6 :
    Fast6.band (Bands.reduced plus4 minus4 840 812)
      (Bands.reduced minus4 plus4 812 840) fees4
      ((minus4.take 812).map Term.w).sum 64 8192 29257 30720 238092832 34790306066457 37 3600000 = true := by
  decide +kernel

private theorem band9_7 :
    Fast6.band (Bands.reduced plus4 minus4 840 812)
      (Bands.reduced minus4 plus4 812 840) fees4
      ((minus4.take 812).map Term.w).sum 64 8192 30720 32182 238092832 34790306066457 37 3600000 = true := by
  decide +kernel

private theorem band9_8 :
    Fast6.band (Bands.reduced plus4 minus4 840 812)
      (Bands.reduced minus4 plus4 812 840) fees4
      ((minus4.take 812).map Term.w).sum 65 8192 32182 33645 238092832 34790306066457 37 3600000 = true := by
  decide +kernel

private theorem band9_9 :
    Fast6.band (Bands.reduced plus4 minus4 840 812)
      (Bands.reduced minus4 plus4 812 840) fees4
      ((minus4.take 812).map Term.w).sum 65 8192 33645 35108 238092832 34790306066457 37 3600000 = true := by
  decide +kernel

private theorem band9_10 :
    Fast6.band (Bands.reduced plus4 minus4 840 812)
      (Bands.reduced minus4 plus4 812 840) fees4
      ((minus4.take 812).map Term.w).sum 65 8192 35108 36571 238092832 34790306066457 37 3600000 = true := by
  decide +kernel

private theorem band9_11 :
    Fast6.band (Bands.reduced plus4 minus4 840 812)
      (Bands.reduced minus4 plus4 812 840) fees4
      ((minus4.take 812).map Term.w).sum 65 8192 36571 38034 238092832 34790306066457 37 3600000 = true := by
  decide +kernel

private theorem band9_12 :
    Fast6.band (Bands.reduced plus4 minus4 840 812)
      (Bands.reduced minus4 plus4 812 840) fees4
      ((minus4.take 812).map Term.w).sum 66 8192 38034 39497 238092832 34790306066457 38 3600000 = true := by
  decide +kernel

private theorem band9_13 :
    Fast6.band (Bands.reduced plus4 minus4 840 812)
      (Bands.reduced minus4 plus4 812 840) fees4
      ((minus4.take 812).map Term.w).sum 66 8192 39497 40960 238092832 34790306066457 38 3600000 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 167772160 335544320 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=840) (k:=812) (s:=20480) (t:=21942) (u:=8192)
      (by decide) (l:=167772160) (h:=179748864) rfl rfl plus4Rate840x minus4Rate812x
      (Fast6.endpoints reduced9 band9_0))
      (Bands.join
      (Bands.prune (j:=840) (k:=812) (s:=21942) (t:=23405) (u:=8192)
      (by decide) (l:=179748864) (h:=191733760) rfl rfl plus4Rate840x minus4Rate812x
      (Fast6.endpoints reduced9 band9_1))
      (Bands.prune (j:=840) (k:=812) (s:=23405) (t:=24868) (u:=8192)
      (by decide) (l:=191733760) (h:=203718656) rfl rfl plus4Rate840x minus4Rate812x
      (Fast6.endpoints reduced9 band9_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=840) (k:=812) (s:=24868) (t:=26331) (u:=8192)
      (by decide) (l:=203718656) (h:=215703552) rfl rfl plus4Rate840x minus4Rate812x
      (Fast6.endpoints reduced9 band9_3))
      (Bands.prune (j:=840) (k:=812) (s:=26331) (t:=27794) (u:=8192)
      (by decide) (l:=215703552) (h:=227688448) rfl rfl plus4Rate840x minus4Rate812x
      (Fast6.endpoints reduced9 band9_4)))
      (Bands.join
      (Bands.prune (j:=840) (k:=812) (s:=27794) (t:=29257) (u:=8192)
      (by decide) (l:=227688448) (h:=239673344) rfl rfl plus4Rate840x minus4Rate812x
      (Fast6.endpoints reduced9 band9_5))
      (Bands.prune (j:=840) (k:=812) (s:=29257) (t:=30720) (u:=8192)
      (by decide) (l:=239673344) (h:=251658240) rfl rfl plus4Rate840x minus4Rate812x
      (Fast6.endpoints reduced9 band9_6)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=840) (k:=812) (s:=30720) (t:=32182) (u:=8192)
      (by decide) (l:=251658240) (h:=263634944) rfl rfl plus4Rate840x minus4Rate812x
      (Fast6.endpoints reduced9 band9_7))
      (Bands.join
      (Bands.prune (j:=840) (k:=812) (s:=32182) (t:=33645) (u:=8192)
      (by decide) (l:=263634944) (h:=275619840) rfl rfl plus4Rate840x minus4Rate812x
      (Fast6.endpoints reduced9 band9_8))
      (Bands.prune (j:=840) (k:=812) (s:=33645) (t:=35108) (u:=8192)
      (by decide) (l:=275619840) (h:=287604736) rfl rfl plus4Rate840x minus4Rate812x
      (Fast6.endpoints reduced9 band9_9))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=840) (k:=812) (s:=35108) (t:=36571) (u:=8192)
      (by decide) (l:=287604736) (h:=299589632) rfl rfl plus4Rate840x minus4Rate812x
      (Fast6.endpoints reduced9 band9_10))
      (Bands.prune (j:=840) (k:=812) (s:=36571) (t:=38034) (u:=8192)
      (by decide) (l:=299589632) (h:=311574528) rfl rfl plus4Rate840x minus4Rate812x
      (Fast6.endpoints reduced9 band9_11)))
      (Bands.join
      (Bands.prune (j:=840) (k:=812) (s:=38034) (t:=39497) (u:=8192)
      (by decide) (l:=311574528) (h:=323559424) rfl rfl plus4Rate840x minus4Rate812x
      (Fast6.endpoints reduced9 band9_12))
      (Bands.prune (j:=840) (k:=812) (s:=39497) (t:=40960) (u:=8192)
      (by decide) (l:=323559424) (h:=335544320) rfl rfl plus4Rate840x minus4Rate812x
      (Fast6.endpoints reduced9 band9_13))))))

theorem wide9 : Bands.Band plus4 minus4 fees4 0 167772160 335544320 :=
  strip9

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
