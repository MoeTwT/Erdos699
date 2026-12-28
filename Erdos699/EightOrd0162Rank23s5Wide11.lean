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

private theorem plus4Rate1710x :
    Bands.exactRates (plus4.take 1710) = true := by
  decide +kernel

private theorem minus4Rate1527x :
    Bands.exactRates (minus4.take 1527) = true := by
  decide +kernel

private theorem reduced11 :
    Fast6.ready (Bands.reduced plus4 minus4 1710 1527)
      (Bands.reduced minus4 plus4 1527 1710) 99384611 32574380043860 3600000 = true := by
  decide +kernel

private theorem band11_0 :
    Fast6.band (Bands.reduced plus4 minus4 1710 1527)
      (Bands.reduced minus4 plus4 1527 1710) fees4
      ((minus4.take 1527).map Term.w).sum 66 32768 20480 21942 99384611 32574380043860 37 3600000 = true := by
  decide +kernel

private theorem band11_1 :
    Fast6.band (Bands.reduced plus4 minus4 1710 1527)
      (Bands.reduced minus4 plus4 1527 1710) fees4
      ((minus4.take 1527).map Term.w).sum 66 32768 21942 23405 99384611 32574380043860 37 3600000 = true := by
  decide +kernel

private theorem band11_2 :
    Fast6.band (Bands.reduced plus4 minus4 1710 1527)
      (Bands.reduced minus4 plus4 1527 1710) fees4
      ((minus4.take 1527).map Term.w).sum 66 32768 23405 24868 99384611 32574380043860 37 3600000 = true := by
  decide +kernel

private theorem band11_3 :
    Fast6.band (Bands.reduced plus4 minus4 1710 1527)
      (Bands.reduced minus4 plus4 1527 1710) fees4
      ((minus4.take 1527).map Term.w).sum 66 32768 24868 26331 99384611 32574380043860 37 3600000 = true := by
  decide +kernel

private theorem band11_4 :
    Fast6.band (Bands.reduced plus4 minus4 1710 1527)
      (Bands.reduced minus4 plus4 1527 1710) fees4
      ((minus4.take 1527).map Term.w).sum 66 32768 26331 27794 99384611 32574380043860 37 3600000 = true := by
  decide +kernel

private theorem band11_5 :
    Fast6.band (Bands.reduced plus4 minus4 1710 1527)
      (Bands.reduced minus4 plus4 1527 1710) fees4
      ((minus4.take 1527).map Term.w).sum 66 32768 27794 29257 99384611 32574380043860 37 3600000 = true := by
  decide +kernel

private theorem band11_6 :
    Fast6.band (Bands.reduced plus4 minus4 1710 1527)
      (Bands.reduced minus4 plus4 1527 1710) fees4
      ((minus4.take 1527).map Term.w).sum 66 32768 29257 30720 99384611 32574380043860 37 3600000 = true := by
  decide +kernel

private theorem band11_7 :
    Fast6.band (Bands.reduced plus4 minus4 1710 1527)
      (Bands.reduced minus4 plus4 1527 1710) fees4
      ((minus4.take 1527).map Term.w).sum 66 32768 30720 32182 99384611 32574380043860 37 3600000 = true := by
  decide +kernel

private theorem band11_8 :
    Fast6.band (Bands.reduced plus4 minus4 1710 1527)
      (Bands.reduced minus4 plus4 1527 1710) fees4
      ((minus4.take 1527).map Term.w).sum 67 32768 32182 33645 99384611 32574380043860 37 3600000 = true := by
  decide +kernel

private theorem band11_9 :
    Fast6.band (Bands.reduced plus4 minus4 1710 1527)
      (Bands.reduced minus4 plus4 1527 1710) fees4
      ((minus4.take 1527).map Term.w).sum 67 32768 33645 35108 99384611 32574380043860 37 3600000 = true := by
  decide +kernel

private theorem band11_10 :
    Fast6.band (Bands.reduced plus4 minus4 1710 1527)
      (Bands.reduced minus4 plus4 1527 1710) fees4
      ((minus4.take 1527).map Term.w).sum 67 32768 35108 36571 99384611 32574380043860 37 3600000 = true := by
  decide +kernel

private theorem band11_11 :
    Fast6.band (Bands.reduced plus4 minus4 1710 1527)
      (Bands.reduced minus4 plus4 1527 1710) fees4
      ((minus4.take 1527).map Term.w).sum 67 32768 36571 38034 99384611 32574380043860 37 3600000 = true := by
  decide +kernel

private theorem band11_12 :
    Fast6.band (Bands.reduced plus4 minus4 1710 1527)
      (Bands.reduced minus4 plus4 1527 1710) fees4
      ((minus4.take 1527).map Term.w).sum 68 32768 38034 39497 99384611 32574380043860 38 3600000 = true := by
  decide +kernel

private theorem band11_13 :
    Fast6.band (Bands.reduced plus4 minus4 1710 1527)
      (Bands.reduced minus4 plus4 1527 1710) fees4
      ((minus4.take 1527).map Term.w).sum 68 32768 39497 40960 99384611 32574380043860 38 3600000 = true := by
  decide +kernel

private theorem strip11 : Bands.Band plus4 minus4 fees4 0 671088640 1342177280 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1710) (k:=1527) (s:=20480) (t:=21942) (u:=32768)
      (by decide) (l:=671088640) (h:=718995456) rfl rfl plus4Rate1710x minus4Rate1527x
      (Fast6.endpoints reduced11 band11_0))
      (Bands.join
      (Bands.prune (j:=1710) (k:=1527) (s:=21942) (t:=23405) (u:=32768)
      (by decide) (l:=718995456) (h:=766935040) rfl rfl plus4Rate1710x minus4Rate1527x
      (Fast6.endpoints reduced11 band11_1))
      (Bands.prune (j:=1710) (k:=1527) (s:=23405) (t:=24868) (u:=32768)
      (by decide) (l:=766935040) (h:=814874624) rfl rfl plus4Rate1710x minus4Rate1527x
      (Fast6.endpoints reduced11 band11_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1710) (k:=1527) (s:=24868) (t:=26331) (u:=32768)
      (by decide) (l:=814874624) (h:=862814208) rfl rfl plus4Rate1710x minus4Rate1527x
      (Fast6.endpoints reduced11 band11_3))
      (Bands.prune (j:=1710) (k:=1527) (s:=26331) (t:=27794) (u:=32768)
      (by decide) (l:=862814208) (h:=910753792) rfl rfl plus4Rate1710x minus4Rate1527x
      (Fast6.endpoints reduced11 band11_4)))
      (Bands.join
      (Bands.prune (j:=1710) (k:=1527) (s:=27794) (t:=29257) (u:=32768)
      (by decide) (l:=910753792) (h:=958693376) rfl rfl plus4Rate1710x minus4Rate1527x
      (Fast6.endpoints reduced11 band11_5))
      (Bands.prune (j:=1710) (k:=1527) (s:=29257) (t:=30720) (u:=32768)
      (by decide) (l:=958693376) (h:=1006632960) rfl rfl plus4Rate1710x minus4Rate1527x
      (Fast6.endpoints reduced11 band11_6)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1710) (k:=1527) (s:=30720) (t:=32182) (u:=32768)
      (by decide) (l:=1006632960) (h:=1054539776) rfl rfl plus4Rate1710x minus4Rate1527x
      (Fast6.endpoints reduced11 band11_7))
      (Bands.join
      (Bands.prune (j:=1710) (k:=1527) (s:=32182) (t:=33645) (u:=32768)
      (by decide) (l:=1054539776) (h:=1102479360) rfl rfl plus4Rate1710x minus4Rate1527x
      (Fast6.endpoints reduced11 band11_8))
      (Bands.prune (j:=1710) (k:=1527) (s:=33645) (t:=35108) (u:=32768)
      (by decide) (l:=1102479360) (h:=1150418944) rfl rfl plus4Rate1710x minus4Rate1527x
      (Fast6.endpoints reduced11 band11_9))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1710) (k:=1527) (s:=35108) (t:=36571) (u:=32768)
      (by decide) (l:=1150418944) (h:=1198358528) rfl rfl plus4Rate1710x minus4Rate1527x
      (Fast6.endpoints reduced11 band11_10))
      (Bands.prune (j:=1710) (k:=1527) (s:=36571) (t:=38034) (u:=32768)
      (by decide) (l:=1198358528) (h:=1246298112) rfl rfl plus4Rate1710x minus4Rate1527x
      (Fast6.endpoints reduced11 band11_11)))
      (Bands.join
      (Bands.prune (j:=1710) (k:=1527) (s:=38034) (t:=39497) (u:=32768)
      (by decide) (l:=1246298112) (h:=1294237696) rfl rfl plus4Rate1710x minus4Rate1527x
      (Fast6.endpoints reduced11 band11_12))
      (Bands.prune (j:=1710) (k:=1527) (s:=39497) (t:=40960) (u:=32768)
      (by decide) (l:=1294237696) (h:=1342177280) rfl rfl plus4Rate1710x minus4Rate1527x
      (Fast6.endpoints reduced11 band11_13))))))

theorem wide11 : Bands.Band plus4 minus4 fees4 0 671088640 1342177280 :=
  strip11

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
