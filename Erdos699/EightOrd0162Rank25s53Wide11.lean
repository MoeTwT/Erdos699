module

public import Erdos699.EightOrd0162Rank25s53Weights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s53Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate1038x :
    Bands.exactRates (plus4.take 1038) = true := by
  decide +kernel

private theorem minus4Rate1025x :
    Bands.exactRates (minus4.take 1025) = true := by
  decide +kernel

private theorem reduced11 :
    Fast6.ready (Bands.reduced plus4 minus4 1038 1025)
      (Bands.reduced minus4 plus4 1025 1038) 138989152 22772768256588 1176000 = true := by
  decide +kernel

private theorem band11_0 :
    Fast6.band (Bands.reduced plus4 minus4 1038 1025)
      (Bands.reduced minus4 plus4 1025 1038) fees4
      ((minus4.take 1025).map Term.w).sum 62 32768 12288 13653 138989152 22772768256588 34 1176000 = true := by
  decide +kernel

private theorem band11_1 :
    Fast6.band (Bands.reduced plus4 minus4 1038 1025)
      (Bands.reduced minus4 plus4 1025 1038) fees4
      ((minus4.take 1025).map Term.w).sum 63 32768 13653 15018 138989152 22772768256588 35 1176000 = true := by
  decide +kernel

private theorem band11_2 :
    Fast6.band (Bands.reduced plus4 minus4 1038 1025)
      (Bands.reduced minus4 plus4 1025 1038) fees4
      ((minus4.take 1025).map Term.w).sum 64 32768 15018 16384 138989152 22772768256588 35 1176000 = true := by
  decide +kernel

private theorem band11_3 :
    Fast6.band (Bands.reduced plus4 minus4 1038 1025)
      (Bands.reduced minus4 plus4 1025 1038) fees4
      ((minus4.take 1025).map Term.w).sum 64 32768 16384 17749 138989152 22772768256588 35 1176000 = true := by
  decide +kernel

private theorem band11_4 :
    Fast6.band (Bands.reduced plus4 minus4 1038 1025)
      (Bands.reduced minus4 plus4 1025 1038) fees4
      ((minus4.take 1025).map Term.w).sum 64 32768 17749 19114 138989152 22772768256588 35 1176000 = true := by
  decide +kernel

private theorem band11_5 :
    Fast6.band (Bands.reduced plus4 minus4 1038 1025)
      (Bands.reduced minus4 plus4 1025 1038) fees4
      ((minus4.take 1025).map Term.w).sum 64 32768 19114 20480 138989152 22772768256588 35 1176000 = true := by
  decide +kernel

private theorem band11_6 :
    Fast6.band (Bands.reduced plus4 minus4 1038 1025)
      (Bands.reduced minus4 plus4 1025 1038) fees4
      ((minus4.take 1025).map Term.w).sum 64 32768 20480 21845 138989152 22772768256588 35 1176000 = true := by
  decide +kernel

private theorem band11_7 :
    Fast6.band (Bands.reduced plus4 minus4 1038 1025)
      (Bands.reduced minus4 plus4 1025 1038) fees4
      ((minus4.take 1025).map Term.w).sum 64 32768 21845 23210 138989152 22772768256588 35 1176000 = true := by
  decide +kernel

private theorem band11_8 :
    Fast6.band (Bands.reduced plus4 minus4 1038 1025)
      (Bands.reduced minus4 plus4 1025 1038) fees4
      ((minus4.take 1025).map Term.w).sum 64 32768 23210 24576 138989152 22772768256588 35 1176000 = true := by
  decide +kernel

private theorem strip11 : Bands.Band plus4 minus4 fees4 0 402653184 805306368 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1038) (k:=1025) (s:=12288) (t:=13653) (u:=32768)
      (by decide) (l:=402653184) (h:=447381504) rfl rfl plus4Rate1038x minus4Rate1025x
      (Fast6.endpoints reduced11 band11_0))
      (Bands.prune (j:=1038) (k:=1025) (s:=13653) (t:=15018) (u:=32768)
      (by decide) (l:=447381504) (h:=492109824) rfl rfl plus4Rate1038x minus4Rate1025x
      (Fast6.endpoints reduced11 band11_1)))
      (Bands.join
      (Bands.prune (j:=1038) (k:=1025) (s:=15018) (t:=16384) (u:=32768)
      (by decide) (l:=492109824) (h:=536870912) rfl rfl plus4Rate1038x minus4Rate1025x
      (Fast6.endpoints reduced11 band11_2))
      (Bands.prune (j:=1038) (k:=1025) (s:=16384) (t:=17749) (u:=32768)
      (by decide) (l:=536870912) (h:=581599232) rfl rfl plus4Rate1038x minus4Rate1025x
      (Fast6.endpoints reduced11 band11_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1038) (k:=1025) (s:=17749) (t:=19114) (u:=32768)
      (by decide) (l:=581599232) (h:=626327552) rfl rfl plus4Rate1038x minus4Rate1025x
      (Fast6.endpoints reduced11 band11_4))
      (Bands.prune (j:=1038) (k:=1025) (s:=19114) (t:=20480) (u:=32768)
      (by decide) (l:=626327552) (h:=671088640) rfl rfl plus4Rate1038x minus4Rate1025x
      (Fast6.endpoints reduced11 band11_5)))
      (Bands.join
      (Bands.prune (j:=1038) (k:=1025) (s:=20480) (t:=21845) (u:=32768)
      (by decide) (l:=671088640) (h:=715816960) rfl rfl plus4Rate1038x minus4Rate1025x
      (Fast6.endpoints reduced11 band11_6))
      (Bands.join
      (Bands.prune (j:=1038) (k:=1025) (s:=21845) (t:=23210) (u:=32768)
      (by decide) (l:=715816960) (h:=760545280) rfl rfl plus4Rate1038x minus4Rate1025x
      (Fast6.endpoints reduced11 band11_7))
      (Bands.prune (j:=1038) (k:=1025) (s:=23210) (t:=24576) (u:=32768)
      (by decide) (l:=760545280) (h:=805306368) rfl rfl plus4Rate1038x minus4Rate1025x
      (Fast6.endpoints reduced11 band11_8))))))

theorem wide11 : Bands.Band plus4 minus4 fees4 0 402653184 805306368 :=
  strip11

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s53Floor
