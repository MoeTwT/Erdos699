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

private theorem plus4Rate441x :
    Bands.exactRates (plus4.take 441) = true := by
  decide +kernel

private theorem minus4Rate418x :
    Bands.exactRates (minus4.take 418) = true := by
  decide +kernel

private theorem reduced8 :
    Fast6.ready (Bands.reduced plus4 minus4 441 418)
      (Bands.reduced minus4 plus4 418 441) 288157065 12690732295626 1176000 = true := by
  decide +kernel

private theorem band8_0 :
    Fast6.band (Bands.reduced plus4 minus4 441 418)
      (Bands.reduced minus4 plus4 418 441) fees4
      ((minus4.take 418).map Term.w).sum 59 3072 12288 13653 288157065 12690732295626 34 1176000 = true := by
  decide +kernel

private theorem band8_1 :
    Fast6.band (Bands.reduced plus4 minus4 441 418)
      (Bands.reduced minus4 plus4 418 441) fees4
      ((minus4.take 418).map Term.w).sum 60 3072 13653 15018 288157065 12690732295626 35 1176000 = true := by
  decide +kernel

private theorem band8_2 :
    Fast6.band (Bands.reduced plus4 minus4 441 418)
      (Bands.reduced minus4 plus4 418 441) fees4
      ((minus4.take 418).map Term.w).sum 60 3072 15018 16384 288157065 12690732295626 35 1176000 = true := by
  decide +kernel

private theorem band8_3 :
    Fast6.band (Bands.reduced plus4 minus4 441 418)
      (Bands.reduced minus4 plus4 418 441) fees4
      ((minus4.take 418).map Term.w).sum 60 3072 16384 17749 288157065 12690732295626 35 1176000 = true := by
  decide +kernel

private theorem band8_4 :
    Fast6.band (Bands.reduced plus4 minus4 441 418)
      (Bands.reduced minus4 plus4 418 441) fees4
      ((minus4.take 418).map Term.w).sum 60 3072 17749 19114 288157065 12690732295626 35 1176000 = true := by
  decide +kernel

private theorem band8_5 :
    Fast6.band (Bands.reduced plus4 minus4 441 418)
      (Bands.reduced minus4 plus4 418 441) fees4
      ((minus4.take 418).map Term.w).sum 60 3072 19114 20480 288157065 12690732295626 35 1176000 = true := by
  decide +kernel

private theorem band8_6 :
    Fast6.band (Bands.reduced plus4 minus4 441 418)
      (Bands.reduced minus4 plus4 418 441) fees4
      ((minus4.take 418).map Term.w).sum 60 3072 20480 21845 288157065 12690732295626 35 1176000 = true := by
  decide +kernel

private theorem band8_7 :
    Fast6.band (Bands.reduced plus4 minus4 441 418)
      (Bands.reduced minus4 plus4 418 441) fees4
      ((minus4.take 418).map Term.w).sum 61 3072 21845 23210 288157065 12690732295626 35 1176000 = true := by
  decide +kernel

private theorem band8_8 :
    Fast6.band (Bands.reduced plus4 minus4 441 418)
      (Bands.reduced minus4 plus4 418 441) fees4
      ((minus4.take 418).map Term.w).sum 61 3072 23210 24576 288157065 12690732295626 35 1176000 = true := by
  decide +kernel

private theorem strip8 : Bands.Band plus4 minus4 fees4 0 37748736 75497472 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=441) (k:=418) (s:=12288) (t:=13653) (u:=3072)
      (by decide) (l:=37748736) (h:=41942016) rfl rfl plus4Rate441x minus4Rate418x
      (Fast6.endpoints reduced8 band8_0))
      (Bands.prune (j:=441) (k:=418) (s:=13653) (t:=15018) (u:=3072)
      (by decide) (l:=41942016) (h:=46135296) rfl rfl plus4Rate441x minus4Rate418x
      (Fast6.endpoints reduced8 band8_1)))
      (Bands.join
      (Bands.prune (j:=441) (k:=418) (s:=15018) (t:=16384) (u:=3072)
      (by decide) (l:=46135296) (h:=50331648) rfl rfl plus4Rate441x minus4Rate418x
      (Fast6.endpoints reduced8 band8_2))
      (Bands.prune (j:=441) (k:=418) (s:=16384) (t:=17749) (u:=3072)
      (by decide) (l:=50331648) (h:=54524928) rfl rfl plus4Rate441x minus4Rate418x
      (Fast6.endpoints reduced8 band8_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=441) (k:=418) (s:=17749) (t:=19114) (u:=3072)
      (by decide) (l:=54524928) (h:=58718208) rfl rfl plus4Rate441x minus4Rate418x
      (Fast6.endpoints reduced8 band8_4))
      (Bands.prune (j:=441) (k:=418) (s:=19114) (t:=20480) (u:=3072)
      (by decide) (l:=58718208) (h:=62914560) rfl rfl plus4Rate441x minus4Rate418x
      (Fast6.endpoints reduced8 band8_5)))
      (Bands.join
      (Bands.prune (j:=441) (k:=418) (s:=20480) (t:=21845) (u:=3072)
      (by decide) (l:=62914560) (h:=67107840) rfl rfl plus4Rate441x minus4Rate418x
      (Fast6.endpoints reduced8 band8_6))
      (Bands.join
      (Bands.prune (j:=441) (k:=418) (s:=21845) (t:=23210) (u:=3072)
      (by decide) (l:=67107840) (h:=71301120) rfl rfl plus4Rate441x minus4Rate418x
      (Fast6.endpoints reduced8 band8_7))
      (Bands.prune (j:=441) (k:=418) (s:=23210) (t:=24576) (u:=3072)
      (by decide) (l:=71301120) (h:=75497472) rfl rfl plus4Rate441x minus4Rate418x
      (Fast6.endpoints reduced8 band8_8))))))

theorem wide8 : Bands.Band plus4 minus4 fees4 0 37748736 75497472 :=
  strip8

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s46Floor
