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

private theorem plus4Rate230x :
    Bands.exactRates (plus4.take 230) = true := by
  decide +kernel

private theorem minus4Rate243x :
    Bands.exactRates (minus4.take 243) = true := by
  decide +kernel

private theorem reduced8 :
    Fast6.ready (Bands.reduced plus4 minus4 230 243)
      (Bands.reduced minus4 plus4 243 230) 399344003 26296661871966 1176000 = true := by
  decide +kernel

private theorem band8_0 :
    Fast6.band (Bands.reduced plus4 minus4 230 243)
      (Bands.reduced minus4 plus4 243 230) fees4
      ((minus4.take 243).map Term.w).sum 59 4096 12288 13653 399344003 26296661871966 34 1176000 = true := by
  decide +kernel

private theorem band8_1 :
    Fast6.band (Bands.reduced plus4 minus4 230 243)
      (Bands.reduced minus4 plus4 243 230) fees4
      ((minus4.take 243).map Term.w).sum 60 4096 13653 15018 399344003 26296661871966 35 1176000 = true := by
  decide +kernel

private theorem band8_2 :
    Fast6.band (Bands.reduced plus4 minus4 230 243)
      (Bands.reduced minus4 plus4 243 230) fees4
      ((minus4.take 243).map Term.w).sum 61 4096 15018 16384 399344003 26296661871966 35 1176000 = true := by
  decide +kernel

private theorem band8_3 :
    Fast6.band (Bands.reduced plus4 minus4 230 243)
      (Bands.reduced minus4 plus4 243 230) fees4
      ((minus4.take 243).map Term.w).sum 61 4096 16384 17749 399344003 26296661871966 35 1176000 = true := by
  decide +kernel

private theorem band8_4 :
    Fast6.band (Bands.reduced plus4 minus4 230 243)
      (Bands.reduced minus4 plus4 243 230) fees4
      ((minus4.take 243).map Term.w).sum 61 4096 17749 19114 399344003 26296661871966 35 1176000 = true := by
  decide +kernel

private theorem band8_5 :
    Fast6.band (Bands.reduced plus4 minus4 230 243)
      (Bands.reduced minus4 plus4 243 230) fees4
      ((minus4.take 243).map Term.w).sum 61 4096 19114 20480 399344003 26296661871966 35 1176000 = true := by
  decide +kernel

private theorem band8_6 :
    Fast6.band (Bands.reduced plus4 minus4 230 243)
      (Bands.reduced minus4 plus4 243 230) fees4
      ((minus4.take 243).map Term.w).sum 61 4096 20480 21845 399344003 26296661871966 35 1176000 = true := by
  decide +kernel

private theorem band8_7 :
    Fast6.band (Bands.reduced plus4 minus4 230 243)
      (Bands.reduced minus4 plus4 243 230) fees4
      ((minus4.take 243).map Term.w).sum 61 4096 21845 23210 399344003 26296661871966 35 1176000 = true := by
  decide +kernel

private theorem band8_8 :
    Fast6.band (Bands.reduced plus4 minus4 230 243)
      (Bands.reduced minus4 plus4 243 230) fees4
      ((minus4.take 243).map Term.w).sum 61 4096 23210 24576 399344003 26296661871966 35 1176000 = true := by
  decide +kernel

private theorem strip8 : Bands.Band plus4 minus4 fees4 0 50331648 100663296 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=230) (k:=243) (s:=12288) (t:=13653) (u:=4096)
      (by decide) (l:=50331648) (h:=55922688) rfl rfl plus4Rate230x minus4Rate243x
      (Fast6.endpoints reduced8 band8_0))
      (Bands.prune (j:=230) (k:=243) (s:=13653) (t:=15018) (u:=4096)
      (by decide) (l:=55922688) (h:=61513728) rfl rfl plus4Rate230x minus4Rate243x
      (Fast6.endpoints reduced8 band8_1)))
      (Bands.join
      (Bands.prune (j:=230) (k:=243) (s:=15018) (t:=16384) (u:=4096)
      (by decide) (l:=61513728) (h:=67108864) rfl rfl plus4Rate230x minus4Rate243x
      (Fast6.endpoints reduced8 band8_2))
      (Bands.prune (j:=230) (k:=243) (s:=16384) (t:=17749) (u:=4096)
      (by decide) (l:=67108864) (h:=72699904) rfl rfl plus4Rate230x minus4Rate243x
      (Fast6.endpoints reduced8 band8_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=230) (k:=243) (s:=17749) (t:=19114) (u:=4096)
      (by decide) (l:=72699904) (h:=78290944) rfl rfl plus4Rate230x minus4Rate243x
      (Fast6.endpoints reduced8 band8_4))
      (Bands.prune (j:=230) (k:=243) (s:=19114) (t:=20480) (u:=4096)
      (by decide) (l:=78290944) (h:=83886080) rfl rfl plus4Rate230x minus4Rate243x
      (Fast6.endpoints reduced8 band8_5)))
      (Bands.join
      (Bands.prune (j:=230) (k:=243) (s:=20480) (t:=21845) (u:=4096)
      (by decide) (l:=83886080) (h:=89477120) rfl rfl plus4Rate230x minus4Rate243x
      (Fast6.endpoints reduced8 band8_6))
      (Bands.join
      (Bands.prune (j:=230) (k:=243) (s:=21845) (t:=23210) (u:=4096)
      (by decide) (l:=89477120) (h:=95068160) rfl rfl plus4Rate230x minus4Rate243x
      (Fast6.endpoints reduced8 band8_7))
      (Bands.prune (j:=230) (k:=243) (s:=23210) (t:=24576) (u:=4096)
      (by decide) (l:=95068160) (h:=100663296) rfl rfl plus4Rate230x minus4Rate243x
      (Fast6.endpoints reduced8 band8_8))))))

theorem wide8 : Bands.Band plus4 minus4 fees4 0 50331648 100663296 :=
  strip8

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s53Floor
