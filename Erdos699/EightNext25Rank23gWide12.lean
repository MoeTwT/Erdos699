module

public import Erdos699.EightNext25Rank23gWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate29x :
    Bands.exactRates (plus4.take 29) = true := by
  decide +kernel

private theorem minus4Rate62x :
    Bands.exactRates (minus4.take 62) = true := by
  decide +kernel

private theorem reduced12 :
    Fast6.ready (Bands.reduced plus4 minus4 29 62)
      (Bands.reduced minus4 plus4 62 29) 568881788 32339328161376 3600000 = true := by
  decide +kernel

private theorem band12_0 :
    Fast6.band (Bands.reduced plus4 minus4 29 62)
      (Bands.reduced minus4 plus4 62 29) fees4
      ((minus4.take 62).map Term.w).sum 61 1024 24576 25941 568881788 32339328161376 37 3600000 = true := by
  decide +kernel

private theorem band12_1 :
    Fast6.band (Bands.reduced plus4 minus4 29 62)
      (Bands.reduced minus4 plus4 62 29) fees4
      ((minus4.take 62).map Term.w).sum 61 1024 25941 27306 568881788 32339328161376 37 3600000 = true := by
  decide +kernel

private theorem band12_2 :
    Fast6.band (Bands.reduced plus4 minus4 29 62)
      (Bands.reduced minus4 plus4 62 29) fees4
      ((minus4.take 62).map Term.w).sum 61 1024 27306 28672 568881788 32339328161376 37 3600000 = true := by
  decide +kernel

private theorem band12_3 :
    Fast6.band (Bands.reduced plus4 minus4 29 62)
      (Bands.reduced minus4 plus4 62 29) fees4
      ((minus4.take 62).map Term.w).sum 61 1024 28672 30037 568881788 32339328161376 37 3600000 = true := by
  decide +kernel

private theorem band12_4 :
    Fast6.band (Bands.reduced plus4 minus4 29 62)
      (Bands.reduced minus4 plus4 62 29) fees4
      ((minus4.take 62).map Term.w).sum 61 1024 30037 31402 568881788 32339328161376 37 3600000 = true := by
  decide +kernel

private theorem band12_5 :
    Fast6.band (Bands.reduced plus4 minus4 29 62)
      (Bands.reduced minus4 plus4 62 29) fees4
      ((minus4.take 62).map Term.w).sum 62 1024 31402 32768 568881788 32339328161376 37 3600000 = true := by
  decide +kernel

private theorem band12_6 :
    Fast6.band (Bands.reduced plus4 minus4 29 62)
      (Bands.reduced minus4 plus4 62 29) fees4
      ((minus4.take 62).map Term.w).sum 62 1024 32768 34133 568881788 32339328161376 37 3600000 = true := by
  decide +kernel

private theorem band12_7 :
    Fast6.band (Bands.reduced plus4 minus4 29 62)
      (Bands.reduced minus4 plus4 62 29) fees4
      ((minus4.take 62).map Term.w).sum 62 1024 34133 35498 568881788 32339328161376 37 3600000 = true := by
  decide +kernel

private theorem band12_8 :
    Fast6.band (Bands.reduced plus4 minus4 29 62)
      (Bands.reduced minus4 plus4 62 29) fees4
      ((minus4.take 62).map Term.w).sum 62 1024 35498 36864 568881788 32339328161376 37 3600000 = true := by
  decide +kernel

private theorem strip12 : Bands.Band plus4 minus4 fees4 0 25165824 37748736 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=29) (k:=62) (s:=24576) (t:=25941) (u:=1024)
      (by decide) (l:=25165824) (h:=26563584) rfl rfl plus4Rate29x minus4Rate62x
      (Fast6.endpoints reduced12 band12_0))
      (Bands.prune (j:=29) (k:=62) (s:=25941) (t:=27306) (u:=1024)
      (by decide) (l:=26563584) (h:=27961344) rfl rfl plus4Rate29x minus4Rate62x
      (Fast6.endpoints reduced12 band12_1)))
      (Bands.join
      (Bands.prune (j:=29) (k:=62) (s:=27306) (t:=28672) (u:=1024)
      (by decide) (l:=27961344) (h:=29360128) rfl rfl plus4Rate29x minus4Rate62x
      (Fast6.endpoints reduced12 band12_2))
      (Bands.prune (j:=29) (k:=62) (s:=28672) (t:=30037) (u:=1024)
      (by decide) (l:=29360128) (h:=30757888) rfl rfl plus4Rate29x minus4Rate62x
      (Fast6.endpoints reduced12 band12_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=29) (k:=62) (s:=30037) (t:=31402) (u:=1024)
      (by decide) (l:=30757888) (h:=32155648) rfl rfl plus4Rate29x minus4Rate62x
      (Fast6.endpoints reduced12 band12_4))
      (Bands.prune (j:=29) (k:=62) (s:=31402) (t:=32768) (u:=1024)
      (by decide) (l:=32155648) (h:=33554432) rfl rfl plus4Rate29x minus4Rate62x
      (Fast6.endpoints reduced12 band12_5)))
      (Bands.join
      (Bands.prune (j:=29) (k:=62) (s:=32768) (t:=34133) (u:=1024)
      (by decide) (l:=33554432) (h:=34952192) rfl rfl plus4Rate29x minus4Rate62x
      (Fast6.endpoints reduced12 band12_6))
      (Bands.join
      (Bands.prune (j:=29) (k:=62) (s:=34133) (t:=35498) (u:=1024)
      (by decide) (l:=34952192) (h:=36349952) rfl rfl plus4Rate29x minus4Rate62x
      (Fast6.endpoints reduced12 band12_7))
      (Bands.prune (j:=29) (k:=62) (s:=35498) (t:=36864) (u:=1024)
      (by decide) (l:=36349952) (h:=37748736) rfl rfl plus4Rate29x minus4Rate62x
      (Fast6.endpoints reduced12 band12_8))))))

theorem wide12 : Bands.Band plus4 minus4 fees4 0 25165824 37748736 :=
  strip12

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
