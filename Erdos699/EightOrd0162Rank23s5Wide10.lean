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

private theorem plus4Rate1334x :
    Bands.exactRates (plus4.take 1334) = true := by
  decide +kernel

private theorem minus4Rate1155x :
    Bands.exactRates (minus4.take 1155) = true := by
  decide +kernel

private theorem reduced10 :
    Fast6.ready (Bands.reduced plus4 minus4 1334 1155)
      (Bands.reduced minus4 plus4 1155 1334) 153733245 33723645042784 3600000 = true := by
  decide +kernel

private theorem band10_0 :
    Fast6.band (Bands.reduced plus4 minus4 1334 1155)
      (Bands.reduced minus4 plus4 1155 1334) fees4
      ((minus4.take 1155).map Term.w).sum 65 16384 20480 21942 153733245 33723645042784 37 3600000 = true := by
  decide +kernel

private theorem band10_1 :
    Fast6.band (Bands.reduced plus4 minus4 1334 1155)
      (Bands.reduced minus4 plus4 1155 1334) fees4
      ((minus4.take 1155).map Term.w).sum 65 16384 21942 23405 153733245 33723645042784 37 3600000 = true := by
  decide +kernel

private theorem band10_2 :
    Fast6.band (Bands.reduced plus4 minus4 1334 1155)
      (Bands.reduced minus4 plus4 1155 1334) fees4
      ((minus4.take 1155).map Term.w).sum 65 16384 23405 24868 153733245 33723645042784 37 3600000 = true := by
  decide +kernel

private theorem band10_3 :
    Fast6.band (Bands.reduced plus4 minus4 1334 1155)
      (Bands.reduced minus4 plus4 1155 1334) fees4
      ((minus4.take 1155).map Term.w).sum 65 16384 24868 26331 153733245 33723645042784 37 3600000 = true := by
  decide +kernel

private theorem band10_4 :
    Fast6.band (Bands.reduced plus4 minus4 1334 1155)
      (Bands.reduced minus4 plus4 1155 1334) fees4
      ((minus4.take 1155).map Term.w).sum 65 16384 26331 27794 153733245 33723645042784 37 3600000 = true := by
  decide +kernel

private theorem band10_5 :
    Fast6.band (Bands.reduced plus4 minus4 1334 1155)
      (Bands.reduced minus4 plus4 1155 1334) fees4
      ((minus4.take 1155).map Term.w).sum 65 16384 27794 29257 153733245 33723645042784 37 3600000 = true := by
  decide +kernel

private theorem band10_6 :
    Fast6.band (Bands.reduced plus4 minus4 1334 1155)
      (Bands.reduced minus4 plus4 1155 1334) fees4
      ((minus4.take 1155).map Term.w).sum 65 16384 29257 30720 153733245 33723645042784 37 3600000 = true := by
  decide +kernel

private theorem band10_7 :
    Fast6.band (Bands.reduced plus4 minus4 1334 1155)
      (Bands.reduced minus4 plus4 1155 1334) fees4
      ((minus4.take 1155).map Term.w).sum 65 16384 30720 32182 153733245 33723645042784 37 3600000 = true := by
  decide +kernel

private theorem band10_8 :
    Fast6.band (Bands.reduced plus4 minus4 1334 1155)
      (Bands.reduced minus4 plus4 1155 1334) fees4
      ((minus4.take 1155).map Term.w).sum 66 16384 32182 33645 153733245 33723645042784 37 3600000 = true := by
  decide +kernel

private theorem band10_9 :
    Fast6.band (Bands.reduced plus4 minus4 1334 1155)
      (Bands.reduced minus4 plus4 1155 1334) fees4
      ((minus4.take 1155).map Term.w).sum 66 16384 33645 35108 153733245 33723645042784 37 3600000 = true := by
  decide +kernel

private theorem band10_10 :
    Fast6.band (Bands.reduced plus4 minus4 1334 1155)
      (Bands.reduced minus4 plus4 1155 1334) fees4
      ((minus4.take 1155).map Term.w).sum 66 16384 35108 36571 153733245 33723645042784 37 3600000 = true := by
  decide +kernel

private theorem band10_11 :
    Fast6.band (Bands.reduced plus4 minus4 1334 1155)
      (Bands.reduced minus4 plus4 1155 1334) fees4
      ((minus4.take 1155).map Term.w).sum 66 16384 36571 38034 153733245 33723645042784 37 3600000 = true := by
  decide +kernel

private theorem band10_12 :
    Fast6.band (Bands.reduced plus4 minus4 1334 1155)
      (Bands.reduced minus4 plus4 1155 1334) fees4
      ((minus4.take 1155).map Term.w).sum 67 16384 38034 39497 153733245 33723645042784 38 3600000 = true := by
  decide +kernel

private theorem band10_13 :
    Fast6.band (Bands.reduced plus4 minus4 1334 1155)
      (Bands.reduced minus4 plus4 1155 1334) fees4
      ((minus4.take 1155).map Term.w).sum 67 16384 39497 40960 153733245 33723645042784 38 3600000 = true := by
  decide +kernel

private theorem strip10 : Bands.Band plus4 minus4 fees4 0 335544320 671088640 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1334) (k:=1155) (s:=20480) (t:=21942) (u:=16384)
      (by decide) (l:=335544320) (h:=359497728) rfl rfl plus4Rate1334x minus4Rate1155x
      (Fast6.endpoints reduced10 band10_0))
      (Bands.join
      (Bands.prune (j:=1334) (k:=1155) (s:=21942) (t:=23405) (u:=16384)
      (by decide) (l:=359497728) (h:=383467520) rfl rfl plus4Rate1334x minus4Rate1155x
      (Fast6.endpoints reduced10 band10_1))
      (Bands.prune (j:=1334) (k:=1155) (s:=23405) (t:=24868) (u:=16384)
      (by decide) (l:=383467520) (h:=407437312) rfl rfl plus4Rate1334x minus4Rate1155x
      (Fast6.endpoints reduced10 band10_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1334) (k:=1155) (s:=24868) (t:=26331) (u:=16384)
      (by decide) (l:=407437312) (h:=431407104) rfl rfl plus4Rate1334x minus4Rate1155x
      (Fast6.endpoints reduced10 band10_3))
      (Bands.prune (j:=1334) (k:=1155) (s:=26331) (t:=27794) (u:=16384)
      (by decide) (l:=431407104) (h:=455376896) rfl rfl plus4Rate1334x minus4Rate1155x
      (Fast6.endpoints reduced10 band10_4)))
      (Bands.join
      (Bands.prune (j:=1334) (k:=1155) (s:=27794) (t:=29257) (u:=16384)
      (by decide) (l:=455376896) (h:=479346688) rfl rfl plus4Rate1334x minus4Rate1155x
      (Fast6.endpoints reduced10 band10_5))
      (Bands.prune (j:=1334) (k:=1155) (s:=29257) (t:=30720) (u:=16384)
      (by decide) (l:=479346688) (h:=503316480) rfl rfl plus4Rate1334x minus4Rate1155x
      (Fast6.endpoints reduced10 band10_6)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1334) (k:=1155) (s:=30720) (t:=32182) (u:=16384)
      (by decide) (l:=503316480) (h:=527269888) rfl rfl plus4Rate1334x minus4Rate1155x
      (Fast6.endpoints reduced10 band10_7))
      (Bands.join
      (Bands.prune (j:=1334) (k:=1155) (s:=32182) (t:=33645) (u:=16384)
      (by decide) (l:=527269888) (h:=551239680) rfl rfl plus4Rate1334x minus4Rate1155x
      (Fast6.endpoints reduced10 band10_8))
      (Bands.prune (j:=1334) (k:=1155) (s:=33645) (t:=35108) (u:=16384)
      (by decide) (l:=551239680) (h:=575209472) rfl rfl plus4Rate1334x minus4Rate1155x
      (Fast6.endpoints reduced10 band10_9))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1334) (k:=1155) (s:=35108) (t:=36571) (u:=16384)
      (by decide) (l:=575209472) (h:=599179264) rfl rfl plus4Rate1334x minus4Rate1155x
      (Fast6.endpoints reduced10 band10_10))
      (Bands.prune (j:=1334) (k:=1155) (s:=36571) (t:=38034) (u:=16384)
      (by decide) (l:=599179264) (h:=623149056) rfl rfl plus4Rate1334x minus4Rate1155x
      (Fast6.endpoints reduced10 band10_11)))
      (Bands.join
      (Bands.prune (j:=1334) (k:=1155) (s:=38034) (t:=39497) (u:=16384)
      (by decide) (l:=623149056) (h:=647118848) rfl rfl plus4Rate1334x minus4Rate1155x
      (Fast6.endpoints reduced10 band10_12))
      (Bands.prune (j:=1334) (k:=1155) (s:=39497) (t:=40960) (u:=16384)
      (by decide) (l:=647118848) (h:=671088640) rfl rfl plus4Rate1334x minus4Rate1155x
      (Fast6.endpoints reduced10 band10_13))))))

theorem wide10 : Bands.Band plus4 minus4 fees4 0 335544320 671088640 :=
  strip10

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
