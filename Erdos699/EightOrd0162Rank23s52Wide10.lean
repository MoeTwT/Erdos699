module

public import Erdos699.EightOrd0162Rank23s52Weights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate1341x :
    Bands.exactRates (plus4.take 1341) = true := by
  decide +kernel

private theorem minus4Rate1196x :
    Bands.exactRates (minus4.take 1196) = true := by
  decide +kernel

private theorem reduced10 :
    Fast6.ready (Bands.reduced plus4 minus4 1341 1196)
      (Bands.reduced minus4 plus4 1196 1341) 132763155 21419893534188 2255882 = true := by
  decide +kernel

private theorem band10_0 :
    Fast6.band (Bands.reduced plus4 minus4 1341 1196)
      (Bands.reduced minus4 plus4 1196 1341) fees4
      ((minus4.take 1196).map Term.w).sum 64 16384 15360 16756 132763155 21419893534188 36 2255882 = true := by
  decide +kernel

private theorem band10_1 :
    Fast6.band (Bands.reduced plus4 minus4 1341 1196)
      (Bands.reduced minus4 plus4 1196 1341) fees4
      ((minus4.take 1196).map Term.w).sum 64 16384 16756 18152 132763155 21419893534188 36 2255882 = true := by
  decide +kernel

private theorem band10_2 :
    Fast6.band (Bands.reduced plus4 minus4 1341 1196)
      (Bands.reduced minus4 plus4 1196 1341) fees4
      ((minus4.take 1196).map Term.w).sum 64 16384 18152 19549 132763155 21419893534188 36 2255882 = true := by
  decide +kernel

private theorem band10_3 :
    Fast6.band (Bands.reduced plus4 minus4 1341 1196)
      (Bands.reduced minus4 plus4 1196 1341) fees4
      ((minus4.take 1196).map Term.w).sum 64 16384 19549 20945 132763155 21419893534188 36 2255882 = true := by
  decide +kernel

private theorem band10_4 :
    Fast6.band (Bands.reduced plus4 minus4 1341 1196)
      (Bands.reduced minus4 plus4 1196 1341) fees4
      ((minus4.take 1196).map Term.w).sum 64 16384 20945 22341 132763155 21419893534188 36 2255882 = true := by
  decide +kernel

private theorem band10_5 :
    Fast6.band (Bands.reduced plus4 minus4 1341 1196)
      (Bands.reduced minus4 plus4 1196 1341) fees4
      ((minus4.take 1196).map Term.w).sum 64 16384 22341 23738 132763155 21419893534188 36 2255882 = true := by
  decide +kernel

private theorem band10_6 :
    Fast6.band (Bands.reduced plus4 minus4 1341 1196)
      (Bands.reduced minus4 plus4 1196 1341) fees4
      ((minus4.take 1196).map Term.w).sum 64 16384 23738 25134 132763155 21419893534188 36 2255882 = true := by
  decide +kernel

private theorem band10_7 :
    Fast6.band (Bands.reduced plus4 minus4 1341 1196)
      (Bands.reduced minus4 plus4 1196 1341) fees4
      ((minus4.take 1196).map Term.w).sum 64 16384 25134 26530 132763155 21419893534188 36 2255882 = true := by
  decide +kernel

private theorem band10_8 :
    Fast6.band (Bands.reduced plus4 minus4 1341 1196)
      (Bands.reduced minus4 plus4 1196 1341) fees4
      ((minus4.take 1196).map Term.w).sum 64 16384 26530 27927 132763155 21419893534188 36 2255882 = true := by
  decide +kernel

private theorem band10_9 :
    Fast6.band (Bands.reduced plus4 minus4 1341 1196)
      (Bands.reduced minus4 plus4 1196 1341) fees4
      ((minus4.take 1196).map Term.w).sum 64 16384 27927 29323 132763155 21419893534188 36 2255882 = true := by
  decide +kernel

private theorem band10_10 :
    Fast6.band (Bands.reduced plus4 minus4 1341 1196)
      (Bands.reduced minus4 plus4 1196 1341) fees4
      ((minus4.take 1196).map Term.w).sum 65 16384 29323 30720 132763155 21419893534188 37 2255882 = true := by
  decide +kernel

private theorem strip10 : Bands.Band plus4 minus4 fees4 0 251658240 503316480 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1341) (k:=1196) (s:=15360) (t:=16756) (u:=16384)
      (by decide) (l:=251658240) (h:=274530304) rfl rfl plus4Rate1341x minus4Rate1196x
      (Fast6.endpoints reduced10 band10_0))
      (Bands.prune (j:=1341) (k:=1196) (s:=16756) (t:=18152) (u:=16384)
      (by decide) (l:=274530304) (h:=297402368) rfl rfl plus4Rate1341x minus4Rate1196x
      (Fast6.endpoints reduced10 band10_1)))
      (Bands.join
      (Bands.prune (j:=1341) (k:=1196) (s:=18152) (t:=19549) (u:=16384)
      (by decide) (l:=297402368) (h:=320290816) rfl rfl plus4Rate1341x minus4Rate1196x
      (Fast6.endpoints reduced10 band10_2))
      (Bands.join
      (Bands.prune (j:=1341) (k:=1196) (s:=19549) (t:=20945) (u:=16384)
      (by decide) (l:=320290816) (h:=343162880) rfl rfl plus4Rate1341x minus4Rate1196x
      (Fast6.endpoints reduced10 band10_3))
      (Bands.prune (j:=1341) (k:=1196) (s:=20945) (t:=22341) (u:=16384)
      (by decide) (l:=343162880) (h:=366034944) rfl rfl plus4Rate1341x minus4Rate1196x
      (Fast6.endpoints reduced10 band10_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1341) (k:=1196) (s:=22341) (t:=23738) (u:=16384)
      (by decide) (l:=366034944) (h:=388923392) rfl rfl plus4Rate1341x minus4Rate1196x
      (Fast6.endpoints reduced10 band10_5))
      (Bands.join
      (Bands.prune (j:=1341) (k:=1196) (s:=23738) (t:=25134) (u:=16384)
      (by decide) (l:=388923392) (h:=411795456) rfl rfl plus4Rate1341x minus4Rate1196x
      (Fast6.endpoints reduced10 band10_6))
      (Bands.prune (j:=1341) (k:=1196) (s:=25134) (t:=26530) (u:=16384)
      (by decide) (l:=411795456) (h:=434667520) rfl rfl plus4Rate1341x minus4Rate1196x
      (Fast6.endpoints reduced10 band10_7))))
      (Bands.join
      (Bands.prune (j:=1341) (k:=1196) (s:=26530) (t:=27927) (u:=16384)
      (by decide) (l:=434667520) (h:=457555968) rfl rfl plus4Rate1341x minus4Rate1196x
      (Fast6.endpoints reduced10 band10_8))
      (Bands.join
      (Bands.prune (j:=1341) (k:=1196) (s:=27927) (t:=29323) (u:=16384)
      (by decide) (l:=457555968) (h:=480428032) rfl rfl plus4Rate1341x minus4Rate1196x
      (Fast6.endpoints reduced10 band10_9))
      (Bands.prune (j:=1341) (k:=1196) (s:=29323) (t:=30720) (u:=16384)
      (by decide) (l:=480428032) (h:=503316480) rfl rfl plus4Rate1341x minus4Rate1196x
      (Fast6.endpoints reduced10 band10_10))))))

theorem wide10 : Bands.Band plus4 minus4 fees4 0 251658240 503316480 :=
  strip10

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
