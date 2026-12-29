module

public import Erdos699.EightNeighbor35RankAWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Neighbor35RankAFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate0xpart0 :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0xpart0 :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced0 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 2396389098 16701304250508 229600 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 48 8 8192 9557 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band0_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 48 8 9557 10922 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band0_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 48 8 10922 12288 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band0_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 48 8 12288 13653 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band0_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 48 8 13653 15018 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band0_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 49 8 15018 16384 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem strip0 : Bands.Band plus4 minus4 fees4 0 65536 131072 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=8192) (t:=9557) (u:=8)
      (by decide) (l:=65536) (h:=76456) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced0 band0_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=9557) (t:=10922) (u:=8)
      (by decide) (l:=76456) (h:=87376) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced0 band0_1))
      (Bands.prune (j:=0) (k:=0) (s:=10922) (t:=12288) (u:=8)
      (by decide) (l:=87376) (h:=98304) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced0 band0_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12288) (t:=13653) (u:=8)
      (by decide) (l:=98304) (h:=109224) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced0 band0_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=13653) (t:=15018) (u:=8)
      (by decide) (l:=109224) (h:=120144) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced0 band0_4))
      (Bands.prune (j:=0) (k:=0) (s:=15018) (t:=16384) (u:=8)
      (by decide) (l:=120144) (h:=131072) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced0 band0_5)))))

theorem wide0 : Bands.Band plus4 minus4 fees4 0 65536 131072 :=
  strip0

private theorem plus4Rate0xpart1 :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0xpart1 :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced1 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 2396389098 16701304250508 229600 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 49 16 8192 9557 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band1_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 49 16 9557 10922 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band1_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 49 16 10922 12288 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band1_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 49 16 12288 13653 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band1_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 49 16 13653 15018 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band1_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 50 16 15018 16384 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem strip1 : Bands.Band plus4 minus4 fees4 0 131072 262144 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=8192) (t:=9557) (u:=16)
      (by decide) (l:=131072) (h:=152912) rfl rfl plus4Rate0xpart1 minus4Rate0xpart1
      (Fast6.endpoints reduced1 band1_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=9557) (t:=10922) (u:=16)
      (by decide) (l:=152912) (h:=174752) rfl rfl plus4Rate0xpart1 minus4Rate0xpart1
      (Fast6.endpoints reduced1 band1_1))
      (Bands.prune (j:=0) (k:=0) (s:=10922) (t:=12288) (u:=16)
      (by decide) (l:=174752) (h:=196608) rfl rfl plus4Rate0xpart1 minus4Rate0xpart1
      (Fast6.endpoints reduced1 band1_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12288) (t:=13653) (u:=16)
      (by decide) (l:=196608) (h:=218448) rfl rfl plus4Rate0xpart1 minus4Rate0xpart1
      (Fast6.endpoints reduced1 band1_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=13653) (t:=15018) (u:=16)
      (by decide) (l:=218448) (h:=240288) rfl rfl plus4Rate0xpart1 minus4Rate0xpart1
      (Fast6.endpoints reduced1 band1_4))
      (Bands.prune (j:=0) (k:=0) (s:=15018) (t:=16384) (u:=16)
      (by decide) (l:=240288) (h:=262144) rfl rfl plus4Rate0xpart1 minus4Rate0xpart1
      (Fast6.endpoints reduced1 band1_5)))))

theorem wide1 : Bands.Band plus4 minus4 fees4 0 131072 262144 :=
  strip1

private theorem plus4Rate0xpart2 :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0xpart2 :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced2 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 2396389098 16701304250508 229600 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 50 32 8192 9557 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band2_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 50 32 9557 10922 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band2_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 50 32 10922 12288 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band2_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 50 32 12288 13653 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band2_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 50 32 13653 15018 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band2_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 32 15018 16384 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem strip2 : Bands.Band plus4 minus4 fees4 0 262144 524288 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=8192) (t:=9557) (u:=32)
      (by decide) (l:=262144) (h:=305824) rfl rfl plus4Rate0xpart2 minus4Rate0xpart2
      (Fast6.endpoints reduced2 band2_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=9557) (t:=10922) (u:=32)
      (by decide) (l:=305824) (h:=349504) rfl rfl plus4Rate0xpart2 minus4Rate0xpart2
      (Fast6.endpoints reduced2 band2_1))
      (Bands.prune (j:=0) (k:=0) (s:=10922) (t:=12288) (u:=32)
      (by decide) (l:=349504) (h:=393216) rfl rfl plus4Rate0xpart2 minus4Rate0xpart2
      (Fast6.endpoints reduced2 band2_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12288) (t:=13653) (u:=32)
      (by decide) (l:=393216) (h:=436896) rfl rfl plus4Rate0xpart2 minus4Rate0xpart2
      (Fast6.endpoints reduced2 band2_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=13653) (t:=15018) (u:=32)
      (by decide) (l:=436896) (h:=480576) rfl rfl plus4Rate0xpart2 minus4Rate0xpart2
      (Fast6.endpoints reduced2 band2_4))
      (Bands.prune (j:=0) (k:=0) (s:=15018) (t:=16384) (u:=32)
      (by decide) (l:=480576) (h:=524288) rfl rfl plus4Rate0xpart2 minus4Rate0xpart2
      (Fast6.endpoints reduced2 band2_5)))))

theorem wide2 : Bands.Band plus4 minus4 fees4 0 262144 524288 :=
  strip2

private theorem plus4Rate0xpart3 :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0xpart3 :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced3 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 2396389098 16701304250508 229600 = true := by
  decide +kernel

private theorem band3_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 64 8192 9557 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band3_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 64 9557 10922 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band3_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 64 10922 12288 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band3_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 64 12288 13653 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band3_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 64 13653 15018 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band3_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 64 15018 16384 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem strip3 : Bands.Band plus4 minus4 fees4 0 524288 1048576 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=8192) (t:=9557) (u:=64)
      (by decide) (l:=524288) (h:=611648) rfl rfl plus4Rate0xpart3 minus4Rate0xpart3
      (Fast6.endpoints reduced3 band3_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=9557) (t:=10922) (u:=64)
      (by decide) (l:=611648) (h:=699008) rfl rfl plus4Rate0xpart3 minus4Rate0xpart3
      (Fast6.endpoints reduced3 band3_1))
      (Bands.prune (j:=0) (k:=0) (s:=10922) (t:=12288) (u:=64)
      (by decide) (l:=699008) (h:=786432) rfl rfl plus4Rate0xpart3 minus4Rate0xpart3
      (Fast6.endpoints reduced3 band3_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12288) (t:=13653) (u:=64)
      (by decide) (l:=786432) (h:=873792) rfl rfl plus4Rate0xpart3 minus4Rate0xpart3
      (Fast6.endpoints reduced3 band3_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=13653) (t:=15018) (u:=64)
      (by decide) (l:=873792) (h:=961152) rfl rfl plus4Rate0xpart3 minus4Rate0xpart3
      (Fast6.endpoints reduced3 band3_4))
      (Bands.prune (j:=0) (k:=0) (s:=15018) (t:=16384) (u:=64)
      (by decide) (l:=961152) (h:=1048576) rfl rfl plus4Rate0xpart3 minus4Rate0xpart3
      (Fast6.endpoints reduced3 band3_5)))))

theorem wide3 : Bands.Band plus4 minus4 fees4 0 524288 1048576 :=
  strip3

private theorem plus4Rate0xpart4 :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0xpart4 :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced4 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 2396389098 16701304250508 229600 = true := by
  decide +kernel

private theorem band4_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 128 8192 9557 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band4_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 128 9557 10922 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band4_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 128 10922 12288 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band4_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 128 12288 13653 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band4_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 128 13653 15018 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem band4_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 128 15018 16384 2396389098 16701304250508 32 229600 = true := by
  decide +kernel

private theorem strip4 : Bands.Band plus4 minus4 fees4 0 1048576 2097152 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=8192) (t:=9557) (u:=128)
      (by decide) (l:=1048576) (h:=1223296) rfl rfl plus4Rate0xpart4 minus4Rate0xpart4
      (Fast6.endpoints reduced4 band4_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=9557) (t:=10922) (u:=128)
      (by decide) (l:=1223296) (h:=1398016) rfl rfl plus4Rate0xpart4 minus4Rate0xpart4
      (Fast6.endpoints reduced4 band4_1))
      (Bands.prune (j:=0) (k:=0) (s:=10922) (t:=12288) (u:=128)
      (by decide) (l:=1398016) (h:=1572864) rfl rfl plus4Rate0xpart4 minus4Rate0xpart4
      (Fast6.endpoints reduced4 band4_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12288) (t:=13653) (u:=128)
      (by decide) (l:=1572864) (h:=1747584) rfl rfl plus4Rate0xpart4 minus4Rate0xpart4
      (Fast6.endpoints reduced4 band4_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=13653) (t:=15018) (u:=128)
      (by decide) (l:=1747584) (h:=1922304) rfl rfl plus4Rate0xpart4 minus4Rate0xpart4
      (Fast6.endpoints reduced4 band4_4))
      (Bands.prune (j:=0) (k:=0) (s:=15018) (t:=16384) (u:=128)
      (by decide) (l:=1922304) (h:=2097152) rfl rfl plus4Rate0xpart4 minus4Rate0xpart4
      (Fast6.endpoints reduced4 band4_5)))))

theorem wide4 : Bands.Band plus4 minus4 fees4 0 1048576 2097152 :=
  strip4

end Erdos699.Peaks.Eight.FourPoint.Neighbor35RankAFloor
