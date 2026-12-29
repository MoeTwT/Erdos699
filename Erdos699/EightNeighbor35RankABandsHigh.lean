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

private theorem plus4Rate5xpart0 :
    Bands.exactRates (plus4.take 5) = true := by
  decide +kernel

private theorem minus4Rate3xpart0 :
    Bands.exactRates (minus4.take 3) = true := by
  decide +kernel

private theorem reduced5 :
    Fast6.ready (Bands.reduced plus4 minus4 5 3)
      (Bands.reduced minus4 plus4 3 5) 2267772647 16601610805041 229600 = true := by
  decide +kernel

private theorem band5_0 :
    Fast6.band (Bands.reduced plus4 minus4 5 3)
      (Bands.reduced minus4 plus4 3 5) fees4
      ((minus4.take 3).map Term.w).sum 53 256 8192 9557 2267772647 16601610805041 32 229600 = true := by
  decide +kernel

private theorem band5_1 :
    Fast6.band (Bands.reduced plus4 minus4 5 3)
      (Bands.reduced minus4 plus4 3 5) fees4
      ((minus4.take 3).map Term.w).sum 53 256 9557 10922 2267772647 16601610805041 32 229600 = true := by
  decide +kernel

private theorem band5_2 :
    Fast6.band (Bands.reduced plus4 minus4 5 3)
      (Bands.reduced minus4 plus4 3 5) fees4
      ((minus4.take 3).map Term.w).sum 53 256 10922 12288 2267772647 16601610805041 32 229600 = true := by
  decide +kernel

private theorem band5_3 :
    Fast6.band (Bands.reduced plus4 minus4 5 3)
      (Bands.reduced minus4 plus4 3 5) fees4
      ((minus4.take 3).map Term.w).sum 53 256 12288 13653 2267772647 16601610805041 32 229600 = true := by
  decide +kernel

private theorem band5_4 :
    Fast6.band (Bands.reduced plus4 minus4 5 3)
      (Bands.reduced minus4 plus4 3 5) fees4
      ((minus4.take 3).map Term.w).sum 53 256 13653 15018 2267772647 16601610805041 32 229600 = true := by
  decide +kernel

private theorem band5_5 :
    Fast6.band (Bands.reduced plus4 minus4 5 3)
      (Bands.reduced minus4 plus4 3 5) fees4
      ((minus4.take 3).map Term.w).sum 54 256 15018 16384 2267772647 16601610805041 32 229600 = true := by
  decide +kernel

private theorem strip5 : Bands.Band plus4 minus4 fees4 0 2097152 4194304 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=5) (k:=3) (s:=8192) (t:=9557) (u:=256)
      (by decide) (l:=2097152) (h:=2446592) rfl rfl plus4Rate5xpart0 minus4Rate3xpart0
      (Fast6.endpoints reduced5 band5_0))
      (Bands.join
      (Bands.prune (j:=5) (k:=3) (s:=9557) (t:=10922) (u:=256)
      (by decide) (l:=2446592) (h:=2796032) rfl rfl plus4Rate5xpart0 minus4Rate3xpart0
      (Fast6.endpoints reduced5 band5_1))
      (Bands.prune (j:=5) (k:=3) (s:=10922) (t:=12288) (u:=256)
      (by decide) (l:=2796032) (h:=3145728) rfl rfl plus4Rate5xpart0 minus4Rate3xpart0
      (Fast6.endpoints reduced5 band5_2))))
      (Bands.join
      (Bands.prune (j:=5) (k:=3) (s:=12288) (t:=13653) (u:=256)
      (by decide) (l:=3145728) (h:=3495168) rfl rfl plus4Rate5xpart0 minus4Rate3xpart0
      (Fast6.endpoints reduced5 band5_3))
      (Bands.join
      (Bands.prune (j:=5) (k:=3) (s:=13653) (t:=15018) (u:=256)
      (by decide) (l:=3495168) (h:=3844608) rfl rfl plus4Rate5xpart0 minus4Rate3xpart0
      (Fast6.endpoints reduced5 band5_4))
      (Bands.prune (j:=5) (k:=3) (s:=15018) (t:=16384) (u:=256)
      (by decide) (l:=3844608) (h:=4194304) rfl rfl plus4Rate5xpart0 minus4Rate3xpart0
      (Fast6.endpoints reduced5 band5_5)))))

theorem wide5 : Bands.Band plus4 minus4 fees4 0 2097152 4194304 :=
  strip5

private theorem plus4Rate14xpart1 :
    Bands.exactRates (plus4.take 14) = true := by
  decide +kernel

private theorem minus4Rate36xpart1 :
    Bands.exactRates (minus4.take 36) = true := by
  decide +kernel

private theorem reduced6 :
    Fast6.ready (Bands.reduced plus4 minus4 14 36)
      (Bands.reduced minus4 plus4 36 14) 1606610940 16468504250588 229600 = true := by
  decide +kernel

private theorem band6_0 :
    Fast6.band (Bands.reduced plus4 minus4 14 36)
      (Bands.reduced minus4 plus4 36 14) fees4
      ((minus4.take 36).map Term.w).sum 54 512 8192 9557 1606610940 16468504250588 32 229600 = true := by
  decide +kernel

private theorem band6_1 :
    Fast6.band (Bands.reduced plus4 minus4 14 36)
      (Bands.reduced minus4 plus4 36 14) fees4
      ((minus4.take 36).map Term.w).sum 54 512 9557 10922 1606610940 16468504250588 32 229600 = true := by
  decide +kernel

private theorem band6_2 :
    Fast6.band (Bands.reduced plus4 minus4 14 36)
      (Bands.reduced minus4 plus4 36 14) fees4
      ((minus4.take 36).map Term.w).sum 54 512 10922 12288 1606610940 16468504250588 32 229600 = true := by
  decide +kernel

private theorem band6_3 :
    Fast6.band (Bands.reduced plus4 minus4 14 36)
      (Bands.reduced minus4 plus4 36 14) fees4
      ((minus4.take 36).map Term.w).sum 54 512 12288 13653 1606610940 16468504250588 32 229600 = true := by
  decide +kernel

private theorem band6_4 :
    Fast6.band (Bands.reduced plus4 minus4 14 36)
      (Bands.reduced minus4 plus4 36 14) fees4
      ((minus4.take 36).map Term.w).sum 54 512 13653 15018 1606610940 16468504250588 32 229600 = true := by
  decide +kernel

private theorem band6_5 :
    Fast6.band (Bands.reduced plus4 minus4 14 36)
      (Bands.reduced minus4 plus4 36 14) fees4
      ((minus4.take 36).map Term.w).sum 55 512 15018 16384 1606610940 16468504250588 32 229600 = true := by
  decide +kernel

private theorem strip6 : Bands.Band plus4 minus4 fees4 0 4194304 8388608 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=14) (k:=36) (s:=8192) (t:=9557) (u:=512)
      (by decide) (l:=4194304) (h:=4893184) rfl rfl plus4Rate14xpart1 minus4Rate36xpart1
      (Fast6.endpoints reduced6 band6_0))
      (Bands.join
      (Bands.prune (j:=14) (k:=36) (s:=9557) (t:=10922) (u:=512)
      (by decide) (l:=4893184) (h:=5592064) rfl rfl plus4Rate14xpart1 minus4Rate36xpart1
      (Fast6.endpoints reduced6 band6_1))
      (Bands.prune (j:=14) (k:=36) (s:=10922) (t:=12288) (u:=512)
      (by decide) (l:=5592064) (h:=6291456) rfl rfl plus4Rate14xpart1 minus4Rate36xpart1
      (Fast6.endpoints reduced6 band6_2))))
      (Bands.join
      (Bands.prune (j:=14) (k:=36) (s:=12288) (t:=13653) (u:=512)
      (by decide) (l:=6291456) (h:=6990336) rfl rfl plus4Rate14xpart1 minus4Rate36xpart1
      (Fast6.endpoints reduced6 band6_3))
      (Bands.join
      (Bands.prune (j:=14) (k:=36) (s:=13653) (t:=15018) (u:=512)
      (by decide) (l:=6990336) (h:=7689216) rfl rfl plus4Rate14xpart1 minus4Rate36xpart1
      (Fast6.endpoints reduced6 band6_4))
      (Bands.prune (j:=14) (k:=36) (s:=15018) (t:=16384) (u:=512)
      (by decide) (l:=7689216) (h:=8388608) rfl rfl plus4Rate14xpart1 minus4Rate36xpart1
      (Fast6.endpoints reduced6 band6_5)))))

theorem wide6 : Bands.Band plus4 minus4 fees4 0 4194304 8388608 :=
  strip6

private theorem plus4Rate41xpart2 :
    Bands.exactRates (plus4.take 41) = true := by
  decide +kernel

private theorem minus4Rate49xpart2 :
    Bands.exactRates (minus4.take 49) = true := by
  decide +kernel

private theorem reduced7 :
    Fast6.ready (Bands.reduced plus4 minus4 41 49)
      (Bands.reduced minus4 plus4 49 41) 1303231516 16240542455456 229600 = true := by
  decide +kernel

private theorem band7_0 :
    Fast6.band (Bands.reduced plus4 minus4 41 49)
      (Bands.reduced minus4 plus4 49 41) fees4
      ((minus4.take 49).map Term.w).sum 55 1024 8192 9557 1303231516 16240542455456 32 229600 = true := by
  decide +kernel

private theorem band7_1 :
    Fast6.band (Bands.reduced plus4 minus4 41 49)
      (Bands.reduced minus4 plus4 49 41) fees4
      ((minus4.take 49).map Term.w).sum 55 1024 9557 10922 1303231516 16240542455456 32 229600 = true := by
  decide +kernel

private theorem band7_2 :
    Fast6.band (Bands.reduced plus4 minus4 41 49)
      (Bands.reduced minus4 plus4 49 41) fees4
      ((minus4.take 49).map Term.w).sum 55 1024 10922 12288 1303231516 16240542455456 32 229600 = true := by
  decide +kernel

private theorem band7_3 :
    Fast6.band (Bands.reduced plus4 minus4 41 49)
      (Bands.reduced minus4 plus4 49 41) fees4
      ((minus4.take 49).map Term.w).sum 55 1024 12288 13653 1303231516 16240542455456 32 229600 = true := by
  decide +kernel

private theorem band7_4 :
    Fast6.band (Bands.reduced plus4 minus4 41 49)
      (Bands.reduced minus4 plus4 49 41) fees4
      ((minus4.take 49).map Term.w).sum 55 1024 13653 15018 1303231516 16240542455456 32 229600 = true := by
  decide +kernel

private theorem band7_5 :
    Fast6.band (Bands.reduced plus4 minus4 41 49)
      (Bands.reduced minus4 plus4 49 41) fees4
      ((minus4.take 49).map Term.w).sum 56 1024 15018 16384 1303231516 16240542455456 32 229600 = true := by
  decide +kernel

private theorem strip7 : Bands.Band plus4 minus4 fees4 0 8388608 16777216 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=41) (k:=49) (s:=8192) (t:=9557) (u:=1024)
      (by decide) (l:=8388608) (h:=9786368) rfl rfl plus4Rate41xpart2 minus4Rate49xpart2
      (Fast6.endpoints reduced7 band7_0))
      (Bands.join
      (Bands.prune (j:=41) (k:=49) (s:=9557) (t:=10922) (u:=1024)
      (by decide) (l:=9786368) (h:=11184128) rfl rfl plus4Rate41xpart2 minus4Rate49xpart2
      (Fast6.endpoints reduced7 band7_1))
      (Bands.prune (j:=41) (k:=49) (s:=10922) (t:=12288) (u:=1024)
      (by decide) (l:=11184128) (h:=12582912) rfl rfl plus4Rate41xpart2 minus4Rate49xpart2
      (Fast6.endpoints reduced7 band7_2))))
      (Bands.join
      (Bands.prune (j:=41) (k:=49) (s:=12288) (t:=13653) (u:=1024)
      (by decide) (l:=12582912) (h:=13980672) rfl rfl plus4Rate41xpart2 minus4Rate49xpart2
      (Fast6.endpoints reduced7 band7_3))
      (Bands.join
      (Bands.prune (j:=41) (k:=49) (s:=13653) (t:=15018) (u:=1024)
      (by decide) (l:=13980672) (h:=15378432) rfl rfl plus4Rate41xpart2 minus4Rate49xpart2
      (Fast6.endpoints reduced7 band7_4))
      (Bands.prune (j:=41) (k:=49) (s:=15018) (t:=16384) (u:=1024)
      (by decide) (l:=15378432) (h:=16777216) rfl rfl plus4Rate41xpart2 minus4Rate49xpart2
      (Fast6.endpoints reduced7 band7_5)))))

theorem wide7 : Bands.Band plus4 minus4 fees4 0 8388608 16777216 :=
  strip7

private theorem plus4Rate91xpart3 :
    Bands.exactRates (plus4.take 91) = true := by
  decide +kernel

private theorem minus4Rate103xpart3 :
    Bands.exactRates (minus4.take 103) = true := by
  decide +kernel

private theorem reduced8 :
    Fast6.ready (Bands.reduced plus4 minus4 91 103)
      (Bands.reduced minus4 plus4 103 91) 910793460 15707715624427 229600 = true := by
  decide +kernel

private theorem band8_0 :
    Fast6.band (Bands.reduced plus4 minus4 91 103)
      (Bands.reduced minus4 plus4 103 91) fees4
      ((minus4.take 103).map Term.w).sum 56 2048 8192 9557 910793460 15707715624427 32 229600 = true := by
  decide +kernel

private theorem band8_1 :
    Fast6.band (Bands.reduced plus4 minus4 91 103)
      (Bands.reduced minus4 plus4 103 91) fees4
      ((minus4.take 103).map Term.w).sum 56 2048 9557 10922 910793460 15707715624427 32 229600 = true := by
  decide +kernel

private theorem band8_2 :
    Fast6.band (Bands.reduced plus4 minus4 91 103)
      (Bands.reduced minus4 plus4 103 91) fees4
      ((minus4.take 103).map Term.w).sum 56 2048 10922 12288 910793460 15707715624427 32 229600 = true := by
  decide +kernel

private theorem band8_3 :
    Fast6.band (Bands.reduced plus4 minus4 91 103)
      (Bands.reduced minus4 plus4 103 91) fees4
      ((minus4.take 103).map Term.w).sum 56 2048 12288 13653 910793460 15707715624427 32 229600 = true := by
  decide +kernel

private theorem band8_4 :
    Fast6.band (Bands.reduced plus4 minus4 91 103)
      (Bands.reduced minus4 plus4 103 91) fees4
      ((minus4.take 103).map Term.w).sum 56 2048 13653 15018 910793460 15707715624427 32 229600 = true := by
  decide +kernel

private theorem band8_5 :
    Fast6.band (Bands.reduced plus4 minus4 91 103)
      (Bands.reduced minus4 plus4 103 91) fees4
      ((minus4.take 103).map Term.w).sum 57 2048 15018 16384 910793460 15707715624427 32 229600 = true := by
  decide +kernel

private theorem strip8 : Bands.Band plus4 minus4 fees4 0 16777216 33554432 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=91) (k:=103) (s:=8192) (t:=9557) (u:=2048)
      (by decide) (l:=16777216) (h:=19572736) rfl rfl plus4Rate91xpart3 minus4Rate103xpart3
      (Fast6.endpoints reduced8 band8_0))
      (Bands.join
      (Bands.prune (j:=91) (k:=103) (s:=9557) (t:=10922) (u:=2048)
      (by decide) (l:=19572736) (h:=22368256) rfl rfl plus4Rate91xpart3 minus4Rate103xpart3
      (Fast6.endpoints reduced8 band8_1))
      (Bands.prune (j:=91) (k:=103) (s:=10922) (t:=12288) (u:=2048)
      (by decide) (l:=22368256) (h:=25165824) rfl rfl plus4Rate91xpart3 minus4Rate103xpart3
      (Fast6.endpoints reduced8 band8_2))))
      (Bands.join
      (Bands.prune (j:=91) (k:=103) (s:=12288) (t:=13653) (u:=2048)
      (by decide) (l:=25165824) (h:=27961344) rfl rfl plus4Rate91xpart3 minus4Rate103xpart3
      (Fast6.endpoints reduced8 band8_3))
      (Bands.join
      (Bands.prune (j:=91) (k:=103) (s:=13653) (t:=15018) (u:=2048)
      (by decide) (l:=27961344) (h:=30756864) rfl rfl plus4Rate91xpart3 minus4Rate103xpart3
      (Fast6.endpoints reduced8 band8_4))
      (Bands.prune (j:=91) (k:=103) (s:=15018) (t:=16384) (u:=2048)
      (by decide) (l:=30756864) (h:=33554432) rfl rfl plus4Rate91xpart3 minus4Rate103xpart3
      (Fast6.endpoints reduced8 band8_5)))))

theorem wide8 : Bands.Band plus4 minus4 fees4 0 16777216 33554432 :=
  strip8

private theorem plus4Rate147xpart4 :
    Bands.exactRates (plus4.take 147) = true := by
  decide +kernel

private theorem minus4Rate164xpart4 :
    Bands.exactRates (minus4.take 164) = true := by
  decide +kernel

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 147 164)
      (Bands.reduced minus4 plus4 164 147) 639562101 14962904242223 229600 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 147 164)
      (Bands.reduced minus4 plus4 164 147) fees4
      ((minus4.take 164).map Term.w).sum 57 4096 8192 9557 639562101 14962904242223 32 229600 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 147 164)
      (Bands.reduced minus4 plus4 164 147) fees4
      ((minus4.take 164).map Term.w).sum 57 4096 9557 10922 639562101 14962904242223 32 229600 = true := by
  decide +kernel

private theorem band9_2 :
    Fast6.band (Bands.reduced plus4 minus4 147 164)
      (Bands.reduced minus4 plus4 164 147) fees4
      ((minus4.take 164).map Term.w).sum 57 4096 10922 12288 639562101 14962904242223 32 229600 = true := by
  decide +kernel

private theorem band9_3 :
    Fast6.band (Bands.reduced plus4 minus4 147 164)
      (Bands.reduced minus4 plus4 164 147) fees4
      ((minus4.take 164).map Term.w).sum 57 4096 12288 13653 639562101 14962904242223 32 229600 = true := by
  decide +kernel

private theorem band9_4 :
    Fast6.band (Bands.reduced plus4 minus4 147 164)
      (Bands.reduced minus4 plus4 164 147) fees4
      ((minus4.take 164).map Term.w).sum 57 4096 13653 15018 639562101 14962904242223 32 229600 = true := by
  decide +kernel

private theorem band9_5 :
    Fast6.band (Bands.reduced plus4 minus4 147 164)
      (Bands.reduced minus4 plus4 164 147) fees4
      ((minus4.take 164).map Term.w).sum 58 4096 15018 16384 639562101 14962904242223 32 229600 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 33554432 67108864 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=147) (k:=164) (s:=8192) (t:=9557) (u:=4096)
      (by decide) (l:=33554432) (h:=39145472) rfl rfl plus4Rate147xpart4 minus4Rate164xpart4
      (Fast6.endpoints reduced9 band9_0))
      (Bands.join
      (Bands.prune (j:=147) (k:=164) (s:=9557) (t:=10922) (u:=4096)
      (by decide) (l:=39145472) (h:=44736512) rfl rfl plus4Rate147xpart4 minus4Rate164xpart4
      (Fast6.endpoints reduced9 band9_1))
      (Bands.prune (j:=147) (k:=164) (s:=10922) (t:=12288) (u:=4096)
      (by decide) (l:=44736512) (h:=50331648) rfl rfl plus4Rate147xpart4 minus4Rate164xpart4
      (Fast6.endpoints reduced9 band9_2))))
      (Bands.join
      (Bands.prune (j:=147) (k:=164) (s:=12288) (t:=13653) (u:=4096)
      (by decide) (l:=50331648) (h:=55922688) rfl rfl plus4Rate147xpart4 minus4Rate164xpart4
      (Fast6.endpoints reduced9 band9_3))
      (Bands.join
      (Bands.prune (j:=147) (k:=164) (s:=13653) (t:=15018) (u:=4096)
      (by decide) (l:=55922688) (h:=61513728) rfl rfl plus4Rate147xpart4 minus4Rate164xpart4
      (Fast6.endpoints reduced9 band9_4))
      (Bands.prune (j:=147) (k:=164) (s:=15018) (t:=16384) (u:=4096)
      (by decide) (l:=61513728) (h:=67108864) rfl rfl plus4Rate147xpart4 minus4Rate164xpart4
      (Fast6.endpoints reduced9 band9_5)))))

theorem wide9 : Bands.Band plus4 minus4 fees4 0 33554432 67108864 :=
  strip9

end Erdos699.Peaks.Eight.FourPoint.Neighbor35RankAFloor
