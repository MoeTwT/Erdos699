module

public import Erdos699.EightNeighbor35RankBWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Neighbor35RankBFloor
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

private theorem reduced5 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1893300531 22350041670097 493000 = true := by
  decide +kernel

private theorem band5_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 256 12288 13653 1893300531 22350041670097 33 493000 = true := by
  decide +kernel

private theorem band5_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 256 13653 15018 1893300531 22350041670097 33 493000 = true := by
  decide +kernel

private theorem band5_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 256 15018 16384 1893300531 22350041670097 33 493000 = true := by
  decide +kernel

private theorem band5_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 256 16384 17749 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band5_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 256 17749 19114 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band5_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 256 19114 20480 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band5_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 256 20480 21845 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band5_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 256 21845 23210 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band5_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 256 23210 24576 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem strip5 : Bands.Band plus4 minus4 fees4 0 3145728 6291456 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12288) (t:=13653) (u:=256)
      (by decide) (l:=3145728) (h:=3495168) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced5 band5_0))
      (Bands.prune (j:=0) (k:=0) (s:=13653) (t:=15018) (u:=256)
      (by decide) (l:=3495168) (h:=3844608) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced5 band5_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15018) (t:=16384) (u:=256)
      (by decide) (l:=3844608) (h:=4194304) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced5 band5_2))
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17749) (u:=256)
      (by decide) (l:=4194304) (h:=4543744) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced5 band5_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17749) (t:=19114) (u:=256)
      (by decide) (l:=4543744) (h:=4893184) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced5 band5_4))
      (Bands.prune (j:=0) (k:=0) (s:=19114) (t:=20480) (u:=256)
      (by decide) (l:=4893184) (h:=5242880) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced5 band5_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21845) (u:=256)
      (by decide) (l:=5242880) (h:=5592320) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced5 band5_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21845) (t:=23210) (u:=256)
      (by decide) (l:=5592320) (h:=5941760) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced5 band5_7))
      (Bands.prune (j:=0) (k:=0) (s:=23210) (t:=24576) (u:=256)
      (by decide) (l:=5941760) (h:=6291456) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced5 band5_8))))))

theorem wide5 : Bands.Band plus4 minus4 fees4 0 3145728 6291456 :=
  strip5

private theorem plus4Rate14xpart1 :
    Bands.exactRates (plus4.take 14) = true := by
  decide +kernel

private theorem minus4Rate15xpart1 :
    Bands.exactRates (minus4.take 15) = true := by
  decide +kernel

private theorem reduced6 :
    Fast6.ready (Bands.reduced plus4 minus4 14 15)
      (Bands.reduced minus4 plus4 15 14) 1572597379 22150281036336 493000 = true := by
  decide +kernel

private theorem band6_0 :
    Fast6.band (Bands.reduced plus4 minus4 14 15)
      (Bands.reduced minus4 plus4 15 14) fees4
      ((minus4.take 15).map Term.w).sum 55 512 12288 13653 1572597379 22150281036336 33 493000 = true := by
  decide +kernel

private theorem band6_1 :
    Fast6.band (Bands.reduced plus4 minus4 14 15)
      (Bands.reduced minus4 plus4 15 14) fees4
      ((minus4.take 15).map Term.w).sum 55 512 13653 15018 1572597379 22150281036336 33 493000 = true := by
  decide +kernel

private theorem band6_2 :
    Fast6.band (Bands.reduced plus4 minus4 14 15)
      (Bands.reduced minus4 plus4 15 14) fees4
      ((minus4.take 15).map Term.w).sum 56 512 15018 16384 1572597379 22150281036336 33 493000 = true := by
  decide +kernel

private theorem band6_3 :
    Fast6.band (Bands.reduced plus4 minus4 14 15)
      (Bands.reduced minus4 plus4 15 14) fees4
      ((minus4.take 15).map Term.w).sum 57 512 16384 17749 1572597379 22150281036336 34 493000 = true := by
  decide +kernel

private theorem band6_4 :
    Fast6.band (Bands.reduced plus4 minus4 14 15)
      (Bands.reduced minus4 plus4 15 14) fees4
      ((minus4.take 15).map Term.w).sum 57 512 17749 19114 1572597379 22150281036336 34 493000 = true := by
  decide +kernel

private theorem band6_5 :
    Fast6.band (Bands.reduced plus4 minus4 14 15)
      (Bands.reduced minus4 plus4 15 14) fees4
      ((minus4.take 15).map Term.w).sum 57 512 19114 20480 1572597379 22150281036336 34 493000 = true := by
  decide +kernel

private theorem band6_6 :
    Fast6.band (Bands.reduced plus4 minus4 14 15)
      (Bands.reduced minus4 plus4 15 14) fees4
      ((minus4.take 15).map Term.w).sum 57 512 20480 21845 1572597379 22150281036336 34 493000 = true := by
  decide +kernel

private theorem band6_7 :
    Fast6.band (Bands.reduced plus4 minus4 14 15)
      (Bands.reduced minus4 plus4 15 14) fees4
      ((minus4.take 15).map Term.w).sum 57 512 21845 23210 1572597379 22150281036336 34 493000 = true := by
  decide +kernel

private theorem band6_8 :
    Fast6.band (Bands.reduced plus4 minus4 14 15)
      (Bands.reduced minus4 plus4 15 14) fees4
      ((minus4.take 15).map Term.w).sum 57 512 23210 24576 1572597379 22150281036336 34 493000 = true := by
  decide +kernel

private theorem strip6 : Bands.Band plus4 minus4 fees4 0 6291456 12582912 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=14) (k:=15) (s:=12288) (t:=13653) (u:=512)
      (by decide) (l:=6291456) (h:=6990336) rfl rfl plus4Rate14xpart1 minus4Rate15xpart1
      (Fast6.endpoints reduced6 band6_0))
      (Bands.prune (j:=14) (k:=15) (s:=13653) (t:=15018) (u:=512)
      (by decide) (l:=6990336) (h:=7689216) rfl rfl plus4Rate14xpart1 minus4Rate15xpart1
      (Fast6.endpoints reduced6 band6_1)))
      (Bands.join
      (Bands.prune (j:=14) (k:=15) (s:=15018) (t:=16384) (u:=512)
      (by decide) (l:=7689216) (h:=8388608) rfl rfl plus4Rate14xpart1 minus4Rate15xpart1
      (Fast6.endpoints reduced6 band6_2))
      (Bands.prune (j:=14) (k:=15) (s:=16384) (t:=17749) (u:=512)
      (by decide) (l:=8388608) (h:=9087488) rfl rfl plus4Rate14xpart1 minus4Rate15xpart1
      (Fast6.endpoints reduced6 band6_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=14) (k:=15) (s:=17749) (t:=19114) (u:=512)
      (by decide) (l:=9087488) (h:=9786368) rfl rfl plus4Rate14xpart1 minus4Rate15xpart1
      (Fast6.endpoints reduced6 band6_4))
      (Bands.prune (j:=14) (k:=15) (s:=19114) (t:=20480) (u:=512)
      (by decide) (l:=9786368) (h:=10485760) rfl rfl plus4Rate14xpart1 minus4Rate15xpart1
      (Fast6.endpoints reduced6 band6_5)))
      (Bands.join
      (Bands.prune (j:=14) (k:=15) (s:=20480) (t:=21845) (u:=512)
      (by decide) (l:=10485760) (h:=11184640) rfl rfl plus4Rate14xpart1 minus4Rate15xpart1
      (Fast6.endpoints reduced6 band6_6))
      (Bands.join
      (Bands.prune (j:=14) (k:=15) (s:=21845) (t:=23210) (u:=512)
      (by decide) (l:=11184640) (h:=11883520) rfl rfl plus4Rate14xpart1 minus4Rate15xpart1
      (Fast6.endpoints reduced6 band6_7))
      (Bands.prune (j:=14) (k:=15) (s:=23210) (t:=24576) (u:=512)
      (by decide) (l:=11883520) (h:=12582912) rfl rfl plus4Rate14xpart1 minus4Rate15xpart1
      (Fast6.endpoints reduced6 band6_8))))))

theorem wide6 : Bands.Band plus4 minus4 fees4 0 6291456 12582912 :=
  strip6

private theorem plus4Rate45xpart2 :
    Bands.exactRates (plus4.take 45) = true := by
  decide +kernel

private theorem minus4Rate73xpart2 :
    Bands.exactRates (minus4.take 73) = true := by
  decide +kernel

private theorem reduced7 :
    Fast6.ready (Bands.reduced plus4 minus4 45 73)
      (Bands.reduced minus4 plus4 73 45) 1080809305 21956708338133 493000 = true := by
  decide +kernel

private theorem band7_0 :
    Fast6.band (Bands.reduced plus4 minus4 45 73)
      (Bands.reduced minus4 plus4 73 45) fees4
      ((minus4.take 73).map Term.w).sum 56 1024 12288 13653 1080809305 21956708338133 33 493000 = true := by
  decide +kernel

private theorem band7_1 :
    Fast6.band (Bands.reduced plus4 minus4 45 73)
      (Bands.reduced minus4 plus4 73 45) fees4
      ((minus4.take 73).map Term.w).sum 56 1024 13653 15018 1080809305 21956708338133 33 493000 = true := by
  decide +kernel

private theorem band7_2 :
    Fast6.band (Bands.reduced plus4 minus4 45 73)
      (Bands.reduced minus4 plus4 73 45) fees4
      ((minus4.take 73).map Term.w).sum 57 1024 15018 16384 1080809305 21956708338133 33 493000 = true := by
  decide +kernel

private theorem band7_3 :
    Fast6.band (Bands.reduced plus4 minus4 45 73)
      (Bands.reduced minus4 plus4 73 45) fees4
      ((minus4.take 73).map Term.w).sum 58 1024 16384 17749 1080809305 21956708338133 34 493000 = true := by
  decide +kernel

private theorem band7_4 :
    Fast6.band (Bands.reduced plus4 minus4 45 73)
      (Bands.reduced minus4 plus4 73 45) fees4
      ((minus4.take 73).map Term.w).sum 58 1024 17749 19114 1080809305 21956708338133 34 493000 = true := by
  decide +kernel

private theorem band7_5 :
    Fast6.band (Bands.reduced plus4 minus4 45 73)
      (Bands.reduced minus4 plus4 73 45) fees4
      ((minus4.take 73).map Term.w).sum 58 1024 19114 20480 1080809305 21956708338133 34 493000 = true := by
  decide +kernel

private theorem band7_6 :
    Fast6.band (Bands.reduced plus4 minus4 45 73)
      (Bands.reduced minus4 plus4 73 45) fees4
      ((minus4.take 73).map Term.w).sum 58 1024 20480 21845 1080809305 21956708338133 34 493000 = true := by
  decide +kernel

private theorem band7_7 :
    Fast6.band (Bands.reduced plus4 minus4 45 73)
      (Bands.reduced minus4 plus4 73 45) fees4
      ((minus4.take 73).map Term.w).sum 58 1024 21845 23210 1080809305 21956708338133 34 493000 = true := by
  decide +kernel

private theorem band7_8 :
    Fast6.band (Bands.reduced plus4 minus4 45 73)
      (Bands.reduced minus4 plus4 73 45) fees4
      ((minus4.take 73).map Term.w).sum 58 1024 23210 24576 1080809305 21956708338133 34 493000 = true := by
  decide +kernel

private theorem strip7 : Bands.Band plus4 minus4 fees4 0 12582912 25165824 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=45) (k:=73) (s:=12288) (t:=13653) (u:=1024)
      (by decide) (l:=12582912) (h:=13980672) rfl rfl plus4Rate45xpart2 minus4Rate73xpart2
      (Fast6.endpoints reduced7 band7_0))
      (Bands.prune (j:=45) (k:=73) (s:=13653) (t:=15018) (u:=1024)
      (by decide) (l:=13980672) (h:=15378432) rfl rfl plus4Rate45xpart2 minus4Rate73xpart2
      (Fast6.endpoints reduced7 band7_1)))
      (Bands.join
      (Bands.prune (j:=45) (k:=73) (s:=15018) (t:=16384) (u:=1024)
      (by decide) (l:=15378432) (h:=16777216) rfl rfl plus4Rate45xpart2 minus4Rate73xpart2
      (Fast6.endpoints reduced7 band7_2))
      (Bands.prune (j:=45) (k:=73) (s:=16384) (t:=17749) (u:=1024)
      (by decide) (l:=16777216) (h:=18174976) rfl rfl plus4Rate45xpart2 minus4Rate73xpart2
      (Fast6.endpoints reduced7 band7_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=45) (k:=73) (s:=17749) (t:=19114) (u:=1024)
      (by decide) (l:=18174976) (h:=19572736) rfl rfl plus4Rate45xpart2 minus4Rate73xpart2
      (Fast6.endpoints reduced7 band7_4))
      (Bands.prune (j:=45) (k:=73) (s:=19114) (t:=20480) (u:=1024)
      (by decide) (l:=19572736) (h:=20971520) rfl rfl plus4Rate45xpart2 minus4Rate73xpart2
      (Fast6.endpoints reduced7 band7_5)))
      (Bands.join
      (Bands.prune (j:=45) (k:=73) (s:=20480) (t:=21845) (u:=1024)
      (by decide) (l:=20971520) (h:=22369280) rfl rfl plus4Rate45xpart2 minus4Rate73xpart2
      (Fast6.endpoints reduced7 band7_6))
      (Bands.join
      (Bands.prune (j:=45) (k:=73) (s:=21845) (t:=23210) (u:=1024)
      (by decide) (l:=22369280) (h:=23767040) rfl rfl plus4Rate45xpart2 minus4Rate73xpart2
      (Fast6.endpoints reduced7 band7_7))
      (Bands.prune (j:=45) (k:=73) (s:=23210) (t:=24576) (u:=1024)
      (by decide) (l:=23767040) (h:=25165824) rfl rfl plus4Rate45xpart2 minus4Rate73xpart2
      (Fast6.endpoints reduced7 band7_8))))))

theorem wide7 : Bands.Band plus4 minus4 fees4 0 12582912 25165824 :=
  strip7

private theorem plus4Rate101xpart3 :
    Bands.exactRates (plus4.take 101) = true := by
  decide +kernel

private theorem minus4Rate104xpart3 :
    Bands.exactRates (minus4.take 104) = true := by
  decide +kernel

private theorem reduced8 :
    Fast6.ready (Bands.reduced plus4 minus4 101 104)
      (Bands.reduced minus4 plus4 104 101) 838685572 21574909769015 493000 = true := by
  decide +kernel

private theorem band8_0 :
    Fast6.band (Bands.reduced plus4 minus4 101 104)
      (Bands.reduced minus4 plus4 104 101) fees4
      ((minus4.take 104).map Term.w).sum 57 2048 12288 13653 838685572 21574909769015 33 493000 = true := by
  decide +kernel

private theorem band8_1 :
    Fast6.band (Bands.reduced plus4 minus4 101 104)
      (Bands.reduced minus4 plus4 104 101) fees4
      ((minus4.take 104).map Term.w).sum 57 2048 13653 15018 838685572 21574909769015 33 493000 = true := by
  decide +kernel

private theorem band8_2 :
    Fast6.band (Bands.reduced plus4 minus4 101 104)
      (Bands.reduced minus4 plus4 104 101) fees4
      ((minus4.take 104).map Term.w).sum 58 2048 15018 16384 838685572 21574909769015 33 493000 = true := by
  decide +kernel

private theorem band8_3 :
    Fast6.band (Bands.reduced plus4 minus4 101 104)
      (Bands.reduced minus4 plus4 104 101) fees4
      ((minus4.take 104).map Term.w).sum 59 2048 16384 17749 838685572 21574909769015 34 493000 = true := by
  decide +kernel

private theorem band8_4 :
    Fast6.band (Bands.reduced plus4 minus4 101 104)
      (Bands.reduced minus4 plus4 104 101) fees4
      ((minus4.take 104).map Term.w).sum 59 2048 17749 19114 838685572 21574909769015 34 493000 = true := by
  decide +kernel

private theorem band8_5 :
    Fast6.band (Bands.reduced plus4 minus4 101 104)
      (Bands.reduced minus4 plus4 104 101) fees4
      ((minus4.take 104).map Term.w).sum 59 2048 19114 20480 838685572 21574909769015 34 493000 = true := by
  decide +kernel

private theorem band8_6 :
    Fast6.band (Bands.reduced plus4 minus4 101 104)
      (Bands.reduced minus4 plus4 104 101) fees4
      ((minus4.take 104).map Term.w).sum 59 2048 20480 21845 838685572 21574909769015 34 493000 = true := by
  decide +kernel

private theorem band8_7 :
    Fast6.band (Bands.reduced plus4 minus4 101 104)
      (Bands.reduced minus4 plus4 104 101) fees4
      ((minus4.take 104).map Term.w).sum 59 2048 21845 23210 838685572 21574909769015 34 493000 = true := by
  decide +kernel

private theorem band8_8 :
    Fast6.band (Bands.reduced plus4 minus4 101 104)
      (Bands.reduced minus4 plus4 104 101) fees4
      ((minus4.take 104).map Term.w).sum 59 2048 23210 24576 838685572 21574909769015 34 493000 = true := by
  decide +kernel

private theorem strip8 : Bands.Band plus4 minus4 fees4 0 25165824 50331648 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=101) (k:=104) (s:=12288) (t:=13653) (u:=2048)
      (by decide) (l:=25165824) (h:=27961344) rfl rfl plus4Rate101xpart3 minus4Rate104xpart3
      (Fast6.endpoints reduced8 band8_0))
      (Bands.prune (j:=101) (k:=104) (s:=13653) (t:=15018) (u:=2048)
      (by decide) (l:=27961344) (h:=30756864) rfl rfl plus4Rate101xpart3 minus4Rate104xpart3
      (Fast6.endpoints reduced8 band8_1)))
      (Bands.join
      (Bands.prune (j:=101) (k:=104) (s:=15018) (t:=16384) (u:=2048)
      (by decide) (l:=30756864) (h:=33554432) rfl rfl plus4Rate101xpart3 minus4Rate104xpart3
      (Fast6.endpoints reduced8 band8_2))
      (Bands.prune (j:=101) (k:=104) (s:=16384) (t:=17749) (u:=2048)
      (by decide) (l:=33554432) (h:=36349952) rfl rfl plus4Rate101xpart3 minus4Rate104xpart3
      (Fast6.endpoints reduced8 band8_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=101) (k:=104) (s:=17749) (t:=19114) (u:=2048)
      (by decide) (l:=36349952) (h:=39145472) rfl rfl plus4Rate101xpart3 minus4Rate104xpart3
      (Fast6.endpoints reduced8 band8_4))
      (Bands.prune (j:=101) (k:=104) (s:=19114) (t:=20480) (u:=2048)
      (by decide) (l:=39145472) (h:=41943040) rfl rfl plus4Rate101xpart3 minus4Rate104xpart3
      (Fast6.endpoints reduced8 band8_5)))
      (Bands.join
      (Bands.prune (j:=101) (k:=104) (s:=20480) (t:=21845) (u:=2048)
      (by decide) (l:=41943040) (h:=44738560) rfl rfl plus4Rate101xpart3 minus4Rate104xpart3
      (Fast6.endpoints reduced8 band8_6))
      (Bands.join
      (Bands.prune (j:=101) (k:=104) (s:=21845) (t:=23210) (u:=2048)
      (by decide) (l:=44738560) (h:=47534080) rfl rfl plus4Rate101xpart3 minus4Rate104xpart3
      (Fast6.endpoints reduced8 band8_7))
      (Bands.prune (j:=101) (k:=104) (s:=23210) (t:=24576) (u:=2048)
      (by decide) (l:=47534080) (h:=50331648) rfl rfl plus4Rate101xpart3 minus4Rate104xpart3
      (Fast6.endpoints reduced8 band8_8))))))

theorem wide8 : Bands.Band plus4 minus4 fees4 0 25165824 50331648 :=
  strip8

private theorem plus4Rate176xpart4 :
    Bands.exactRates (plus4.take 176) = true := by
  decide +kernel

private theorem minus4Rate177xpart4 :
    Bands.exactRates (minus4.take 177) = true := by
  decide +kernel

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 176 177)
      (Bands.reduced minus4 plus4 177 176) 603469350 20925799229475 493000 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 176 177)
      (Bands.reduced minus4 plus4 177 176) fees4
      ((minus4.take 177).map Term.w).sum 58 4096 12288 13653 603469350 20925799229475 33 493000 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 176 177)
      (Bands.reduced minus4 plus4 177 176) fees4
      ((minus4.take 177).map Term.w).sum 58 4096 13653 15018 603469350 20925799229475 33 493000 = true := by
  decide +kernel

private theorem band9_2 :
    Fast6.band (Bands.reduced plus4 minus4 176 177)
      (Bands.reduced minus4 plus4 177 176) fees4
      ((minus4.take 177).map Term.w).sum 59 4096 15018 16384 603469350 20925799229475 33 493000 = true := by
  decide +kernel

private theorem band9_3 :
    Fast6.band (Bands.reduced plus4 minus4 176 177)
      (Bands.reduced minus4 plus4 177 176) fees4
      ((minus4.take 177).map Term.w).sum 60 4096 16384 17749 603469350 20925799229475 34 493000 = true := by
  decide +kernel

private theorem band9_4 :
    Fast6.band (Bands.reduced plus4 minus4 176 177)
      (Bands.reduced minus4 plus4 177 176) fees4
      ((minus4.take 177).map Term.w).sum 60 4096 17749 19114 603469350 20925799229475 34 493000 = true := by
  decide +kernel

private theorem band9_5 :
    Fast6.band (Bands.reduced plus4 minus4 176 177)
      (Bands.reduced minus4 plus4 177 176) fees4
      ((minus4.take 177).map Term.w).sum 60 4096 19114 20480 603469350 20925799229475 34 493000 = true := by
  decide +kernel

private theorem band9_6 :
    Fast6.band (Bands.reduced plus4 minus4 176 177)
      (Bands.reduced minus4 plus4 177 176) fees4
      ((minus4.take 177).map Term.w).sum 60 4096 20480 21845 603469350 20925799229475 34 493000 = true := by
  decide +kernel

private theorem band9_7 :
    Fast6.band (Bands.reduced plus4 minus4 176 177)
      (Bands.reduced minus4 plus4 177 176) fees4
      ((minus4.take 177).map Term.w).sum 60 4096 21845 23210 603469350 20925799229475 34 493000 = true := by
  decide +kernel

private theorem band9_8 :
    Fast6.band (Bands.reduced plus4 minus4 176 177)
      (Bands.reduced minus4 plus4 177 176) fees4
      ((minus4.take 177).map Term.w).sum 60 4096 23210 24576 603469350 20925799229475 34 493000 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 50331648 100663296 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=176) (k:=177) (s:=12288) (t:=13653) (u:=4096)
      (by decide) (l:=50331648) (h:=55922688) rfl rfl plus4Rate176xpart4 minus4Rate177xpart4
      (Fast6.endpoints reduced9 band9_0))
      (Bands.prune (j:=176) (k:=177) (s:=13653) (t:=15018) (u:=4096)
      (by decide) (l:=55922688) (h:=61513728) rfl rfl plus4Rate176xpart4 minus4Rate177xpart4
      (Fast6.endpoints reduced9 band9_1)))
      (Bands.join
      (Bands.prune (j:=176) (k:=177) (s:=15018) (t:=16384) (u:=4096)
      (by decide) (l:=61513728) (h:=67108864) rfl rfl plus4Rate176xpart4 minus4Rate177xpart4
      (Fast6.endpoints reduced9 band9_2))
      (Bands.prune (j:=176) (k:=177) (s:=16384) (t:=17749) (u:=4096)
      (by decide) (l:=67108864) (h:=72699904) rfl rfl plus4Rate176xpart4 minus4Rate177xpart4
      (Fast6.endpoints reduced9 band9_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=176) (k:=177) (s:=17749) (t:=19114) (u:=4096)
      (by decide) (l:=72699904) (h:=78290944) rfl rfl plus4Rate176xpart4 minus4Rate177xpart4
      (Fast6.endpoints reduced9 band9_4))
      (Bands.prune (j:=176) (k:=177) (s:=19114) (t:=20480) (u:=4096)
      (by decide) (l:=78290944) (h:=83886080) rfl rfl plus4Rate176xpart4 minus4Rate177xpart4
      (Fast6.endpoints reduced9 band9_5)))
      (Bands.join
      (Bands.prune (j:=176) (k:=177) (s:=20480) (t:=21845) (u:=4096)
      (by decide) (l:=83886080) (h:=89477120) rfl rfl plus4Rate176xpart4 minus4Rate177xpart4
      (Fast6.endpoints reduced9 band9_6))
      (Bands.join
      (Bands.prune (j:=176) (k:=177) (s:=21845) (t:=23210) (u:=4096)
      (by decide) (l:=89477120) (h:=95068160) rfl rfl plus4Rate176xpart4 minus4Rate177xpart4
      (Fast6.endpoints reduced9 band9_7))
      (Bands.prune (j:=176) (k:=177) (s:=23210) (t:=24576) (u:=4096)
      (by decide) (l:=95068160) (h:=100663296) rfl rfl plus4Rate176xpart4 minus4Rate177xpart4
      (Fast6.endpoints reduced9 band9_8))))))

theorem wide9 : Bands.Band plus4 minus4 fees4 0 50331648 100663296 :=
  strip9

end Erdos699.Peaks.Eight.FourPoint.Neighbor35RankBFloor
