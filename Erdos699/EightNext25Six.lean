module

public import Erdos699.EightNext25Cut
public import Erdos699.EightNext25Corners
public import Erdos699.EightNext25Real0
public import Erdos699.EightNext25Real1
public import Erdos699.EightNext25Real2
public import Erdos699.EightNext25Real3
public import Erdos699.EightNext25Real4
public import Erdos699.EightNext25Real5

/-!
# Specialization to the six pairs of costs for order 0413

The six real determinant estimates are unconditional. The hypotheses
below are independent inequalities for good-prime rank products.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded
open Nine
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

structure Ranks : Prop where
  h0 : PairRank 1287 3823 4890 0 125 1988 38500
  h1 : PairRank 1200 4070 4730 0 62 1962 56000
  h2 : PairRank 1272 3946 4782 0 140 1982 45000
  h3 : PairRank 1239 3739 5022 0 125 1985 28000
  h4 : PairRank 1205 4352 4443 0 127 1972 89000
  h5 : PairRank 1268 3884 4848 0 127 1980 41000

theorem prices_of_ranks {n : ℕ} {w : Quad} (ranks : Ranks) (hin : JointSlots.Input n w) :
    Prices (levels n) := by
  constructor
  · exact price_lower25 (x:=1287) (y:=3823) (z:=4890) (k:=125) (r:=1988) (H:=34863)
      (n:=n) (w:=w) (A:=(-947701)) (B:=38500) (C:=42712) (G:=943489) ranks.h0 (@Real0.arch)
      (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide) (by decide) (by decide) hin
  · exact price_lower25 (x:=1200) (y:=4070) (z:=4730) (k:=62) (r:=1962) (H:=35325)
      (n:=n) (w:=w) (A:=(-927891)) (B:=56000) (C:=23923) (G:=959968) ranks.h1 (@Real1.arch)
      (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide) (by decide) (by decide) hin
  · exact price_lower25 (x:=1272) (y:=3946) (z:=4782) (k:=140) (r:=1982) (H:=34961)
      (n:=n) (w:=w) (A:=(-936375)) (B:=45000) (C:=37886) (G:=943489) ranks.h2 (@Real2.arch)
      (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide) (by decide) (by decide) hin
  · exact price_lower25 (x:=1239) (y:=3739) (z:=5022) (k:=125) (r:=1985) (H:=34913)
      (n:=n) (w:=w) (A:=(-944503)) (B:=28000) (C:=23741) (G:=948762) ranks.h3 (@Real3.arch)
      (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide) (by decide) (by decide) hin
  · exact price_lower25 (x:=1205) (y:=4352) (z:=4443) (k:=127) (r:=1972) (H:=35144)
      (n:=n) (w:=w) (A:=(-923546)) (B:=89000) (C:=60268) (G:=952278) ranks.h4 (@Real4.arch)
      (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide) (by decide) (by decide) hin
  · exact price_lower25 (x:=1268) (y:=3884) (z:=4848) (k:=127) (r:=1980) (H:=34996)
      (n:=n) (w:=w) (A:=(-937505)) (B:=41000) (C:=33149) (G:=945356) ranks.h5 (@Real5.arch)
      (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide) (by decide) (by decide) hin

end Erdos699.Peaks.Eight.Hk.Next25.Rounded
