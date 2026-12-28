module

public import Erdos699.EightOrdTwoTable
public import Erdos699.EightOrd0162Table
public import Erdos699.EightOrd0162Prices
public import Erdos699.EightNext25Finish
public import Erdos699.EightProfileRows
public import Erdos699.EightOrd6210Upper
import all Erdos699.EightFinePairRows

/-!
# Validity of the common estimates for 0612 and 0216

Each row is valid independently of the four positions. The determinant
comparisons use the integer scales of the corresponding price estimates.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.OrdTwo
open Slots Nine Nine.Combine Fourteen ProductBound ProductTree Hk

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 7500000

set_option exponentiation.threshold 1000000000

private theorem fine39 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    FineRows.cut39.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 436494 + min (low 9 1000000 n 3) 904630 < 1339880 :=
    Twins.estimate hn hn14 FineRows.r39 FineRows.numeric39 FineRows.common39
  clear hn hn14
  simp only [FineRows.cut39, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem legacy_valid {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) : Valid legacyRows (levels n) := by
  unfold Valid legacyRows
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨valid_fetch (Ord0143.valid hin) 27,
    valid_fetch (Ord0143.valid hin) 37,
    valid_fetch (Ord0143.valid hin) 43,
    valid_fetch (Ord0143.valid hin) 136,
    valid_fetch (Ord0341.valid hin) 14,
    valid_fetch (Ord0341.valid hin) 32,
    valid_fetch (Ord0341.valid hin) 43,
    valid_fetch (Ord0341.valid hin) 46,
    valid_fetch (Ord0341.valid hin) 49,
    valid_fetch (Ord0341.valid hin) 118,
    valid_fetch (Ord0341.valid hin) 164,
    valid_fetch (Ord0413.legacy_valid hin (Hk.pair_bounds hin)) 27,
    valid_fetch (Ord0413.legacy_valid hin (Hk.pair_bounds hin)) 29,
    valid_fetch (Ord0431.valid hin) 4,
    valid_fetch (Ord0431.valid hin) 13,
    valid_fetch (Ord0431.valid hin) 20,
    valid_fetch (Ord0431.valid hin) 28,
    valid_fetch (Ord0431.valid hin) 30,
    valid_fetch (Ord0431.valid hin) 36,
    valid_fetch (Ord0431.valid hin) 40,
    valid_fetch (Ord0431.valid hin) 42,
    valid_fetch (Ord0431.valid hin) 46,
    valid_fetch (Ord0431.valid hin) 78,
    valid_fetch (Ord0431.valid hin) 79,
    valid_fetch (Ord0431.valid hin) 80,
    valid_fetch (Ord0431.valid hin) 81,
    valid_fetch (Ord0431.valid hin) 82,
    valid_fetch (Ord0431.valid hin) 83,
    valid_fetch (Ord0431.valid hin) 84,
    valid_fetch (Ord0431.valid hin) 85,
    valid_fetch (Ord0431.valid hin) 86,
    valid_fetch (Ord0431.valid hin) 87,
    valid_fetch (Ord0431.valid hin) 88,
    valid_fetch (Ord0431.valid hin) 89,
    valid_fetch (Ord0431.valid hin) 90,
    valid_fetch (Ord0431.valid hin) 91,
    valid_fetch (Ord0431.valid hin) 92,
    valid_fetch (Ord0431.valid hin) 93,
    valid_fetch (Ord0431.valid hin) 96,
    valid_fetch (Ord0431.valid hin) 109,
    valid_fetch (Ord0431.valid hin) 120,
    valid_fetch (Ord0431.valid hin) 135,
    valid_fetch (Ord0431.valid hin) 137,
    valid_fetch (Ord0431.valid hin) 145,
    valid_fetch (Ord0431.valid hin) 177,
    valid_fetch (Ord0431.valid hin) 183,
    valid_fetch (Ord0431.valid hin) 194,
    valid_fetch (Ord1340.valid hin) 50,
    valid_fetch (Ord1340.valid hin) 53,
    valid_fetch (Ord1340.valid hin) 56,
    valid_fetch (Ord1340.valid hin) 57,
    valid_fetch (Ord1340.valid hin) 65,
    valid_fetch (Ord1340.valid hin) 69,
    valid_fetch (Ord1340.valid hin) 72,
    valid_fetch (Ord1340.valid hin) 73,
    valid_fetch (Ord1340.valid hin) 96,
    valid_fetch (Ord1340.valid hin) 99,
    valid_fetch (Ord1340.valid hin) 102,
    valid_fetch (Ord1340.valid hin) 104,
    valid_fetch (Ord1340.valid hin) 141,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 0,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 1,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 2,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 3,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 4,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 5,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 6,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 7,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 11,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 12,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 13,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 16,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 17,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 18,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 19,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 21,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 24,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 27,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 28,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 29,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 30,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 32,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 34,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 35,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 37,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 38,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 43,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 45,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 46,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 50,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 51,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 55,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 59,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 60,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 65,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 73,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 130,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 131,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 138,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 143,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 148,
    valid_fetch (Ord7021.valid hin) 0,
    valid_fetch (Ord7021.valid hin) 6,
    valid_fetch (Ord7021.valid hin) 8,
    valid_fetch (Ord7021.valid hin) 9,
    valid_fetch (Ord7021.valid hin) 14,
    valid_fetch (Ord7021.valid hin) 18,
    valid_fetch (Ord7021.valid hin) 41,
    valid_fetch (Ord7021.valid hin) 57,
    valid_fetch (Ord7021.valid hin) 104,
    valid_fetch (Ord7021.valid hin) 111,
    valid_fetch (ProfileSpeed.extra_valid hin) 10,
    valid_fetch (ProfileSpeed.extra_valid hin) 11,
    fine39 hin.large hin.hn14, fun _ => trivial⟩

private theorem poleRows_valid {x : Quad} (pole : PolePrices x) : Valid poleRows x := by
  unfold Valid poleRows
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Hk.cut23 (a:=779000) (b:=699974) (by decide) pole.h23e (by decide +kernel),
    Hk.cut23 (a:=785000) (b:=696508) (by decide) pole.h23e (by decide +kernel), fun _ => trivial⟩

private theorem pairRows_valid {x : Quad} (pair : Ord0413.OtherPrices x) : Valid pairRows x := by
  unfold Valid pairRows
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Hk.cut23 (a:=842000) (b:=663172) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=845000) (b:=661035) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=851000) (b:=657464) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=848000) (b:=659140) (by decide) pair.h23_0 (by decide +kernel),
    Hk.cut23 (a:=821000) (b:=678832) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=824000) (b:=676336) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=818000) (b:=681761) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=827000) (b:=674199) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=816838) (b:=683036) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=818001) (b:=681760) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=819500) (b:=680236) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=821001) (b:=678831) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut23 (a:=822500) (b:=677535) (by decide) pair.h23_4 (by decide +kernel),
    Hk.cut27 (a:=842000) (d:=661584) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=860000) (d:=659210) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=863000) (d:=659127) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=866000) (d:=659118) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=869000) (d:=659118) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=848000) (d:=660429) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=851000) (d:=659990) (by decide) pair.h27_1 (by decide +kernel),
    Hk.cut27 (a:=827000) (d:=664397) (by decide) pair.h27_5 (by decide +kernel), fun _ => trivial⟩

private theorem fiveRows_valid {x : Quad} (p25 : Next25.Rounded.Prices x) : Valid fiveRows x := by
  unfold Valid fiveRows
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Next25.cut25 (a:=842000) (c:=684524) (by decide) p25.h0 (by decide +kernel),
    Next25.cut25 (a:=845000) (c:=682526) (by decide) p25.h0 (by decide +kernel),
    Next25.cut25 (a:=848000) (c:=681009) (by decide) p25.h0 (by decide +kernel),
    Next25.cut25 (a:=823567) (c:=696912) (by decide) p25.h2 (by decide +kernel),
    Next25.cut25 (a:=746000) (c:=755586) (by decide) p25.h4 (by decide +kernel),
    Next25.cut25 (a:=752000) (c:=742735) (by decide) p25.h4 (by decide +kernel),
    Next25.cut25 (a:=764000) (c:=732646) (by decide) p25.h4 (by decide +kernel),
    Next25.cut25 (a:=833000) (c:=689801) (by decide) p25.h5 (by decide +kernel),
    Next25.cut25 (a:=830000) (c:=692287) (by decide) p25.h5 (by decide +kernel),
    Next25.cut25 (a:=839000) (c:=686642) (by decide) p25.h5 (by decide +kernel),
    Next25.cut25 (a:=831500) (c:=690949) (by decide) p25.h5 (by decide +kernel),
    Next25.cut25 (a:=832999) (c:=689802) (by decide) p25.h5 (by decide +kernel), fun _ => trivial⟩

private theorem newRows_valid {x : Quad} (h : Ord0162.Prices x) : Valid newRows x := by
  unfold Valid newRows
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Hk.cut23 (a:=659000) (b:=774378) (by decide) h.h42 (by decide +kernel),
    Hk.cut23 (a:=809000) (b:=685935) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=803000) (b:=687886) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=788000) (b:=694778) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=791000) (b:=693150) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=797000) (b:=690280) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=800000) (b:=689026) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=812000) (b:=685117) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=815000) (b:=684400) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=800001) (b:=689025) (by decide) h.h46 (by decide +kernel),
    Hk.cut23 (a:=801500) (b:=688442) (by decide) h.h46 (by decide +kernel),
    Next25.cut25 (a:=815000) (c:=698586) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=812000) (c:=699900) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=803000) (c:=707813) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=806000) (c:=704253) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=809000) (c:=701735) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=818000) (c:=697708) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=821000) (c:=697220) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=802006) (c:=709365) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=802999) (c:=707814) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=815001) (c:=698585) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=816500) (c:=698096) (by decide) h.h48 (by decide +kernel),
    Next25.cut25 (a:=818001) (c:=697707) (by decide) h.h48 (by decide +kernel),
    Hk.cut23 (a:=866000) (b:=639208) (by decide) h.h49 (by decide +kernel),
    Hk.cut23 (a:=869000) (b:=631571) (by decide) h.h49 (by decide +kernel),
    Hk.cut23 (a:=878000) (b:=617615) (by decide) h.h49 (by decide +kernel),
    Hk.cut23 (a:=833000) (b:=669200) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=836000) (b:=667184) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=830000) (b:=671546) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=839000) (b:=665456) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=827085) (b:=674198) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=828542) (b:=672822) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=830001) (b:=671545) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=831500) (b:=670329) (by decide) h.h5 (by decide +kernel),
    Hk.cut23 (a:=854000) (b:=655968) (by decide) h.h52 (by decide +kernel),
    Hk.cut23 (a:=857000) (b:=654010) (by decide) h.h52 (by decide +kernel),
    Hk.cut23 (a:=860000) (b:=652271) (by decide) h.h52 (by decide +kernel),
    Next25.cut25 (a:=857000) (c:=666597) (by decide) h.h53 (by decide +kernel),
    Next25.cut25 (a:=851000) (c:=675789) (by decide) h.h55 (by decide +kernel), fun _ => trivial⟩

theorem valid {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    ProductTree.Valid table (levels n) :=
  Ord0162.append_valid (legacy_valid hin)
    (Ord0162.append_valid (poleRows_valid (Hk.pole_prices hin))
      (Ord0162.append_valid (pairRows_valid (Next25.Rounded.remainingPrices hin))
        (Ord0162.append_valid
          (fiveRows_valid (Next25.Rounded.prices_of_ranks Next25.Rounded.ranks0413 hin))
          (newRows_valid (Ord0162.proved_prices hin)))))

end Erdos699.Peaks.Eight.OrdTwo
