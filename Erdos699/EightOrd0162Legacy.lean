module

public import Erdos699.EightOrd0162Table
public import Erdos699.EightOrd6210Upper
public import Erdos699.EightProfileRows
import all Erdos699.EightFinePairRows

/-!
# The previously established inequalities used for 0162

Most entries are read from earlier tables valid for arbitrary positions.
The four remaining two-prime inequalities require only the size of n.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162
open Slots Nine Nine.Combine Fourteen ProductBound ProductTree

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 7500000

set_option exponentiation.threshold 1000000000

private theorem fine15 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    FineRows.cut15.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 424368 + min (low 9 1000000 n 3) 912482 < 1334217 :=
    Twins.estimate hn hn14 FineRows.r15 FineRows.numeric15 FineRows.common15
  clear hn hn14
  simp only [FineRows.cut15, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem fine17 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    FineRows.cut17.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 514412 + min (low 9 1000000 n 3) 855906 < 1369228 :=
    Twins.estimate hn hn14 FineRows.r17 FineRows.numeric17 FineRows.common17
  clear hn hn14
  simp only [FineRows.cut17, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem fine18 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    FineRows.cut18.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 418347 + min (low 9 1000000 n 3) 914621 < 1331351 :=
    Twins.estimate hn hn14 FineRows.r18 FineRows.numeric18 FineRows.common18
  clear hn hn14
  simp only [FineRows.cut18, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem fine2 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    FineRows.cut2.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 862747 + min (low 9 1000000 n 2) 655348 < 1514519 :=
    Twins.estimate hn hn14 FineRows.r2 FineRows.numeric2 FineRows.common2
  clear hn hn14
  simp only [FineRows.cut2, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

theorem legacy_valid {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) : Valid legacyRows (levels n) := by
  unfold Valid legacyRows
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨valid_fetch (Ord0143.valid hin) 11,
    valid_fetch (Ord0143.valid hin) 36,
    valid_fetch (Ord0143.valid hin) 41,
    valid_fetch (Ord0143.valid hin) 43,
    valid_fetch (Ord0143.valid hin) 136,
    valid_fetch (Ord0341.valid hin) 14,
    valid_fetch (Ord0341.valid hin) 47,
    valid_fetch (Ord0341.valid hin) 49,
    valid_fetch (Ord0341.valid hin) 50,
    valid_fetch (Ord0341.valid hin) 62,
    valid_fetch (Ord0341.valid hin) 69,
    valid_fetch (Ord0341.valid hin) 164,
    valid_fetch (Ord0341.valid hin) 165,
    valid_fetch (Ord0341.valid hin) 176,
    valid_fetch (Ord0341.valid hin) 206,
    valid_fetch (Ord0431.valid hin) 4,
    valid_fetch (Ord0431.valid hin) 30,
    valid_fetch (Ord0431.valid hin) 36,
    valid_fetch (Ord0431.valid hin) 42,
    valid_fetch (Ord0431.valid hin) 47,
    valid_fetch (Ord0431.valid hin) 48,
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
    valid_fetch (Ord0431.valid hin) 89,
    valid_fetch (Ord0431.valid hin) 90,
    valid_fetch (Ord0431.valid hin) 91,
    valid_fetch (Ord0431.valid hin) 92,
    valid_fetch (Ord0431.valid hin) 93,
    valid_fetch (Ord0431.valid hin) 176,
    valid_fetch (Ord0431.valid hin) 178,
    valid_fetch (Ord0431.valid hin) 180,
    valid_fetch (Ord0431.valid hin) 182,
    valid_fetch (Ord0431.valid hin) 183,
    valid_fetch (Ord0431.valid hin) 187,
    valid_fetch (Ord0431.valid hin) 191,
    valid_fetch (Ord0431.valid hin) 193,
    valid_fetch (Ord1340.valid hin) 23,
    valid_fetch (Ord1340.valid hin) 49,
    valid_fetch (Ord1340.valid hin) 50,
    valid_fetch (Ord1340.valid hin) 53,
    valid_fetch (Ord1340.valid hin) 55,
    valid_fetch (Ord1340.valid hin) 56,
    valid_fetch (Ord1340.valid hin) 85,
    valid_fetch (Ord1340.valid hin) 92,
    valid_fetch (Ord1340.valid hin) 102,
    valid_fetch (Ord1340.valid hin) 104,
    valid_fetch (Ord1340.valid hin) 105,
    valid_fetch (Ord1340.valid hin) 106,
    valid_fetch (Ord1340.valid hin) 107,
    valid_fetch (Ord1340.valid hin) 111,
    valid_fetch (Ord1340.valid hin) 114,
    valid_fetch (Ord1340.valid hin) 117,
    valid_fetch (Ord1340.valid hin) 119,
    valid_fetch (Ord1340.valid hin) 120,
    valid_fetch (Ord1340.valid hin) 127,
    valid_fetch (Ord1340.valid hin) 138,
    valid_fetch (Ord1340.valid hin) 139,
    valid_fetch (Ord1340.valid hin) 141,
    valid_fetch (Ord1340.valid hin) 142,
    valid_fetch (Ord1340.valid hin) 143,
    valid_fetch (Ord1340.valid hin) 150,
    valid_fetch (Ord1340.valid hin) 151,
    valid_fetch (Ord1340.valid hin) 155,
    valid_fetch (Ord1340.valid hin) 156,
    valid_fetch (Ord1340.valid hin) 158,
    valid_fetch (Ord1340.valid hin) 159,
    valid_fetch (Ord1340.valid hin) 160,
    valid_fetch (Ord1340.valid hin) 166,
    valid_fetch (Ord1340.valid hin) 170,
    valid_fetch (Ord1340.valid hin) 171,
    valid_fetch (Ord1340.valid hin) 173,
    valid_fetch (Ord1340.valid hin) 174,
    valid_fetch (Ord1340.valid hin) 183,
    valid_fetch (Ord1340.valid hin) 188,
    valid_fetch (Ord1340.valid hin) 191,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 0,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 2,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 3,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 6,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 7,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 8,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 9,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 10,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 11,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 13,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 14,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 15,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 17,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 19,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 22,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 23,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 26,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 27,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 28,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 29,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 30,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 32,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 33,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 35,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 40,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 41,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 46,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 47,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 49,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 52,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 54,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 57,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 59,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 60,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 63,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 64,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 65,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 67,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 68,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 69,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 76,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 77,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 78,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 79,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 81,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 83,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 86,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 94,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 95,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 96,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 97,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 98,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 100,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 101,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 102,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 105,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 108,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 110,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 111,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 112,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 116,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 117,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 118,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 119,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 120,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 121,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 123,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 124,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 127,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 130,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 133,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 139,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 143,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 144,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 145,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 149,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 150,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 151,
    valid_fetch (Ord7021.valid hin) 0,
    valid_fetch (Ord7021.valid hin) 6,
    valid_fetch (Ord7021.valid hin) 9,
    valid_fetch (Ord7021.valid hin) 18,
    valid_fetch (Ord7021.valid hin) 20,
    valid_fetch (Ord7021.valid hin) 37,
    valid_fetch (Ord7021.valid hin) 38,
    valid_fetch (Ord7021.valid hin) 42,
    valid_fetch (Ord7021.valid hin) 46,
    valid_fetch (Ord7021.valid hin) 47,
    valid_fetch (Ord7021.valid hin) 62,
    valid_fetch (Ord7021.valid hin) 77,
    valid_fetch (Ord7021.valid hin) 81,
    valid_fetch (Ord7021.valid hin) 116,
    valid_fetch (Ord7021.valid hin) 117,
    valid_fetch (Ord7021.valid hin) 118,
    valid_fetch (Ord7021.valid hin) 119,
    valid_fetch (Ord7021.valid hin) 120,
    valid_fetch (Ord7021.valid hin) 133,
    valid_fetch (Ord7021.valid hin) 134,
    valid_fetch (Ord7021.valid hin) 137,
    valid_fetch (ProfileSpeed.extra_valid hin) 0,
    fine15 hin.large hin.hn14,
    fine17 hin.large hin.hn14,
    fine18 hin.large hin.hn14,
    fine2 hin.large hin.hn14, fun _ => trivial⟩

end Erdos699.Peaks.Eight.Ord0162
