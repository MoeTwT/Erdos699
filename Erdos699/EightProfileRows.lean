module

public import Erdos699.EightEq7021Upper
public import Erdos699.EightHkFull0143
public import Erdos699.EightHkFull0341
public import Erdos699.EightHkFull0431
public import Erdos699.EightHkFull1340
public import Erdos699.EightStrongerWest
import all Erdos699.EightFinePairRows
import all Erdos699.EightEarlyFlip4201Part0
import all Erdos699.EightEarlyFlip4201Part1
import all Erdos699.EightProduct1220Part0

/-!
# Additional tests on individual staggered cells

The seven estimates below only use the height of the row. The other
fifteen inequalities are arbitrary-position results from earlier tables.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ProfileSpeed
open Slots Nine Nine.Combine Fourteen ProductBound ProductTree

set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1000000000

private theorem row0 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    (Row.mk ⟨0,1,0,1⟩ ⟨0,933229,0,799579⟩ 1727509).holds (levels n) := by
  have h : min (low 9 1000000 n 7) 799579 + min (low 9 1000000 n 3) 933229 < 1727509 :=
    Twins.estimate hn hn14 FineRows.r55 FineRows.numeric55 FineRows.common55
  clear hn hn14
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row1 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    (Row.mk ⟨0,1,1,0⟩ ⟨0,897564,450825,0⟩ 1345803).holds (levels n) := by
  have h := Grid.StrongerWest.cut8 hn ((by decide : 9 ≤ 14).trans hn14)
  clear hn hn14
  simp only [Grid.Cut.holds, Row.holds, Row.value, one_mul, zero_mul, Nat.min_zero, zero_add,
    Nat.add_zero] at *
  omega

private theorem row10 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    (Row.mk ⟨0,1,1,0⟩ ⟨0,525425,944858,0⟩ 1468849).holds (levels n) := by
  have h : min (low 9 1000000 n 5) 944858 + min (low 9 1000000 n 3) 525425 < 1468849 :=
    Twins.estimate hn hn14 Flip4201.Part1.r14 Flip4201.Part1.numeric14 Flip4201.Part1.common14
  clear hn hn14
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row11 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    (Row.mk ⟨0,1,1,0⟩ ⟨0,510077,979588,0⟩ 1484920).holds (levels n) := by
  have h : min (low 9 1000000 n 5) 979588 + min (low 9 1000000 n 3) 510077 < 1484920 :=
    Twins.estimate hn hn14 Flip4201.Part0.r11 Flip4201.Part0.numeric11 Flip4201.Part0.common11
  clear hn hn14
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row17 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    (Row.mk ⟨0,1,1,0⟩ ⟨0,939125,373842,0⟩ 1312719).holds (levels n) := by
  have h : min (low 9 1000000 n 5) 373842 + min (low 9 1000000 n 3) 939125 < 1312719 :=
    Twins.estimate hn hn14 FineRows.r29 FineRows.numeric29 FineRows.common29
  clear hn hn14
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row19 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    (Row.mk ⟨0,1,1,0⟩ ⟨0,956542,356769,0⟩ 1311596).holds (levels n) := by
  have h : min (low 9 1000000 n 5) 356769 + min (low 9 1000000 n 3) 956542 < 1311596 :=
    Twins.estimate hn hn14 FineRows.r16 FineRows.numeric16 FineRows.common16
  clear hn hn14
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row20 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    (Row.mk ⟨1,0,0,1⟩ ⟨551463,0,0,992405⟩ 1530371).holds (levels n) := by
  have h : min (low 9 1000000 n 2) 551463 + min (low 9 1000000 n 7) 992405 < 1530371 :=
    Twins.estimate hn hn14 Product1220.Part0.r7 Product1220.Part0.numeric7 Product1220.Part0.common7
  clear hn hn14
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def extra : List Row := [
  ⟨⟨0,1,0,1⟩, ⟨0,933229,0,799579⟩, 1727509⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,897564,450825,0⟩, 1345803⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,410978,931683⟩, 1341729⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,461531,887344⟩, 1348787⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,370248,956349⟩, 1322672⟩,
  ⟨⟨1,0,0,1⟩, ⟨555290,0,0,944786⟩, 1498781⟩,
  ⟨⟨1,1,0,0⟩, ⟨674406,712606,0,0⟩, 1384828⟩,
  ⟨⟨1,0,0,1⟩, ⟨710368,0,0,825500⟩, 1535868⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,443682,910321⟩, 1353887⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,808468,582040,0⟩, 1389529⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,525425,944858,0⟩, 1468849⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,510077,979588,0⟩, 1484920⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,770066,698293⟩, 1458014⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,699137,734441⟩, 1432670⟩,
  ⟨⟨1,0,0,1⟩, ⟨699783,0,0,841000⟩, 1540783⟩,
  ⟨⟨1,1,0,1⟩, ⟨611204,774990,0,838870⟩, 2224390⟩,
  ⟨⟨1,1,0,1⟩, ⟨517878,863250,0,785000⟩, 2166128⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,939125,373842,0⟩, 1312719⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,924382,389696,0⟩, 1312944⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,956542,356769,0⟩, 1311596⟩,
  ⟨⟨1,0,0,1⟩, ⟨551463,0,0,992405⟩, 1530371⟩,
  ⟨⟨1,0,0,1⟩, ⟨617467,0,0,905246⟩, 1521756⟩]

theorem extra_valid {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    Valid extra (levels n) := by
  unfold Valid extra
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨row0 hin.large hin.hn14,
    row1 hin.large hin.hn14,
    valid_fetch (Ord0143.valid hin) 44,
    valid_fetch (Ord0341.valid hin) 73,
    valid_fetch (Ord1340.valid hin) 41,
    valid_fetch (Ord0341.valid hin) 38,
    valid_fetch (Ord0341.valid hin) 28,
    valid_fetch (Ord0431.valid hin) 95,
    valid_fetch (Ord0341.valid hin) 55,
    valid_fetch (Ord0143.valid hin) 46,
    row10 hin.large hin.hn14,
    row11 hin.large hin.hn14,
    valid_fetch (Ord0143.valid hin) 29,
    valid_fetch (Ord0341.valid hin) 12,
    valid_fetch (Ord1340.valid hin) 187,
    valid_fetch (Ord1340.valid hin) 129,
    valid_fetch (Ord7021.valid hin) 130,
    row17 hin.large hin.hn14,
    valid_fetch (Ord1340.valid hin) 2,
    row19 hin.large hin.hn14,
    row20 hin.large hin.hn14,
    valid_fetch (Ord0143.valid hin) 42, fun _ => trivial⟩

end Erdos699.Peaks.Eight.ProfileSpeed
