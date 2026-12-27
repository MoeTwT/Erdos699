module

public import Erdos699.EightReverseSevenMid
public import Erdos699.EightPair37First
public import Erdos699.EightEarlyFlip1026Part1
public import Erdos699.EightEarlyFlip2170Part0
public import Erdos699.EightProduct1012Part0
public import Erdos699.EightJoint7120Part1
public import Erdos699.EightEarlyFlip2160Part1
public import Erdos699.EightEarlyFlip2160Part2
public import Erdos699.EightEarlyRoad2120Part2
import all Erdos699.EightEarlyFlip1026Part1
import all Erdos699.EightEarlyFlip2170Part0
import all Erdos699.EightProduct1012Part0
import all Erdos699.EightJoint7120Part1
import all Erdos699.EightEarlyFlip2160Part1
import all Erdos699.EightEarlyFlip2160Part2
import all Erdos699.EightEarlyRoad2120Part2

/-!
# Ten additional pair bounds for the order 2,0,t,1
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ReverseSeven
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

open Flip1026.Part1 in
private theorem extra149 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut12.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 585606 + min (low 9 1000000 n 3) 801914 < 1386747 :=
    Twins.estimate hn.large hn.hn14 r12 numeric12 common12
  clear hn
  simp only [cut12, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

open Flip2170.Part0 in
private theorem extra171 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut10.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 402597 + min (low 9 1000000 n 3) 924860 < 1323227 :=
    Twins.estimate hn.large hn.hn14 r10 numeric10 common10
  clear hn
  simp only [cut10, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

open Product1012.Part0 in
private theorem extra208 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut12.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 888453 + min (low 9 1000000 n 2) 630620 < 1517460 :=
    Twins.estimate hn.large hn.hn14 r12 numeric12 common12
  clear hn
  simp only [cut12, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

open Joint7120.Part1 in
private theorem extra168 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut23.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 448681 + min (low 9 1000000 n 3) 905616 < 1348482 :=
    Twins.estimate hn.large hn.hn14 r23 numeric23 common23
  clear hn
  simp only [cut23, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

open Flip2160.Part1 in
private theorem extra55 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut19.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 424946 + min (low 9 1000000 n 7) 924815 < 1348311 :=
    Twins.estimate hn.large hn.hn14 r19 numeric19 common19
  clear hn
  simp only [cut19, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

open Flip2160.Part2 in
private theorem extra51 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut25.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 312255 + min (low 9 1000000 n 7) 977151 < 1287043 :=
    Twins.estimate hn.large hn.hn14 r25 numeric25 common25
  clear hn
  simp only [cut25, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

open Road2120.Part2 in
private theorem extra155 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut27.holds (levels n) := by
  have h : min (low 9 1000000 n 7) 901392 + min (low 9 1000000 n 3) 874678 < 1775560 :=
    Twins.estimate hn.large hn.hn14 r27 numeric27 common27
  clear hn
  simp only [cut27, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

def family : List Row := rows ++ [
  Flip1026.Part1.cut12,
  Flip2170.Part0.cut10,
  Pair37.cut3,
  Product1012.Part0.cut12,
  Joint7120.Part1.cut23,
  Flip2160.Part1.cut19,
  Flip2160.Part2.cut25,
  Road2120.Part2.cut27,
  Pair37.cut9914,
  Pair37.cut12]

theorem family_valid {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    ProductTree.Valid family (levels n) := by
  unfold ProductTree.Valid family
  rw [List.forall_mem_append]
  refine ⟨valid_all hn, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨extra149 hn,
    extra171 hn,
    Pair37.cut3_holds hn.large hn.hn14,
    extra208 hn,
    extra168 hn,
    extra55 hn,
    extra51 hn,
    extra155 hn,
    Pair37.cut9914_holds hn.large hn.hn14,
    Pair37.cut12_holds hn.large hn.hn14, fun _ => trivial⟩

end Erdos699.Peaks.Eight.ReverseSeven
