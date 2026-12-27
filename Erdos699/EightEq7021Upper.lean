module

public import Erdos699.EightEqCorners7021
public import Erdos699.EightEqTriple7021
public import Erdos699.EightFreshRows7021

/-!
# All 139 truncated estimates for the order 7021
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord7021
open Nine

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

private theorem bridge {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    ProductTree.Valid ((table.drop 90).take 26) (levels n) := by
  unfold ProductTree.Valid table
  simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Ord7021Rows.bound90 hn hn14,
    Ord7021Rows.bound91 hn hn14,
    Ord7021Rows.bound92 hn hn14,
    Ord7021Rows.bound93 hn hn14,
    Ord7021Rows.bound94 hn hn14,
    Ord7021Rows.bound95 hn hn14,
    Ord7021Rows.bound96 hn hn14,
    Ord7021Rows.bound97 hn hn14,
    Ord7021Rows.bound98 hn hn14,
    Ord7021Rows.bound99 hn hn14,
    Ord7021Rows.bound100 hn hn14,
    Ord7021Rows.bound101 hn hn14,
    Ord7021Rows.bound102 hn hn14,
    Triples.bound103 hn hn14,
    Triples.bound104 hn hn14,
    Triples.bound105 hn hn14,
    Triples.bound106 hn hn14,
    Triples.bound107 hn hn14,
    Triples.bound108 hn hn14,
    Triples.bound109 hn hn14,
    Triples.bound110 hn hn14,
    Triples.bound111 hn hn14,
    Triples.bound112 hn hn14,
    Triples.bound113 hn hn14,
    Triples.bound114 hn hn14,
    Triples.bound115 hn hn14, fun _ => trivial⟩

private theorem final_bounds {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    ProductTree.Valid (table.drop 133) (levels n) := by
  unfold ProductTree.Valid table
  simp only [List.drop_succ_cons, List.drop_zero,
    List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨Ord7021Rows.bound133 hn hn14,
    Ord7021Rows.bound134 hn hn14,
    Ord7021Rows.bound135 hn hn14,
    Ord7021Rows.bound136 hn hn14,
    Ord7021Rows.bound137 hn hn14,
    Ord7021Rows.bound138 hn hn14, fun _ => trivial⟩

theorem valid {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    ProductTree.Valid table (levels n) := by
  intro r hr
  rw [← List.take_append_drop 90 table] at hr
  rcases List.mem_append.mp hr with h | h
  · exact first_bounds hin.large hin.hn14 r h
  rw [← List.take_append_drop 26 (table.drop 90)] at h
  rcases List.mem_append.mp h with h | h
  · exact bridge hin.large hin.hn14 r h
  rw [List.drop_drop, show 90 + 26 = 116 from rfl] at h
  rw [← List.take_append_drop 17 (table.drop 116)] at h
  rcases List.mem_append.mp h with h | h
  · exact middle_bounds hin r h
  rw [List.drop_drop] at h
  exact final_bounds hin.large hin.hn14 r h

end Erdos699.Peaks.Eight.Ord7021
