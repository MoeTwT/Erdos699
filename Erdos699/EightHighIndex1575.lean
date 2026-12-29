module

public import Erdos699.EightHighPrefix
public import Erdos699.EightHighIndex1575Data

/-! # Coverage of the moment lookup, split by its first two entries -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

private def ok1575 (r : Row) := (index1575 (200000 * weight 15 r + (1024*r.first+r.second))).contains r

private theorem pair1575_0_0 : testPrefix 3 6 5 15 3 ok1575 0 0 = true := by decide +kernel

private theorem pair1575_0_1 : testPrefix 3 6 5 15 3 ok1575 0 1 = true := by decide +kernel

private theorem pair1575_0_2 : testPrefix 3 6 5 15 3 ok1575 0 2 = true := by decide +kernel

private theorem pair1575_0_3 : testPrefix 3 6 5 15 3 ok1575 0 3 = true := by decide +kernel

private theorem pair1575_0_4 : testPrefix 3 6 5 15 3 ok1575 0 4 = true := by decide +kernel

private theorem pair1575_0_5 : testPrefix 3 6 5 15 3 ok1575 0 5 = true := by decide +kernel

private theorem first1575_0 : (List.range 6).all (testPrefix 3 6 5 15 3 ok1575 0) = true := by
  rw [show List.range 6 = [0,1,2,3,4,5] by decide]
  simp only [List.all_cons,List.all_nil,Bool.true_and,pair1575_0_0,pair1575_0_1,pair1575_0_2,pair1575_0_3,pair1575_0_4,pair1575_0_5]

private theorem pair1575_1_0 : testPrefix 3 6 5 15 3 ok1575 1 0 = true := by decide +kernel

private theorem pair1575_1_1 : testPrefix 3 6 5 15 3 ok1575 1 1 = true := by decide +kernel

private theorem pair1575_1_2 : testPrefix 3 6 5 15 3 ok1575 1 2 = true := by decide +kernel

private theorem pair1575_1_3 : testPrefix 3 6 5 15 3 ok1575 1 3 = true := by decide +kernel

private theorem pair1575_1_4 : testPrefix 3 6 5 15 3 ok1575 1 4 = true := by decide +kernel

private theorem pair1575_1_5 : testPrefix 3 6 5 15 3 ok1575 1 5 = true := by decide +kernel

private theorem first1575_1 : (List.range 6).all (testPrefix 3 6 5 15 3 ok1575 1) = true := by
  rw [show List.range 6 = [0,1,2,3,4,5] by decide]
  simp only [List.all_cons,List.all_nil,Bool.true_and,pair1575_1_0,pair1575_1_1,pair1575_1_2,pair1575_1_3,pair1575_1_4,pair1575_1_5]

private theorem pair1575_2_0 : testPrefix 3 6 5 15 3 ok1575 2 0 = true := by decide +kernel

private theorem pair1575_2_1 : testPrefix 3 6 5 15 3 ok1575 2 1 = true := by decide +kernel

private theorem pair1575_2_2 : testPrefix 3 6 5 15 3 ok1575 2 2 = true := by decide +kernel

private theorem pair1575_2_3 : testPrefix 3 6 5 15 3 ok1575 2 3 = true := by decide +kernel

private theorem pair1575_2_4 : testPrefix 3 6 5 15 3 ok1575 2 4 = true := by decide +kernel

private theorem pair1575_2_5 : testPrefix 3 6 5 15 3 ok1575 2 5 = true := by decide +kernel

private theorem first1575_2 : (List.range 6).all (testPrefix 3 6 5 15 3 ok1575 2) = true := by
  rw [show List.range 6 = [0,1,2,3,4,5] by decide]
  simp only [List.all_cons,List.all_nil,Bool.true_and,pair1575_2_0,pair1575_2_1,pair1575_2_2,pair1575_2_3,pair1575_2_4,pair1575_2_5]

private theorem pair1575_3_0 : testPrefix 3 6 5 15 3 ok1575 3 0 = true := by decide +kernel

private theorem pair1575_3_1 : testPrefix 3 6 5 15 3 ok1575 3 1 = true := by decide +kernel

private theorem pair1575_3_2 : testPrefix 3 6 5 15 3 ok1575 3 2 = true := by decide +kernel

private theorem pair1575_3_3 : testPrefix 3 6 5 15 3 ok1575 3 3 = true := by decide +kernel

private theorem pair1575_3_4 : testPrefix 3 6 5 15 3 ok1575 3 4 = true := by decide +kernel

private theorem pair1575_3_5 : testPrefix 3 6 5 15 3 ok1575 3 5 = true := by decide +kernel

private theorem first1575_3 : (List.range 6).all (testPrefix 3 6 5 15 3 ok1575 3) = true := by
  rw [show List.range 6 = [0,1,2,3,4,5] by decide]
  simp only [List.all_cons,List.all_nil,Bool.true_and,pair1575_3_0,pair1575_3_1,pair1575_3_2,pair1575_3_3,pair1575_3_4,pair1575_3_5]

private theorem pair1575_4_0 : testPrefix 3 6 5 15 3 ok1575 4 0 = true := by decide +kernel

private theorem pair1575_4_1 : testPrefix 3 6 5 15 3 ok1575 4 1 = true := by decide +kernel

private theorem pair1575_4_2 : testPrefix 3 6 5 15 3 ok1575 4 2 = true := by decide +kernel

private theorem pair1575_4_3 : testPrefix 3 6 5 15 3 ok1575 4 3 = true := by decide +kernel

private theorem pair1575_4_4 : testPrefix 3 6 5 15 3 ok1575 4 4 = true := by decide +kernel

private theorem pair1575_4_5 : testPrefix 3 6 5 15 3 ok1575 4 5 = true := by decide +kernel

private theorem first1575_4 : (List.range 6).all (testPrefix 3 6 5 15 3 ok1575 4) = true := by
  rw [show List.range 6 = [0,1,2,3,4,5] by decide]
  simp only [List.all_cons,List.all_nil,Bool.true_and,pair1575_4_0,pair1575_4_1,pair1575_4_2,pair1575_4_3,pair1575_4_4,pair1575_4_5]

private theorem pair1575_5_0 : testPrefix 3 6 5 15 3 ok1575 5 0 = true := by decide +kernel

private theorem pair1575_5_1 : testPrefix 3 6 5 15 3 ok1575 5 1 = true := by decide +kernel

private theorem pair1575_5_2 : testPrefix 3 6 5 15 3 ok1575 5 2 = true := by decide +kernel

private theorem pair1575_5_3 : testPrefix 3 6 5 15 3 ok1575 5 3 = true := by decide +kernel

private theorem pair1575_5_4 : testPrefix 3 6 5 15 3 ok1575 5 4 = true := by decide +kernel

private theorem pair1575_5_5 : testPrefix 3 6 5 15 3 ok1575 5 5 = true := by decide +kernel

private theorem first1575_5 : (List.range 6).all (testPrefix 3 6 5 15 3 ok1575 5) = true := by
  rw [show List.range 6 = [0,1,2,3,4,5] by decide]
  simp only [List.all_cons,List.all_nil,Bool.true_and,pair1575_5_0,pair1575_5_1,pair1575_5_2,pair1575_5_3,pair1575_5_4,pair1575_5_5]

theorem mem_index1575 {r : Row} (h : OnRow 15 7 5 3 r) :
    r ∈ index1575 (200000 * weight 15 r + (1024*r.first+r.second)) := by
  apply List.contains_iff_mem.mp
  apply lookup_prefix (p:=ok1575) (t:=6) _ (by decide) h
  change (List.range 6).all (fun x => (List.range 6).all (testPrefix 3 6 5 15 3 ok1575 x)) = true
  conv_lhs => arg 1; rw [show List.range 6 = [0,1,2,3,4,5] by decide]
  simp only [List.all_cons,List.all_nil,Bool.true_and,first1575_0,first1575_1,first1575_2,first1575_3,first1575_4,first1575_5]

end Erdos699.Peaks.Eight.Quint.Geo.High
