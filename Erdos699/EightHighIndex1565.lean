module

public import Erdos699.EightHighPrefix
public import Erdos699.EightHighIndex1565Data

/-! # Coverage of the moment lookup, split by its first two entries -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

private def ok1565 (r : Row) := (index1565 (200000 * weight 15 r + r.first)).contains r

private theorem pair1565_0_0 : testPrefix 3 5 5 15 3 ok1565 0 0 = true := by decide +kernel

private theorem pair1565_0_1 : testPrefix 3 5 5 15 3 ok1565 0 1 = true := by decide +kernel

private theorem pair1565_0_2 : testPrefix 3 5 5 15 3 ok1565 0 2 = true := by decide +kernel

private theorem pair1565_0_3 : testPrefix 3 5 5 15 3 ok1565 0 3 = true := by decide +kernel

private theorem pair1565_0_4 : testPrefix 3 5 5 15 3 ok1565 0 4 = true := by decide +kernel

private theorem pair1565_0_5 : testPrefix 3 5 5 15 3 ok1565 0 5 = true := by decide +kernel

private theorem first1565_0 : (List.range 6).all (testPrefix 3 5 5 15 3 ok1565 0) = true := by
  rw [show List.range 6 = [0,1,2,3,4,5] by decide]
  simp only [List.all_cons,List.all_nil,Bool.true_and,pair1565_0_0,pair1565_0_1,pair1565_0_2,pair1565_0_3,pair1565_0_4,pair1565_0_5]

private theorem pair1565_1_0 : testPrefix 3 5 5 15 3 ok1565 1 0 = true := by decide +kernel

private theorem pair1565_1_1 : testPrefix 3 5 5 15 3 ok1565 1 1 = true := by decide +kernel

private theorem pair1565_1_2 : testPrefix 3 5 5 15 3 ok1565 1 2 = true := by decide +kernel

private theorem pair1565_1_3 : testPrefix 3 5 5 15 3 ok1565 1 3 = true := by decide +kernel

private theorem pair1565_1_4 : testPrefix 3 5 5 15 3 ok1565 1 4 = true := by decide +kernel

private theorem pair1565_1_5 : testPrefix 3 5 5 15 3 ok1565 1 5 = true := by decide +kernel

private theorem first1565_1 : (List.range 6).all (testPrefix 3 5 5 15 3 ok1565 1) = true := by
  rw [show List.range 6 = [0,1,2,3,4,5] by decide]
  simp only [List.all_cons,List.all_nil,Bool.true_and,pair1565_1_0,pair1565_1_1,pair1565_1_2,pair1565_1_3,pair1565_1_4,pair1565_1_5]

private theorem pair1565_2_0 : testPrefix 3 5 5 15 3 ok1565 2 0 = true := by decide +kernel

private theorem pair1565_2_1 : testPrefix 3 5 5 15 3 ok1565 2 1 = true := by decide +kernel

private theorem pair1565_2_2 : testPrefix 3 5 5 15 3 ok1565 2 2 = true := by decide +kernel

private theorem pair1565_2_3 : testPrefix 3 5 5 15 3 ok1565 2 3 = true := by decide +kernel

private theorem pair1565_2_4 : testPrefix 3 5 5 15 3 ok1565 2 4 = true := by decide +kernel

private theorem pair1565_2_5 : testPrefix 3 5 5 15 3 ok1565 2 5 = true := by decide +kernel

private theorem first1565_2 : (List.range 6).all (testPrefix 3 5 5 15 3 ok1565 2) = true := by
  rw [show List.range 6 = [0,1,2,3,4,5] by decide]
  simp only [List.all_cons,List.all_nil,Bool.true_and,pair1565_2_0,pair1565_2_1,pair1565_2_2,pair1565_2_3,pair1565_2_4,pair1565_2_5]

private theorem pair1565_3_0 : testPrefix 3 5 5 15 3 ok1565 3 0 = true := by decide +kernel

private theorem pair1565_3_1 : testPrefix 3 5 5 15 3 ok1565 3 1 = true := by decide +kernel

private theorem pair1565_3_2 : testPrefix 3 5 5 15 3 ok1565 3 2 = true := by decide +kernel

private theorem pair1565_3_3 : testPrefix 3 5 5 15 3 ok1565 3 3 = true := by decide +kernel

private theorem pair1565_3_4 : testPrefix 3 5 5 15 3 ok1565 3 4 = true := by decide +kernel

private theorem pair1565_3_5 : testPrefix 3 5 5 15 3 ok1565 3 5 = true := by decide +kernel

private theorem first1565_3 : (List.range 6).all (testPrefix 3 5 5 15 3 ok1565 3) = true := by
  rw [show List.range 6 = [0,1,2,3,4,5] by decide]
  simp only [List.all_cons,List.all_nil,Bool.true_and,pair1565_3_0,pair1565_3_1,pair1565_3_2,pair1565_3_3,pair1565_3_4,pair1565_3_5]

private theorem pair1565_4_0 : testPrefix 3 5 5 15 3 ok1565 4 0 = true := by decide +kernel

private theorem pair1565_4_1 : testPrefix 3 5 5 15 3 ok1565 4 1 = true := by decide +kernel

private theorem pair1565_4_2 : testPrefix 3 5 5 15 3 ok1565 4 2 = true := by decide +kernel

private theorem pair1565_4_3 : testPrefix 3 5 5 15 3 ok1565 4 3 = true := by decide +kernel

private theorem pair1565_4_4 : testPrefix 3 5 5 15 3 ok1565 4 4 = true := by decide +kernel

private theorem pair1565_4_5 : testPrefix 3 5 5 15 3 ok1565 4 5 = true := by decide +kernel

private theorem first1565_4 : (List.range 6).all (testPrefix 3 5 5 15 3 ok1565 4) = true := by
  rw [show List.range 6 = [0,1,2,3,4,5] by decide]
  simp only [List.all_cons,List.all_nil,Bool.true_and,pair1565_4_0,pair1565_4_1,pair1565_4_2,pair1565_4_3,pair1565_4_4,pair1565_4_5]

private theorem pair1565_5_0 : testPrefix 3 5 5 15 3 ok1565 5 0 = true := by decide +kernel

private theorem pair1565_5_1 : testPrefix 3 5 5 15 3 ok1565 5 1 = true := by decide +kernel

private theorem pair1565_5_2 : testPrefix 3 5 5 15 3 ok1565 5 2 = true := by decide +kernel

private theorem pair1565_5_3 : testPrefix 3 5 5 15 3 ok1565 5 3 = true := by decide +kernel

private theorem pair1565_5_4 : testPrefix 3 5 5 15 3 ok1565 5 4 = true := by decide +kernel

private theorem pair1565_5_5 : testPrefix 3 5 5 15 3 ok1565 5 5 = true := by decide +kernel

private theorem first1565_5 : (List.range 6).all (testPrefix 3 5 5 15 3 ok1565 5) = true := by
  rw [show List.range 6 = [0,1,2,3,4,5] by decide]
  simp only [List.all_cons,List.all_nil,Bool.true_and,pair1565_5_0,pair1565_5_1,pair1565_5_2,pair1565_5_3,pair1565_5_4,pair1565_5_5]

theorem mem_index1565 {r : Row} (h : OnRow 15 6 5 3 r) :
    r ∈ index1565 (200000 * weight 15 r + r.first) := by
  apply List.contains_iff_mem.mp
  apply lookup_prefix (p:=ok1565) (t:=5) _ (by decide) h
  change (List.range 6).all (fun x => (List.range 6).all (testPrefix 3 5 5 15 3 ok1565 x)) = true
  conv_lhs => arg 1; rw [show List.range 6 = [0,1,2,3,4,5] by decide]
  simp only [List.all_cons,List.all_nil,Bool.true_and,first1565_0,first1565_1,first1565_2,first1565_3,first1565_4,first1565_5]

end Erdos699.Peaks.Eight.Quint.Geo.High
