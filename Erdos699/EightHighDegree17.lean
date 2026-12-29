module

public import Erdos699.EightHighScan
public import Erdos699.EightHighIndex1765
public import Erdos699.EightHighIndex1775
public import Erdos699.EightHighIndex1764
public import Erdos699.EightHighIndex1774

/-! # Free support patterns in degree 17 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

private theorem proofcase17_3556_4555 : scan 17 ⟨3,5,5,6⟩ ⟨5,5,5,0⟩ index1765 index1775 = true := by decide +kernel

private theorem case17_3556_4555 : Excluded 17 ⟨3,5,5,6⟩ ⟨5,5,5,0⟩ :=
  reject (i:=1) (j:=1) (six:=index1765) (seven:=index1775)
    (by decide) (by decide) mem_index1765 mem_index1775 proofcase17_3556_4555

private theorem vec17_3556 (s : Shape) (h : s ∈ shapes 17 ⟨3,5,5,6⟩) : Excluded 17 ⟨3,5,5,6⟩ s := by
  change s ∈ [⟨5,5,5,0⟩] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact case17_3556_4555

private theorem proofcase17_4546_4455 : scan 17 ⟨4,5,4,6⟩ ⟨4,5,5,0⟩ index1765 index1775 = true := by decide +kernel

private theorem case17_4546_4455 : Excluded 17 ⟨4,5,4,6⟩ ⟨4,5,5,0⟩ :=
  reject (i:=1) (j:=1) (six:=index1765) (seven:=index1775)
    (by decide) (by decide) mem_index1765 mem_index1775 proofcase17_4546_4455

private theorem proofcase17_4546_4545 : scan 17 ⟨4,5,4,6⟩ ⟨5,4,5,0⟩ index1764 index1775 = true := by decide +kernel

private theorem case17_4546_4545 : Excluded 17 ⟨4,5,4,6⟩ ⟨5,4,5,0⟩ :=
  reject (i:=0) (j:=1) (six:=index1764) (seven:=index1775)
    (by decide) (by decide) mem_index1764 mem_index1775 proofcase17_4546_4545

private theorem proofcase17_4546_4554 : scan 17 ⟨4,5,4,6⟩ ⟨5,5,4,0⟩ index1765 index1774 = true := by decide +kernel

private theorem case17_4546_4554 : Excluded 17 ⟨4,5,4,6⟩ ⟨5,5,4,0⟩ :=
  reject (i:=1) (j:=0) (six:=index1765) (seven:=index1774)
    (by decide) (by decide) mem_index1765 mem_index1774 proofcase17_4546_4554

private theorem runcase17_4546_4555_0 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨3,4,4,6,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_1 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨3,4,5,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_2 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨3,4,6,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_3 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨3,5,4,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_4 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨3,5,5,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_5 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨3,6,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_6 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨4,3,4,6,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_7 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨4,3,5,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_8 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨4,3,6,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_9 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨4,4,3,6,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_10 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨4,4,4,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_11 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨4,4,5,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_12 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨4,4,6,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_13 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨4,5,3,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_14 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨4,5,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_15 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨4,5,5,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_16 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨4,6,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_17 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨4,6,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_18 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨5,3,4,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_19 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨5,3,5,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_20 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨5,4,3,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_21 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨5,4,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_22 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨5,4,5,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_23 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨5,5,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_24 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨5,5,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_25 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨6,3,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_26 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨6,4,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase17_4546_4555_27 : testA 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 ⟨6,4,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem proofcase17_4546_4555 : scan 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ index1765 index1775 = true := by
  have h : rowList 17 3 4 1 = [⟨3,4,4,6,0,0,0,0⟩,⟨3,4,5,5,0,0,0,0⟩,⟨3,4,6,4,0,0,0,0⟩,⟨3,5,4,5,0,0,0,0⟩,⟨3,5,5,4,0,0,0,0⟩,⟨3,6,4,4,0,0,0,0⟩,⟨4,3,4,6,0,0,0,0⟩,⟨4,3,5,5,0,0,0,0⟩,⟨4,3,6,4,0,0,0,0⟩,⟨4,4,3,6,0,0,0,0⟩,⟨4,4,4,5,0,0,0,0⟩,⟨4,4,5,4,0,0,0,0⟩,⟨4,4,6,3,0,0,0,0⟩,⟨4,5,3,5,0,0,0,0⟩,⟨4,5,4,4,0,0,0,0⟩,⟨4,5,5,3,0,0,0,0⟩,⟨4,6,3,4,0,0,0,0⟩,⟨4,6,4,3,0,0,0,0⟩,⟨5,3,4,5,0,0,0,0⟩,⟨5,3,5,4,0,0,0,0⟩,⟨5,4,3,5,0,0,0,0⟩,⟨5,4,4,4,0,0,0,0⟩,⟨5,4,5,3,0,0,0,0⟩,⟨5,5,3,4,0,0,0,0⟩,⟨5,5,4,3,0,0,0,0⟩,⟨6,3,4,4,0,0,0,0⟩,⟨6,4,3,4,0,0,0,0⟩,⟨6,4,4,3,0,0,0,0⟩] := by decide +kernel
  unfold scan
  rw [h]
  simp only [List.all_cons,List.all_nil,Bool.true_and,runcase17_4546_4555_0, runcase17_4546_4555_1, runcase17_4546_4555_2, runcase17_4546_4555_3, runcase17_4546_4555_4, runcase17_4546_4555_5, runcase17_4546_4555_6, runcase17_4546_4555_7, runcase17_4546_4555_8, runcase17_4546_4555_9, runcase17_4546_4555_10, runcase17_4546_4555_11, runcase17_4546_4555_12, runcase17_4546_4555_13, runcase17_4546_4555_14, runcase17_4546_4555_15, runcase17_4546_4555_16, runcase17_4546_4555_17, runcase17_4546_4555_18, runcase17_4546_4555_19, runcase17_4546_4555_20, runcase17_4546_4555_21, runcase17_4546_4555_22, runcase17_4546_4555_23, runcase17_4546_4555_24, runcase17_4546_4555_25, runcase17_4546_4555_26, runcase17_4546_4555_27]

private theorem case17_4546_4555 : Excluded 17 ⟨4,5,4,6⟩ ⟨5,5,5,1⟩ :=
  reject (i:=1) (j:=1) (six:=index1765) (seven:=index1775)
    (by decide) (by decide) mem_index1765 mem_index1775 proofcase17_4546_4555

private theorem vec17_4546 (s : Shape) (h : s ∈ shapes 17 ⟨4,5,4,6⟩) : Excluded 17 ⟨4,5,4,6⟩ s := by
  change s ∈ [⟨4,5,5,0⟩, ⟨5,4,5,0⟩, ⟨5,5,4,0⟩, ⟨5,5,5,1⟩] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact case17_4546_4455
  · exact case17_4546_4545
  · exact case17_4546_4554
  · exact case17_4546_4555

private theorem vec17_5545 (s : Shape) (h : s ∈ shapes 17 ⟨5,5,4,5⟩) : Excluded 17 ⟨5,5,4,5⟩ s := by
  change s ∈ ([] : List Shape) at h
  contradiction

private theorem vec17_5636 (s : Shape) (h : s ∈ shapes 17 ⟨5,6,3,6⟩) : Excluded 17 ⟨5,6,3,6⟩ s := by
  change s ∈ ([] : List Shape) at h
  contradiction

private theorem vec17_6373 (s : Shape) (h : s ∈ shapes 17 ⟨6,3,7,3⟩) : Excluded 17 ⟨6,3,7,3⟩ s := by
  change s ∈ ([] : List Shape) at h
  contradiction

theorem degree17 (v : Quad) (hv : v ∈ targets 17) (s : Shape) (hs : s ∈ shapes 17 v) :
    Excluded 17 v s := by
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact vec17_3556 _ hs
  · exact vec17_4546 _ hs
  · exact vec17_5545 _ hs
  · exact vec17_5636 _ hs
  · exact vec17_6373 _ hs

end Erdos699.Peaks.Eight.Quint.Geo.High
