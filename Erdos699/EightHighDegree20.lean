module

public import Erdos699.EightHighScan
public import Erdos699.EightHighIndex2065
public import Erdos699.EightHighIndex2075
public import Erdos699.EightHighIndex2064
public import Erdos699.EightHighIndex2074

/-! # Free support patterns in degree 20 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

private theorem proofcase20_5656_4555 : scan 20 ⟨5,6,5,6⟩ ⟨5,5,5,0⟩ index2065 index2075 = true := by decide +kernel

private theorem case20_5656_4555 : Excluded 20 ⟨5,6,5,6⟩ ⟨5,5,5,0⟩ :=
  reject (i:=1) (j:=1) (six:=index2065) (seven:=index2075)
    (by decide) (by decide) mem_index2065 mem_index2075 proofcase20_5656_4555

private theorem vec20_5656 (s : Shape) (h : s ∈ shapes 20 ⟨5,6,5,6⟩) : Excluded 20 ⟨5,6,5,6⟩ s := by
  change s ∈ [⟨5,5,5,0⟩] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact case20_5656_4555

private theorem proofcase20_5665_4555 : scan 20 ⟨5,6,6,5⟩ ⟨5,5,5,0⟩ index2065 index2075 = true := by decide +kernel

private theorem case20_5665_4555 : Excluded 20 ⟨5,6,6,5⟩ ⟨5,5,5,0⟩ :=
  reject (i:=1) (j:=1) (six:=index2065) (seven:=index2075)
    (by decide) (by decide) mem_index2065 mem_index2075 proofcase20_5665_4555

private theorem vec20_5665 (s : Shape) (h : s ∈ shapes 20 ⟨5,6,6,5⟩) : Excluded 20 ⟨5,6,6,5⟩ s := by
  change s ∈ [⟨5,5,5,0⟩] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact case20_5665_4555

private theorem proofcase20_5746_4455 : scan 20 ⟨5,7,4,6⟩ ⟨4,5,5,0⟩ index2065 index2075 = true := by decide +kernel

private theorem case20_5746_4455 : Excluded 20 ⟨5,7,4,6⟩ ⟨4,5,5,0⟩ :=
  reject (i:=1) (j:=1) (six:=index2065) (seven:=index2075)
    (by decide) (by decide) mem_index2065 mem_index2075 proofcase20_5746_4455

private theorem proofcase20_5746_4545 : scan 20 ⟨5,7,4,6⟩ ⟨5,4,5,0⟩ index2064 index2075 = true := by decide +kernel

private theorem case20_5746_4545 : Excluded 20 ⟨5,7,4,6⟩ ⟨5,4,5,0⟩ :=
  reject (i:=0) (j:=1) (six:=index2064) (seven:=index2075)
    (by decide) (by decide) mem_index2064 mem_index2075 proofcase20_5746_4545

private theorem proofcase20_5746_4554 : scan 20 ⟨5,7,4,6⟩ ⟨5,5,4,0⟩ index2065 index2074 = true := by decide +kernel

private theorem case20_5746_4554 : Excluded 20 ⟨5,7,4,6⟩ ⟨5,5,4,0⟩ :=
  reject (i:=1) (j:=0) (six:=index2065) (seven:=index2074)
    (by decide) (by decide) mem_index2065 mem_index2074 proofcase20_5746_4554

private theorem proofcase20_5746_4555 : scan 20 ⟨5,7,4,6⟩ ⟨5,5,5,1⟩ index2065 index2075 = true := by decide +kernel

private theorem case20_5746_4555 : Excluded 20 ⟨5,7,4,6⟩ ⟨5,5,5,1⟩ :=
  reject (i:=1) (j:=1) (six:=index2065) (seven:=index2075)
    (by decide) (by decide) mem_index2065 mem_index2075 proofcase20_5746_4555

private theorem vec20_5746 (s : Shape) (h : s ∈ shapes 20 ⟨5,7,4,6⟩) : Excluded 20 ⟨5,7,4,6⟩ s := by
  change s ∈ [⟨4,5,5,0⟩, ⟨5,4,5,0⟩, ⟨5,5,4,0⟩, ⟨5,5,5,1⟩] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact case20_5746_4455
  · exact case20_5746_4545
  · exact case20_5746_4554
  · exact case20_5746_4555

private theorem proofcase20_6565_4555 : scan 20 ⟨6,5,6,5⟩ ⟨5,5,5,0⟩ index2065 index2075 = true := by decide +kernel

private theorem case20_6565_4555 : Excluded 20 ⟨6,5,6,5⟩ ⟨5,5,5,0⟩ :=
  reject (i:=1) (j:=1) (six:=index2065) (seven:=index2075)
    (by decide) (by decide) mem_index2065 mem_index2075 proofcase20_6565_4555

private theorem vec20_6565 (s : Shape) (h : s ∈ shapes 20 ⟨6,5,6,5⟩) : Excluded 20 ⟨6,5,6,5⟩ s := by
  change s ∈ [⟨5,5,5,0⟩] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact case20_6565_4555

private theorem vec20_7484 (s : Shape) (h : s ∈ shapes 20 ⟨7,4,8,4⟩) : Excluded 20 ⟨7,4,8,4⟩ s := by
  change s ∈ ([] : List Shape) at h
  contradiction

theorem degree20 (v : Quad) (hv : v ∈ targets 20) (s : Shape) (hs : s ∈ shapes 20 v) :
    Excluded 20 v s := by
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact vec20_5656 _ hs
  · exact vec20_5665 _ hs
  · exact vec20_5746 _ hs
  · exact vec20_6565 _ hs
  · exact vec20_7484 _ hs

end Erdos699.Peaks.Eight.Quint.Geo.High
