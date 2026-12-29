module

public import Erdos699.EightHighScan
public import Erdos699.EightHighIndex1965
public import Erdos699.EightHighIndex1975

/-! # Free support patterns in degree 19 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

private theorem vec19_4656 (s : Shape) (h : s ∈ shapes 19 ⟨4,6,5,6⟩) : Excluded 19 ⟨4,6,5,6⟩ s := by
  change s ∈ ([] : List Shape) at h
  contradiction

private theorem proofcase19_5655_4555 : scan 19 ⟨5,6,5,5⟩ ⟨5,5,5,0⟩ index1965 index1975 = true := by decide +kernel

private theorem case19_5655_4555 : Excluded 19 ⟨5,6,5,5⟩ ⟨5,5,5,0⟩ :=
  reject (i:=0) (j:=0) (six:=index1965) (seven:=index1975)
    (by decide) (by decide) mem_index1965 mem_index1975 proofcase19_5655_4555

private theorem vec19_5655 (s : Shape) (h : s ∈ shapes 19 ⟨5,6,5,5⟩) : Excluded 19 ⟨5,6,5,5⟩ s := by
  change s ∈ [⟨5,5,5,0⟩] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact case19_5655_4555

private theorem vec19_5746 (s : Shape) (h : s ∈ shapes 19 ⟨5,7,4,6⟩) : Excluded 19 ⟨5,7,4,6⟩ s := by
  change s ∈ ([] : List Shape) at h
  contradiction

private theorem vec19_6483 (s : Shape) (h : s ∈ shapes 19 ⟨6,4,8,3⟩) : Excluded 19 ⟨6,4,8,3⟩ s := by
  change s ∈ ([] : List Shape) at h
  contradiction

private theorem vec19_6565 (s : Shape) (h : s ∈ shapes 19 ⟨6,5,6,5⟩) : Excluded 19 ⟨6,5,6,5⟩ s := by
  change s ∈ ([] : List Shape) at h
  contradiction

private theorem vec19_6737 (s : Shape) (h : s ∈ shapes 19 ⟨6,7,3,7⟩) : Excluded 19 ⟨6,7,3,7⟩ s := by
  change s ∈ ([] : List Shape) at h
  contradiction

theorem degree19 (v : Quad) (hv : v ∈ targets 19) (s : Shape) (hs : s ∈ shapes 19 v) :
    Excluded 19 v s := by
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact vec19_4656 _ hs
  · exact vec19_5655 _ hs
  · exact vec19_5746 _ hs
  · exact vec19_6483 _ hs
  · exact vec19_6565 _ hs
  · exact vec19_6737 _ hs

end Erdos699.Peaks.Eight.Quint.Geo.High
