module

public import Erdos699.EightHighScan
public import Erdos699.EightHighIndex1865
public import Erdos699.EightHighIndex1875

/-! # Free support patterns in degree 18 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

private theorem proofcase18_4556_4555 : scan 18 ⟨4,5,5,6⟩ ⟨5,5,5,0⟩ index1865 index1875 = true := by decide +kernel

private theorem case18_4556_4555 : Excluded 18 ⟨4,5,5,6⟩ ⟨5,5,5,0⟩ :=
  reject (i:=0) (j:=0) (six:=index1865) (seven:=index1875)
    (by decide) (by decide) mem_index1865 mem_index1875 proofcase18_4556_4555

private theorem vec18_4556 (s : Shape) (h : s ∈ shapes 18 ⟨4,5,5,6⟩) : Excluded 18 ⟨4,5,5,6⟩ s := by
  change s ∈ [⟨5,5,5,0⟩] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact case18_4556_4555

private theorem vec18_5555 (s : Shape) (h : s ∈ shapes 18 ⟨5,5,5,5⟩) : Excluded 18 ⟨5,5,5,5⟩ s := by
  change s ∈ ([] : List Shape) at h
  contradiction

private theorem vec18_5646 (s : Shape) (h : s ∈ shapes 18 ⟨5,6,4,6⟩) : Excluded 18 ⟨5,6,4,6⟩ s := by
  change s ∈ ([] : List Shape) at h
  contradiction

private theorem vec18_5736 (s : Shape) (h : s ∈ shapes 18 ⟨5,7,3,6⟩) : Excluded 18 ⟨5,7,3,6⟩ s := by
  change s ∈ ([] : List Shape) at h
  contradiction

private theorem vec18_7383 (s : Shape) (h : s ∈ shapes 18 ⟨7,3,8,3⟩) : Excluded 18 ⟨7,3,8,3⟩ s := by
  change s ∈ ([] : List Shape) at h
  contradiction

theorem degree18 (v : Quad) (hv : v ∈ targets 18) (s : Shape) (hs : s ∈ shapes 18 v) :
    Excluded 18 v s := by
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact vec18_4556 _ hs
  · exact vec18_5555 _ hs
  · exact vec18_5646 _ hs
  · exact vec18_5736 _ hs
  · exact vec18_7383 _ hs

end Erdos699.Peaks.Eight.Quint.Geo.High
