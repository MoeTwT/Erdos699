module

public import Erdos699.EightHighScan
public import Erdos699.EightHighIndex1665
public import Erdos699.EightHighIndex1675
public import Erdos699.EightHighIndex1664
public import Erdos699.EightHighIndex1674

/-! # Free support patterns in degree 16 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

private theorem proofcase16_4545_4455 : scan 16 ⟨4,5,4,5⟩ ⟨4,5,5,1⟩ index1665 index1675 = true := by decide +kernel

private theorem case16_4545_4455 : Excluded 16 ⟨4,5,4,5⟩ ⟨4,5,5,1⟩ :=
  reject (i:=1) (j:=1) (six:=index1665) (seven:=index1675)
    (by decide) (by decide) mem_index1665 mem_index1675 proofcase16_4545_4455

private theorem proofcase16_4545_4545 : scan 16 ⟨4,5,4,5⟩ ⟨5,4,5,1⟩ index1664 index1675 = true := by decide +kernel

private theorem case16_4545_4545 : Excluded 16 ⟨4,5,4,5⟩ ⟨5,4,5,1⟩ :=
  reject (i:=1) (j:=1) (six:=index1664) (seven:=index1675)
    (by decide) (by decide) mem_index1664 mem_index1675 proofcase16_4545_4545

private theorem proofcase16_4545_4554 : scan 16 ⟨4,5,4,5⟩ ⟨5,5,4,1⟩ index1665 index1674 = true := by decide +kernel

private theorem case16_4545_4554 : Excluded 16 ⟨4,5,4,5⟩ ⟨5,5,4,1⟩ :=
  reject (i:=1) (j:=1) (six:=index1665) (seven:=index1674)
    (by decide) (by decide) mem_index1665 mem_index1674 proofcase16_4545_4554

private theorem proofcase16_4545_4555 : scan 16 ⟨4,5,4,5⟩ ⟨5,5,5,1⟩ index1665 index1675 = true := by decide +kernel

private theorem case16_4545_4555 : Excluded 16 ⟨4,5,4,5⟩ ⟨5,5,5,1⟩ :=
  reject (i:=1) (j:=1) (six:=index1665) (seven:=index1675)
    (by decide) (by decide) mem_index1665 mem_index1675 proofcase16_4545_4555

private theorem vec16_4545 (s : Shape) (h : s ∈ shapes 16 ⟨4,5,4,5⟩) : Excluded 16 ⟨4,5,4,5⟩ s := by
  change s ∈ [⟨4,5,5,1⟩, ⟨5,4,5,1⟩, ⟨5,5,4,1⟩, ⟨5,5,5,1⟩] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact case16_4545_4455
  · exact case16_4545_4545
  · exact case16_4545_4554
  · exact case16_4545_4555

private theorem proofcase16_4554_4555 : scan 16 ⟨4,5,5,4⟩ ⟨5,5,5,1⟩ index1665 index1675 = true := by decide +kernel

private theorem case16_4554_4555 : Excluded 16 ⟨4,5,5,4⟩ ⟨5,5,5,1⟩ :=
  reject (i:=1) (j:=1) (six:=index1665) (seven:=index1675)
    (by decide) (by decide) mem_index1665 mem_index1675 proofcase16_4554_4555

private theorem vec16_4554 (s : Shape) (h : s ∈ shapes 16 ⟨4,5,5,4⟩) : Excluded 16 ⟨4,5,5,4⟩ s := by
  change s ∈ [⟨5,5,5,1⟩] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact case16_4554_4555

private theorem vec16_5373 (s : Shape) (h : s ∈ shapes 16 ⟨5,3,7,3⟩) : Excluded 16 ⟨5,3,7,3⟩ s := by
  change s ∈ ([] : List Shape) at h
  contradiction

private theorem proofcase16_5454_4555 : scan 16 ⟨5,4,5,4⟩ ⟨5,5,5,1⟩ index1665 index1675 = true := by decide +kernel

private theorem case16_5454_4555 : Excluded 16 ⟨5,4,5,4⟩ ⟨5,5,5,1⟩ :=
  reject (i:=1) (j:=1) (six:=index1665) (seven:=index1675)
    (by decide) (by decide) mem_index1665 mem_index1675 proofcase16_5454_4555

private theorem vec16_5454 (s : Shape) (h : s ∈ shapes 16 ⟨5,4,5,4⟩) : Excluded 16 ⟨5,4,5,4⟩ s := by
  change s ∈ [⟨5,5,5,1⟩] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact case16_5454_4555

private theorem vec16_5635 (s : Shape) (h : s ∈ shapes 16 ⟨5,6,3,5⟩) : Excluded 16 ⟨5,6,3,5⟩ s := by
  change s ∈ ([] : List Shape) at h
  contradiction

theorem degree16 (v : Quad) (hv : v ∈ targets 16) (s : Shape) (hs : s ∈ shapes 16 v) :
    Excluded 16 v s := by
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact vec16_4545 _ hs
  · exact vec16_4554 _ hs
  · exact vec16_5373 _ hs
  · exact vec16_5454 _ hs
  · exact vec16_5635 _ hs

end Erdos699.Peaks.Eight.Quint.Geo.High
