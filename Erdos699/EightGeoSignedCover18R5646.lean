module

public import Erdos699.EightGenusLosses
public import Erdos699.EightGeoSignedD18R5646P0

/-! # The complete list of axis deficits for orders 5646 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Eighteen
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

private def masks5646 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,1⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,3⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,1⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,0⟩)]

theorem complete5646 : Complete 25 ⟨18,5,6,4,6⟩ := by
  apply cover _ (by decide) (L:=masks5646) (by decide +kernel)
  intro x hx
  simp only [masks5646,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @blocked5646_00000000
  · exact @blocked5646_00000001
  · exact @blocked5646_00000002
  · exact @blocked5646_00000003
  · exact @blocked5646_00000010
  · exact @blocked5646_00000011
  · exact @blocked5646_00000100
  · exact @blocked5646_00010001
  · exact @blocked5646_00010002
  · exact @blocked5646_00010010

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Eighteen
