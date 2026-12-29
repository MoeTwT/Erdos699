module

public import Erdos699.EightGeoSignedLosses
public import Erdos699.EightGeoSignedD16R5635P0

/-! # The complete list of axis deficits for orders 5635 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Sixteen
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

private def masks5635 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,1⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,1⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,0⟩)]

theorem complete5635 : Complete ⟨16,5,6,3,5⟩ := by
  apply cover _ (by decide) (L:=masks5635) (by decide +kernel)
  intro x hx
  simp only [masks5635,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @blocked5635_00000000
  · exact @blocked5635_00000001
  · exact @blocked5635_00000002
  · exact @blocked5635_00000010
  · exact @blocked5635_00000011
  · exact @blocked5635_00000100
  · exact @blocked5635_00010001
  · exact @blocked5635_00010010

end Erdos699.Peaks.Eight.Quint.Geo.Sixteen
