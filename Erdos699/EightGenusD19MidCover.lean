module

public import Erdos699.EightGenusRadix
public import Erdos699.EightGenusVariableLoss
public import Erdos699.EightGenusD19MidP0

/-! # Degree nineteen with at most twenty-five marks -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Nineteen
set_option Elab.async false
set_option maxHeartbeats 65000000
set_option maxRecDepth 40000

private def masks4656 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,1⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,3⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,4⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,5⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,2⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,3⟩),
   (⟨0,0,0,0⟩,⟨0,0,2,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,2,1⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,1⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,2⟩),
   (⟨0,0,0,0⟩,⟨0,1,1,0⟩),
   (⟨0,0,0,0⟩,⟨1,0,0,0⟩),
   (⟨0,0,0,0⟩,⟨1,0,0,1⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,1⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,3⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,4⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,2⟩),
   (⟨0,0,0,1⟩,⟨0,0,2,0⟩),
   (⟨0,0,0,1⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,1⟩,⟨0,1,0,1⟩),
   (⟨0,0,0,1⟩,⟨1,0,0,0⟩),
   (⟨0,0,0,2⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,2⟩,⟨0,0,0,3⟩),
   (⟨0,0,0,2⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,2⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,2⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,3⟩,⟨0,0,1,0⟩),
   (⟨0,0,1,0⟩,⟨0,0,1,0⟩),
   (⟨0,0,1,0⟩,⟨0,0,1,1⟩),
   (⟨0,0,1,0⟩,⟨0,1,0,0⟩)]

theorem complete4656 : Complete 25 ⟨19,4,6,5,6⟩ := by
  apply VariableLoss.coverAll _ (L:=masks4656) (by decide +kernel)
  intro x hx
  simp only [masks4656,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @blocked4656_00000000
  · exact @blocked4656_00000001
  · exact @blocked4656_00000002
  · exact @blocked4656_00000003
  · exact @blocked4656_00000004
  · exact @blocked4656_00000005
  · exact @blocked4656_00000010
  · exact @blocked4656_00000011
  · exact @blocked4656_00000012
  · exact @blocked4656_00000013
  · exact @blocked4656_00000020
  · exact @blocked4656_00000021
  · exact @blocked4656_00000100
  · exact @blocked4656_00000101
  · exact @blocked4656_00000102
  · exact @blocked4656_00000110
  · exact @blocked4656_00001000
  · exact @blocked4656_00001001
  · exact @blocked4656_00010001
  · exact @blocked4656_00010002
  · exact @blocked4656_00010003
  · exact @blocked4656_00010004
  · exact @blocked4656_00010010
  · exact @blocked4656_00010011
  · exact @blocked4656_00010012
  · exact @blocked4656_00010020
  · exact @blocked4656_00010100
  · exact @blocked4656_00010101
  · exact @blocked4656_00011000
  · exact @blocked4656_00020002
  · exact @blocked4656_00020003
  · exact @blocked4656_00020010
  · exact @blocked4656_00020011
  · exact @blocked4656_00020100
  · exact @blocked4656_00030010
  · exact @blocked4656_00100010
  · exact @blocked4656_00100011
  · exact @blocked4656_00100100

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Nineteen
