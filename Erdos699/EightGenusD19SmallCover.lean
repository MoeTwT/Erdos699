module

public import Erdos699.EightGenusRadix
public import Erdos699.EightGenusVariableLoss
public import Erdos699.EightGenusD19SmallP0

/-! # Degree nineteen with at most twenty-five marks -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Nineteen
set_option Elab.async false
set_option maxHeartbeats 65000000
set_option maxRecDepth 40000

private def masks5656 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,1⟩)]

theorem complete5656 : Complete 25 ⟨19,5,6,5,6⟩ := by
  apply VariableLoss.coverAll _ (L:=masks5656) (by decide +kernel)
  intro x hx
  simp only [masks5656,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact @blocked5656_00000000
  · exact @blocked5656_00000001

private def masks5746 : List (Loss × Loss) :=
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

theorem complete5746 : Complete 25 ⟨19,5,7,4,6⟩ := by
  apply VariableLoss.coverAll _ (L:=masks5746) (by decide +kernel)
  intro x hx
  simp only [masks5746,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @blocked5746_00000000
  · exact @blocked5746_00000001
  · exact @blocked5746_00000002
  · exact @blocked5746_00000003
  · exact @blocked5746_00000010
  · exact @blocked5746_00000011
  · exact @blocked5746_00000100
  · exact @blocked5746_00010001
  · exact @blocked5746_00010002
  · exact @blocked5746_00010010

private def masks6565 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,1⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,1⟩)]

theorem complete6565 : Complete 25 ⟨19,6,5,6,5⟩ := by
  apply VariableLoss.coverAll _ (L:=masks6565) (by decide +kernel)
  intro x hx
  simp only [masks6565,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact @blocked6565_00000000
  · exact @blocked6565_00000001
  · exact @blocked6565_00000002
  · exact @blocked6565_00000010
  · exact @blocked6565_00010001

private def masks6737 : List (Loss × Loss) :=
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

theorem complete6737 : Complete 25 ⟨19,6,7,3,7⟩ := by
  apply VariableLoss.coverAll _ (L:=masks6737) (by decide +kernel)
  intro x hx
  simp only [masks6737,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @blocked6737_00000000
  · exact @blocked6737_00000001
  · exact @blocked6737_00000002
  · exact @blocked6737_00000003
  · exact @blocked6737_00000010
  · exact @blocked6737_00000011
  · exact @blocked6737_00000100
  · exact @blocked6737_00010001
  · exact @blocked6737_00010002
  · exact @blocked6737_00010010

private def masks7655 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩)]

theorem complete7655 : Complete 25 ⟨19,7,6,5,5⟩ := by
  apply VariableLoss.coverAll _ (L:=masks7655) (by decide +kernel)
  intro x hx
  simp only [masks7655,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact @blocked7655_00000000

private def masks6655 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,1⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,3⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,4⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,2⟩),
   (⟨0,0,0,0⟩,⟨0,0,2,0⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,1⟩),
   (⟨0,0,0,0⟩,⟨1,0,0,0⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,1⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,3⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,1⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,2⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,2⟩,⟨0,0,1,0⟩),
   (⟨0,0,1,0⟩,⟨0,0,1,0⟩)]

theorem complete6655 : Complete 25 ⟨19,6,6,5,5⟩ := by
  apply VariableLoss.coverAll _ (L:=masks6655) (by decide +kernel)
  intro x hx
  simp only [masks6655,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @blocked6655_00000000
  · exact @blocked6655_00000001
  · exact @blocked6655_00000002
  · exact @blocked6655_00000003
  · exact @blocked6655_00000004
  · exact @blocked6655_00000010
  · exact @blocked6655_00000011
  · exact @blocked6655_00000012
  · exact @blocked6655_00000020
  · exact @blocked6655_00000100
  · exact @blocked6655_00000101
  · exact @blocked6655_00001000
  · exact @blocked6655_00010001
  · exact @blocked6655_00010002
  · exact @blocked6655_00010003
  · exact @blocked6655_00010010
  · exact @blocked6655_00010011
  · exact @blocked6655_00010100
  · exact @blocked6655_00020002
  · exact @blocked6655_00020010
  · exact @blocked6655_00100010

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Nineteen
