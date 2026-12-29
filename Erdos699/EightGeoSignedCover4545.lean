module

public import Erdos699.EightGeoSignedLosses
public import Erdos699.EightGeoSignedD16R4545P0
public import Erdos699.EightGeoSignedD16R4545P1
public import Erdos699.EightGeoSignedD16R4545P2
public import Erdos699.EightGeoSignedD16R4545P3
public import Erdos699.EightGeoSignedD16R4545P4

/-! # The complete list of axis deficits for orders 4545 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Sixteen
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

private def masks4545 : List (Loss × Loss) :=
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

theorem complete4545 : Complete ⟨16,4,5,4,5⟩ := by
  apply cover _ (by decide) (L:=masks4545) (by decide +kernel)
  intro x hx
  simp only [masks4545,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @blocked4545_00000000
  · exact @blocked4545_00000001
  · exact @blocked4545_00000002
  · exact @blocked4545_00000003
  · exact @blocked4545_00000004
  · exact @blocked4545_00000005
  · exact @blocked4545_00000010
  · exact @blocked4545_00000011
  · exact @blocked4545_00000012
  · exact @blocked4545_00000013
  · exact @blocked4545_00000020
  · exact @blocked4545_00000021
  · exact @blocked4545_00000100
  · exact @blocked4545_00000101
  · exact @blocked4545_00000102
  · exact @blocked4545_00000110
  · exact @blocked4545_00001000
  · exact @blocked4545_00001001
  · exact @blocked4545_00010001
  · exact @blocked4545_00010002
  · exact @blocked4545_00010003
  · exact @blocked4545_00010004
  · exact @blocked4545_00010010
  · exact @blocked4545_00010011
  · exact @blocked4545_00010012
  · exact @blocked4545_00010020
  · exact @blocked4545_00010100
  · exact @blocked4545_00010101
  · exact @blocked4545_00011000
  · exact @blocked4545_00020002
  · exact @blocked4545_00020003
  · exact @blocked4545_00020010
  · exact @blocked4545_00020011
  · exact @blocked4545_00020100
  · exact @blocked4545_00030010
  · exact @blocked4545_00100010
  · exact @blocked4545_00100011
  · exact @blocked4545_00100100

end Erdos699.Peaks.Eight.Quint.Geo.Sixteen
