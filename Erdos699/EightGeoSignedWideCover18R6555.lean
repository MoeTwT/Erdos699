module

public import Erdos699.EightGenusLosses
public import Erdos699.EightGeoSignedWide18R6555P0
public import Erdos699.EightGeoSignedWide18R6555P1
public import Erdos699.EightGeoSignedWide18R6555P2
public import Erdos699.EightGeoSignedWide18R6555P3

/-! # The complete list of axis deficits for orders 6555 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full18
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

private def masks6555 : List (Loss × Loss) :=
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

theorem complete6555 : Complete 36 ⟨18,6,5,5,5⟩ := by
  apply cover _ (by decide) (L:=masks6555) (by decide +kernel)
  intro x hx
  simp only [masks6555,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @blocked6555_00000000
  · exact @blocked6555_00000001
  · exact @blocked6555_00000002
  · exact @blocked6555_00000003
  · exact @blocked6555_00000004
  · exact @blocked6555_00000010
  · exact @blocked6555_00000011
  · exact @blocked6555_00000012
  · exact @blocked6555_00000020
  · exact @blocked6555_00000100
  · exact @blocked6555_00000101
  · exact @blocked6555_00001000
  · exact @blocked6555_00010001
  · exact @blocked6555_00010002
  · exact @blocked6555_00010003
  · exact @blocked6555_00010010
  · exact @blocked6555_00010011
  · exact @blocked6555_00010100
  · exact @blocked6555_00020002
  · exact @blocked6555_00020010
  · exact @blocked6555_00100010

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full18
