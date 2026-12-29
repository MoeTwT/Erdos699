module

public import Erdos699.EightGenusLosses
public import Erdos699.EightGeoSignedWide18R4556P0
public import Erdos699.EightGeoSignedWide18R4556P1
public import Erdos699.EightGeoSignedWide18R4556P2
public import Erdos699.EightGeoSignedWide18R4556P3
public import Erdos699.EightGeoSignedWide18R4556P4
public import Erdos699.EightGeoSignedWide18R4556P5
public import Erdos699.EightGeoSignedWide18R4556P6

/-! # The complete list of axis deficits for orders 4556 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full18
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

private def masks4556 : List (Loss × Loss) :=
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

theorem complete4556 : Complete 36 ⟨18,4,5,5,6⟩ := by
  apply cover _ (by decide) (L:=masks4556) (by decide +kernel)
  intro x hx
  simp only [masks4556,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @blocked4556_00000000
  · exact @blocked4556_00000001
  · exact @blocked4556_00000002
  · exact @blocked4556_00000003
  · exact @blocked4556_00000004
  · exact @blocked4556_00000005
  · exact @blocked4556_00000010
  · exact @blocked4556_00000011
  · exact @blocked4556_00000012
  · exact @blocked4556_00000013
  · exact @blocked4556_00000020
  · exact @blocked4556_00000021
  · exact @blocked4556_00000100
  · exact @blocked4556_00000101
  · exact @blocked4556_00000102
  · exact @blocked4556_00000110
  · exact @blocked4556_00001000
  · exact @blocked4556_00001001
  · exact @blocked4556_00010001
  · exact @blocked4556_00010002
  · exact @blocked4556_00010003
  · exact @blocked4556_00010004
  · exact @blocked4556_00010010
  · exact @blocked4556_00010011
  · exact @blocked4556_00010012
  · exact @blocked4556_00010020
  · exact @blocked4556_00010100
  · exact @blocked4556_00010101
  · exact @blocked4556_00011000
  · exact @blocked4556_00020002
  · exact @blocked4556_00020003
  · exact @blocked4556_00020010
  · exact @blocked4556_00020011
  · exact @blocked4556_00020100
  · exact @blocked4556_00030010
  · exact @blocked4556_00100010
  · exact @blocked4556_00100011
  · exact @blocked4556_00100100

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full18
