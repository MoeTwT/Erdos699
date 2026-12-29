module

public import Erdos699.EightGeoSignedWide21R6666P0
public import Erdos699.EightGeoSignedWide21R6666P1
public import Erdos699.EightGeoSignedWide21R6666P2
public import Erdos699.EightGeoSignedWide21Hard6666
public import Erdos699.EightGenusLosses

/-!
# Rounding certificates for axis deficits
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full21
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

private def masks6666 : List (Loss × Loss) :=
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

theorem complete6666 : Complete 36 ⟨21,6,6,6,6⟩ := by
  apply cover _ (by decide) (L:=masks6666) (by decide +kernel)
  intro x hx
  simp only [masks6666,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @blocked6666_00000000
  · exact @blocked6666_00000001
  · exact @blocked6666_00000002
  · exact @blocked6666_00000003
  · exact @blocked6666_00000004
  · exact @blocked6666_00000010
  · exact @blocked6666_00000011
  · exact @blocked6666_00000012
  · exact @blocked6666_00000020
  · exact @blocked6666_00000100
  · exact @blocked6666_00000101
  · exact @blocked6666_00001000
  · exact @blocked6666_00010001
  · exact @blocked6666_00010002
  · exact @blocked6666_00010003
  · exact @blocked6666_00010010
  · exact @blocked6666_00010011
  · exact @blocked6666_00010100
  · exact @blocked6666_00020002
  · exact @blocked6666_00020010
  · exact @blocked6666_00100010

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full21
