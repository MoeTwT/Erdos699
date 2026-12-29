module

public import Erdos699.EightGeoSignedLosses
public import Erdos699.EightGeoSignedD16R5454P0
public import Erdos699.EightGeoSignedD16R5454P1
public import Erdos699.EightGeoSignedD16R5454P2
public import Erdos699.EightGeoSignedD16R5454P3
public import Erdos699.EightGeoSignedD16R5454P4
public import Erdos699.EightGeoSignedD16R5454P5
public import Erdos699.EightGeoSignedD16R5454P6
public import Erdos699.EightGeoSignedD16R5454P7
public import Erdos699.EightGeoSignedD16R5454P8
public import Erdos699.EightGeoSignedD16R5454P9
public import Erdos699.EightGeoSignedD16R5454P10
public import Erdos699.EightGeoSignedD16R5454P11
public import Erdos699.EightGeoSignedD16R5454P12
public import Erdos699.EightGeoSignedD16R5454P13
public import Erdos699.EightGeoSignedD16R5454P14

/-! # The complete list of axis deficits for orders 5454 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Sixteen
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

private def masks5454 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,1⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,3⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,4⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,5⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,6⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,2⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,3⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,4⟩),
   (⟨0,0,0,0⟩,⟨0,0,2,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,2,1⟩),
   (⟨0,0,0,0⟩,⟨0,0,2,2⟩),
   (⟨0,0,0,0⟩,⟨0,0,3,0⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,1⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,2⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,3⟩),
   (⟨0,0,0,0⟩,⟨0,1,1,0⟩),
   (⟨0,0,0,0⟩,⟨0,1,1,1⟩),
   (⟨0,0,0,0⟩,⟨0,2,0,0⟩),
   (⟨0,0,0,0⟩,⟨1,0,0,0⟩),
   (⟨0,0,0,0⟩,⟨1,0,0,1⟩),
   (⟨0,0,0,0⟩,⟨1,0,0,2⟩),
   (⟨0,0,0,0⟩,⟨1,0,1,0⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,1⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,3⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,4⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,5⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,2⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,3⟩),
   (⟨0,0,0,1⟩,⟨0,0,2,0⟩),
   (⟨0,0,0,1⟩,⟨0,0,2,1⟩),
   (⟨0,0,0,1⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,1⟩,⟨0,1,0,1⟩),
   (⟨0,0,0,1⟩,⟨0,1,0,2⟩),
   (⟨0,0,0,1⟩,⟨0,1,1,0⟩),
   (⟨0,0,0,1⟩,⟨1,0,0,0⟩),
   (⟨0,0,0,1⟩,⟨1,0,0,1⟩),
   (⟨0,0,0,2⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,2⟩,⟨0,0,0,3⟩),
   (⟨0,0,0,2⟩,⟨0,0,0,4⟩),
   (⟨0,0,0,2⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,2⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,2⟩,⟨0,0,1,2⟩),
   (⟨0,0,0,2⟩,⟨0,0,2,0⟩),
   (⟨0,0,0,2⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,2⟩,⟨0,1,0,1⟩),
   (⟨0,0,0,2⟩,⟨1,0,0,0⟩),
   (⟨0,0,0,3⟩,⟨0,0,0,3⟩),
   (⟨0,0,0,3⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,3⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,3⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,4⟩,⟨0,0,1,0⟩),
   (⟨0,0,1,0⟩,⟨0,0,1,0⟩),
   (⟨0,0,1,0⟩,⟨0,0,1,1⟩),
   (⟨0,0,1,0⟩,⟨0,0,1,2⟩),
   (⟨0,0,1,0⟩,⟨0,0,2,0⟩),
   (⟨0,0,1,0⟩,⟨0,1,0,0⟩),
   (⟨0,0,1,0⟩,⟨0,1,0,1⟩),
   (⟨0,0,1,0⟩,⟨1,0,0,0⟩),
   (⟨0,0,1,1⟩,⟨0,0,1,1⟩),
   (⟨0,0,1,1⟩,⟨0,1,0,0⟩),
   (⟨0,1,0,0⟩,⟨0,1,0,0⟩)]

theorem complete5454 : Complete ⟨16,5,4,5,4⟩ := by
  apply cover _ (by decide) (L:=masks5454) (by decide +kernel)
  intro x hx
  simp only [masks5454,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @blocked5454_00000000
  · exact @blocked5454_00000001
  · exact @blocked5454_00000002
  · exact @blocked5454_00000003
  · exact @blocked5454_00000004
  · exact @blocked5454_00000005
  · exact @blocked5454_00000006
  · exact @blocked5454_00000010
  · exact @blocked5454_00000011
  · exact @blocked5454_00000012
  · exact @blocked5454_00000013
  · exact @blocked5454_00000014
  · exact @blocked5454_00000020
  · exact @blocked5454_00000021
  · exact @blocked5454_00000022
  · exact @blocked5454_00000030
  · exact @blocked5454_00000100
  · exact @blocked5454_00000101
  · exact @blocked5454_00000102
  · exact @blocked5454_00000103
  · exact @blocked5454_00000110
  · exact @blocked5454_00000111
  · exact @blocked5454_00000200
  · exact @blocked5454_00001000
  · exact @blocked5454_00001001
  · exact @blocked5454_00001002
  · exact @blocked5454_00001010
  · exact @blocked5454_00010001
  · exact @blocked5454_00010002
  · exact @blocked5454_00010003
  · exact @blocked5454_00010004
  · exact @blocked5454_00010005
  · exact @blocked5454_00010010
  · exact @blocked5454_00010011
  · exact @blocked5454_00010012
  · exact @blocked5454_00010013
  · exact @blocked5454_00010020
  · exact @blocked5454_00010021
  · exact @blocked5454_00010100
  · exact @blocked5454_00010101
  · exact @blocked5454_00010102
  · exact @blocked5454_00010110
  · exact @blocked5454_00011000
  · exact @blocked5454_00011001
  · exact @blocked5454_00020002
  · exact @blocked5454_00020003
  · exact @blocked5454_00020004
  · exact @blocked5454_00020010
  · exact @blocked5454_00020011
  · exact @blocked5454_00020012
  · exact @blocked5454_00020020
  · exact @blocked5454_00020100
  · exact @blocked5454_00020101
  · exact @blocked5454_00021000
  · exact @blocked5454_00030003
  · exact @blocked5454_00030010
  · exact @blocked5454_00030011
  · exact @blocked5454_00030100
  · exact @blocked5454_00040010
  · exact @blocked5454_00100010
  · exact @blocked5454_00100011
  · exact @blocked5454_00100012
  · exact @blocked5454_00100020
  · exact @blocked5454_00100100
  · exact @blocked5454_00100101
  · exact @blocked5454_00101000
  · exact @blocked5454_00110011
  · exact @blocked5454_00110100
  · exact @blocked5454_01000100

end Erdos699.Peaks.Eight.Quint.Geo.Sixteen
