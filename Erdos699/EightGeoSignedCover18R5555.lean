module

public import Erdos699.EightGeoSignedMasks18
public import Erdos699.EightGeoSignedD18R5555P0
public import Erdos699.EightGeoSignedD18R5555P1
public import Erdos699.EightGeoSignedD18R5555P2
public import Erdos699.EightGeoSignedD18R5555P3
public import Erdos699.EightGeoSignedD18R5555P4
public import Erdos699.EightGeoSignedD18R5555P5
public import Erdos699.EightGeoSignedD18R5555P6
public import Erdos699.EightGeoSignedD18R5555P7
public import Erdos699.EightGeoSignedD18R5555P8
public import Erdos699.EightGeoSignedD18R5555P9
public import Erdos699.EightGeoSignedD18R5555P10
public import Erdos699.EightGeoSignedD18R5555P11
public import Erdos699.EightGeoSignedD18R5555P12
public import Erdos699.EightGeoSignedD18R5555P13
public import Erdos699.EightGeoSignedD18R5555P14
public import Erdos699.EightGeoSignedD18R5555P15
public import Erdos699.EightGeoSignedD18R5555P16
public import Erdos699.EightGeoSignedD18R5555P17

/-! # The complete list of axis deficits for orders 5555 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Eighteen
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 45000

private def masks5555 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,1⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,3⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,4⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,5⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,6⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,7⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,8⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,2⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,3⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,4⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,5⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,6⟩),
   (⟨0,0,0,0⟩,⟨0,0,2,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,2,1⟩),
   (⟨0,0,0,0⟩,⟨0,0,2,2⟩),
   (⟨0,0,0,0⟩,⟨0,0,2,3⟩),
   (⟨0,0,0,0⟩,⟨0,0,2,4⟩),
   (⟨0,0,0,0⟩,⟨0,0,3,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,3,1⟩),
   (⟨0,0,0,0⟩,⟨0,0,3,2⟩),
   (⟨0,0,0,0⟩,⟨0,0,4,0⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,1⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,2⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,3⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,4⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,5⟩),
   (⟨0,0,0,0⟩,⟨0,1,1,0⟩),
   (⟨0,0,0,0⟩,⟨0,1,1,1⟩),
   (⟨0,0,0,0⟩,⟨0,1,1,2⟩),
   (⟨0,0,0,0⟩,⟨0,1,1,3⟩),
   (⟨0,0,0,0⟩,⟨0,1,2,0⟩),
   (⟨0,0,0,0⟩,⟨0,1,2,1⟩),
   (⟨0,0,0,0⟩,⟨0,2,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,2,0,1⟩),
   (⟨0,0,0,0⟩,⟨0,2,0,2⟩),
   (⟨0,0,0,0⟩,⟨0,2,1,0⟩),
   (⟨0,0,0,0⟩,⟨1,0,0,0⟩),
   (⟨0,0,0,0⟩,⟨1,0,0,1⟩),
   (⟨0,0,0,0⟩,⟨1,0,0,2⟩),
   (⟨0,0,0,0⟩,⟨1,0,0,3⟩),
   (⟨0,0,0,0⟩,⟨1,0,0,4⟩),
   (⟨0,0,0,0⟩,⟨1,0,1,0⟩),
   (⟨0,0,0,0⟩,⟨1,0,1,1⟩),
   (⟨0,0,0,0⟩,⟨1,0,1,2⟩),
   (⟨0,0,0,0⟩,⟨1,0,2,0⟩),
   (⟨0,0,0,0⟩,⟨1,1,0,0⟩),
   (⟨0,0,0,0⟩,⟨1,1,0,1⟩),
   (⟨0,0,0,0⟩,⟨2,0,0,0⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,1⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,3⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,4⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,5⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,6⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,7⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,2⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,3⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,4⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,5⟩),
   (⟨0,0,0,1⟩,⟨0,0,2,0⟩),
   (⟨0,0,0,1⟩,⟨0,0,2,1⟩),
   (⟨0,0,0,1⟩,⟨0,0,2,2⟩),
   (⟨0,0,0,1⟩,⟨0,0,2,3⟩),
   (⟨0,0,0,1⟩,⟨0,0,3,0⟩),
   (⟨0,0,0,1⟩,⟨0,0,3,1⟩),
   (⟨0,0,0,1⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,1⟩,⟨0,1,0,1⟩),
   (⟨0,0,0,1⟩,⟨0,1,0,2⟩),
   (⟨0,0,0,1⟩,⟨0,1,0,3⟩),
   (⟨0,0,0,1⟩,⟨0,1,0,4⟩),
   (⟨0,0,0,1⟩,⟨0,1,1,0⟩),
   (⟨0,0,0,1⟩,⟨0,1,1,1⟩),
   (⟨0,0,0,1⟩,⟨0,1,1,2⟩),
   (⟨0,0,0,1⟩,⟨0,1,2,0⟩),
   (⟨0,0,0,1⟩,⟨0,2,0,0⟩),
   (⟨0,0,0,1⟩,⟨0,2,0,1⟩),
   (⟨0,0,0,1⟩,⟨1,0,0,0⟩),
   (⟨0,0,0,1⟩,⟨1,0,0,1⟩),
   (⟨0,0,0,1⟩,⟨1,0,0,2⟩),
   (⟨0,0,0,1⟩,⟨1,0,0,3⟩),
   (⟨0,0,0,1⟩,⟨1,0,1,0⟩),
   (⟨0,0,0,1⟩,⟨1,0,1,1⟩),
   (⟨0,0,0,1⟩,⟨1,1,0,0⟩),
   (⟨0,0,0,2⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,2⟩,⟨0,0,0,3⟩),
   (⟨0,0,0,2⟩,⟨0,0,0,4⟩),
   (⟨0,0,0,2⟩,⟨0,0,0,5⟩),
   (⟨0,0,0,2⟩,⟨0,0,0,6⟩),
   (⟨0,0,0,2⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,2⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,2⟩,⟨0,0,1,2⟩),
   (⟨0,0,0,2⟩,⟨0,0,1,3⟩),
   (⟨0,0,0,2⟩,⟨0,0,1,4⟩),
   (⟨0,0,0,2⟩,⟨0,0,2,0⟩),
   (⟨0,0,0,2⟩,⟨0,0,2,1⟩),
   (⟨0,0,0,2⟩,⟨0,0,2,2⟩),
   (⟨0,0,0,2⟩,⟨0,0,3,0⟩),
   (⟨0,0,0,2⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,2⟩,⟨0,1,0,1⟩),
   (⟨0,0,0,2⟩,⟨0,1,0,2⟩),
   (⟨0,0,0,2⟩,⟨0,1,0,3⟩),
   (⟨0,0,0,2⟩,⟨0,1,1,0⟩),
   (⟨0,0,0,2⟩,⟨0,1,1,1⟩),
   (⟨0,0,0,2⟩,⟨0,2,0,0⟩),
   (⟨0,0,0,2⟩,⟨1,0,0,0⟩),
   (⟨0,0,0,2⟩,⟨1,0,0,1⟩),
   (⟨0,0,0,2⟩,⟨1,0,0,2⟩),
   (⟨0,0,0,2⟩,⟨1,0,1,0⟩),
   (⟨0,0,0,3⟩,⟨0,0,0,3⟩),
   (⟨0,0,0,3⟩,⟨0,0,0,4⟩),
   (⟨0,0,0,3⟩,⟨0,0,0,5⟩),
   (⟨0,0,0,3⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,3⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,3⟩,⟨0,0,1,2⟩),
   (⟨0,0,0,3⟩,⟨0,0,1,3⟩),
   (⟨0,0,0,3⟩,⟨0,0,2,0⟩),
   (⟨0,0,0,3⟩,⟨0,0,2,1⟩),
   (⟨0,0,0,3⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,3⟩,⟨0,1,0,1⟩),
   (⟨0,0,0,3⟩,⟨0,1,0,2⟩),
   (⟨0,0,0,3⟩,⟨0,1,1,0⟩),
   (⟨0,0,0,3⟩,⟨1,0,0,0⟩),
   (⟨0,0,0,3⟩,⟨1,0,0,1⟩),
   (⟨0,0,0,4⟩,⟨0,0,0,4⟩),
   (⟨0,0,0,4⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,4⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,4⟩,⟨0,0,1,2⟩),
   (⟨0,0,0,4⟩,⟨0,0,2,0⟩),
   (⟨0,0,0,4⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,4⟩,⟨0,1,0,1⟩),
   (⟨0,0,0,4⟩,⟨1,0,0,0⟩),
   (⟨0,0,0,5⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,5⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,5⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,6⟩,⟨0,0,1,0⟩),
   (⟨0,0,1,0⟩,⟨0,0,1,0⟩),
   (⟨0,0,1,0⟩,⟨0,0,1,1⟩),
   (⟨0,0,1,0⟩,⟨0,0,1,2⟩),
   (⟨0,0,1,0⟩,⟨0,0,1,3⟩),
   (⟨0,0,1,0⟩,⟨0,0,1,4⟩),
   (⟨0,0,1,0⟩,⟨0,0,2,0⟩),
   (⟨0,0,1,0⟩,⟨0,0,2,1⟩),
   (⟨0,0,1,0⟩,⟨0,0,2,2⟩),
   (⟨0,0,1,0⟩,⟨0,0,3,0⟩),
   (⟨0,0,1,0⟩,⟨0,1,0,0⟩),
   (⟨0,0,1,0⟩,⟨0,1,0,1⟩),
   (⟨0,0,1,0⟩,⟨0,1,0,2⟩),
   (⟨0,0,1,0⟩,⟨0,1,0,3⟩),
   (⟨0,0,1,0⟩,⟨0,1,1,0⟩),
   (⟨0,0,1,0⟩,⟨0,1,1,1⟩),
   (⟨0,0,1,0⟩,⟨0,2,0,0⟩),
   (⟨0,0,1,0⟩,⟨1,0,0,0⟩),
   (⟨0,0,1,0⟩,⟨1,0,0,1⟩),
   (⟨0,0,1,0⟩,⟨1,0,0,2⟩),
   (⟨0,0,1,0⟩,⟨1,0,1,0⟩),
   (⟨0,0,1,1⟩,⟨0,0,1,1⟩),
   (⟨0,0,1,1⟩,⟨0,0,1,2⟩),
   (⟨0,0,1,1⟩,⟨0,0,1,3⟩),
   (⟨0,0,1,1⟩,⟨0,0,2,0⟩),
   (⟨0,0,1,1⟩,⟨0,0,2,1⟩),
   (⟨0,0,1,1⟩,⟨0,1,0,0⟩),
   (⟨0,0,1,1⟩,⟨0,1,0,1⟩),
   (⟨0,0,1,1⟩,⟨0,1,0,2⟩),
   (⟨0,0,1,1⟩,⟨0,1,1,0⟩),
   (⟨0,0,1,1⟩,⟨1,0,0,0⟩),
   (⟨0,0,1,1⟩,⟨1,0,0,1⟩),
   (⟨0,0,1,2⟩,⟨0,0,1,2⟩),
   (⟨0,0,1,2⟩,⟨0,0,2,0⟩),
   (⟨0,0,1,2⟩,⟨0,1,0,0⟩),
   (⟨0,0,1,2⟩,⟨0,1,0,1⟩),
   (⟨0,0,1,2⟩,⟨1,0,0,0⟩),
   (⟨0,0,1,3⟩,⟨0,1,0,0⟩),
   (⟨0,0,2,0⟩,⟨0,0,2,0⟩),
   (⟨0,0,2,0⟩,⟨0,1,0,0⟩),
   (⟨0,0,2,0⟩,⟨0,1,0,1⟩),
   (⟨0,0,2,0⟩,⟨1,0,0,0⟩),
   (⟨0,0,2,1⟩,⟨0,1,0,0⟩),
   (⟨0,1,0,0⟩,⟨0,1,0,0⟩),
   (⟨0,1,0,0⟩,⟨0,1,0,1⟩),
   (⟨0,1,0,0⟩,⟨0,1,0,2⟩),
   (⟨0,1,0,0⟩,⟨0,1,1,0⟩),
   (⟨0,1,0,0⟩,⟨1,0,0,0⟩),
   (⟨0,1,0,0⟩,⟨1,0,0,1⟩),
   (⟨0,1,0,1⟩,⟨0,1,0,1⟩),
   (⟨0,1,0,1⟩,⟨1,0,0,0⟩),
   (⟨1,0,0,0⟩,⟨1,0,0,0⟩)]

theorem complete5555 : Complete 25 ⟨18,5,5,5,5⟩ := by
  apply cover73 _ (by decide) (L:=masks5555) (by decide +kernel)
  intro x hx
  simp only [masks5555,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @blocked5555_00000000
  · exact @blocked5555_00000001
  · exact @blocked5555_00000002
  · exact @blocked5555_00000003
  · exact @blocked5555_00000004
  · exact @blocked5555_00000005
  · exact @blocked5555_00000006
  · exact @blocked5555_00000007
  · exact @blocked5555_00000008
  · exact @blocked5555_00000010
  · exact @blocked5555_00000011
  · exact @blocked5555_00000012
  · exact @blocked5555_00000013
  · exact @blocked5555_00000014
  · exact @blocked5555_00000015
  · exact @blocked5555_00000016
  · exact @blocked5555_00000020
  · exact @blocked5555_00000021
  · exact @blocked5555_00000022
  · exact @blocked5555_00000023
  · exact @blocked5555_00000024
  · exact @blocked5555_00000030
  · exact @blocked5555_00000031
  · exact @blocked5555_00000032
  · exact @blocked5555_00000040
  · exact @blocked5555_00000100
  · exact @blocked5555_00000101
  · exact @blocked5555_00000102
  · exact @blocked5555_00000103
  · exact @blocked5555_00000104
  · exact @blocked5555_00000105
  · exact @blocked5555_00000110
  · exact @blocked5555_00000111
  · exact @blocked5555_00000112
  · exact @blocked5555_00000113
  · exact @blocked5555_00000120
  · exact @blocked5555_00000121
  · exact @blocked5555_00000200
  · exact @blocked5555_00000201
  · exact @blocked5555_00000202
  · exact @blocked5555_00000210
  · exact @blocked5555_00001000
  · exact @blocked5555_00001001
  · exact @blocked5555_00001002
  · exact @blocked5555_00001003
  · exact @blocked5555_00001004
  · exact @blocked5555_00001010
  · exact @blocked5555_00001011
  · exact @blocked5555_00001012
  · exact @blocked5555_00001020
  · exact @blocked5555_00001100
  · exact @blocked5555_00001101
  · exact @blocked5555_00002000
  · exact @blocked5555_00010001
  · exact @blocked5555_00010002
  · exact @blocked5555_00010003
  · exact @blocked5555_00010004
  · exact @blocked5555_00010005
  · exact @blocked5555_00010006
  · exact @blocked5555_00010007
  · exact @blocked5555_00010010
  · exact @blocked5555_00010011
  · exact @blocked5555_00010012
  · exact @blocked5555_00010013
  · exact @blocked5555_00010014
  · exact @blocked5555_00010015
  · exact @blocked5555_00010020
  · exact @blocked5555_00010021
  · exact @blocked5555_00010022
  · exact @blocked5555_00010023
  · exact @blocked5555_00010030
  · exact @blocked5555_00010031
  · exact @blocked5555_00010100
  · exact @blocked5555_00010101
  · exact @blocked5555_00010102
  · exact @blocked5555_00010103
  · exact @blocked5555_00010104
  · exact @blocked5555_00010110
  · exact @blocked5555_00010111
  · exact @blocked5555_00010112
  · exact @blocked5555_00010120
  · exact @blocked5555_00010200
  · exact @blocked5555_00010201
  · exact @blocked5555_00011000
  · exact @blocked5555_00011001
  · exact @blocked5555_00011002
  · exact @blocked5555_00011003
  · exact @blocked5555_00011010
  · exact @blocked5555_00011011
  · exact @blocked5555_00011100
  · exact @blocked5555_00020002
  · exact @blocked5555_00020003
  · exact @blocked5555_00020004
  · exact @blocked5555_00020005
  · exact @blocked5555_00020006
  · exact @blocked5555_00020010
  · exact @blocked5555_00020011
  · exact @blocked5555_00020012
  · exact @blocked5555_00020013
  · exact @blocked5555_00020014
  · exact @blocked5555_00020020
  · exact @blocked5555_00020021
  · exact @blocked5555_00020022
  · exact @blocked5555_00020030
  · exact @blocked5555_00020100
  · exact @blocked5555_00020101
  · exact @blocked5555_00020102
  · exact @blocked5555_00020103
  · exact @blocked5555_00020110
  · exact @blocked5555_00020111
  · exact @blocked5555_00020200
  · exact @blocked5555_00021000
  · exact @blocked5555_00021001
  · exact @blocked5555_00021002
  · exact @blocked5555_00021010
  · exact @blocked5555_00030003
  · exact @blocked5555_00030004
  · exact @blocked5555_00030005
  · exact @blocked5555_00030010
  · exact @blocked5555_00030011
  · exact @blocked5555_00030012
  · exact @blocked5555_00030013
  · exact @blocked5555_00030020
  · exact @blocked5555_00030021
  · exact @blocked5555_00030100
  · exact @blocked5555_00030101
  · exact @blocked5555_00030102
  · exact @blocked5555_00030110
  · exact @blocked5555_00031000
  · exact @blocked5555_00031001
  · exact @blocked5555_00040004
  · exact @blocked5555_00040010
  · exact @blocked5555_00040011
  · exact @blocked5555_00040012
  · exact @blocked5555_00040020
  · exact @blocked5555_00040100
  · exact @blocked5555_00040101
  · exact @blocked5555_00041000
  · exact @blocked5555_00050010
  · exact @blocked5555_00050011
  · exact @blocked5555_00050100
  · exact @blocked5555_00060010
  · exact @blocked5555_00100010
  · exact @blocked5555_00100011
  · exact @blocked5555_00100012
  · exact @blocked5555_00100013
  · exact @blocked5555_00100014
  · exact @blocked5555_00100020
  · exact @blocked5555_00100021
  · exact @blocked5555_00100022
  · exact @blocked5555_00100030
  · exact @blocked5555_00100100
  · exact @blocked5555_00100101
  · exact @blocked5555_00100102
  · exact @blocked5555_00100103
  · exact @blocked5555_00100110
  · exact @blocked5555_00100111
  · exact @blocked5555_00100200
  · exact @blocked5555_00101000
  · exact @blocked5555_00101001
  · exact @blocked5555_00101002
  · exact @blocked5555_00101010
  · exact @blocked5555_00110011
  · exact @blocked5555_00110012
  · exact @blocked5555_00110013
  · exact @blocked5555_00110020
  · exact @blocked5555_00110021
  · exact @blocked5555_00110100
  · exact @blocked5555_00110101
  · exact @blocked5555_00110102
  · exact @blocked5555_00110110
  · exact @blocked5555_00111000
  · exact @blocked5555_00111001
  · exact @blocked5555_00120012
  · exact @blocked5555_00120020
  · exact @blocked5555_00120100
  · exact @blocked5555_00120101
  · exact @blocked5555_00121000
  · exact @blocked5555_00130100
  · exact @blocked5555_00200020
  · exact @blocked5555_00200100
  · exact @blocked5555_00200101
  · exact @blocked5555_00201000
  · exact @blocked5555_00210100
  · exact @blocked5555_01000100
  · exact @blocked5555_01000101
  · exact @blocked5555_01000102
  · exact @blocked5555_01000110
  · exact @blocked5555_01001000
  · exact @blocked5555_01001001
  · exact @blocked5555_01010101
  · exact @blocked5555_01011000
  · exact @blocked5555_10001000

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Eighteen
