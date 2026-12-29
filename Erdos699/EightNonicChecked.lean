module

public import Erdos699.EightNonicPart0
public import Erdos699.EightNonicPart1
public import Erdos699.EightNonicPart2
public import Erdos699.EightNonicPart3
public import Erdos699.EightNonicPart4
public import Erdos699.EightNonicPart5
public import Erdos699.EightNonicPart6
public import Erdos699.EightNonicPart7
public import Erdos699.EightNonicPart8
public import Erdos699.EightNonicPart9

/-! # All initial nonic sections -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Nonic
open Wide

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

theorem checked : (rowList 3).all (checkA six seven) = true := by
  have h : rowList 3 =
    [⟨5,2,2,0,0,0,0,0⟩,⟨4,3,2,0,0,0,0,0⟩,⟨3,4,2,0,0,0,0,0⟩,⟨2,5,2,0,0,0,0,0⟩,⟨4,2,3,0,0,0,0,0⟩,⟨3,3,3,0,0,0,0,0⟩,⟨2,4,3,0,0,0,0,0⟩,⟨3,2,4,0,0,0,0,0⟩,⟨2,3,4,0,0,0,0,0⟩,⟨2,2,5,0,0,0,0,0⟩,⟨4,2,2,1,0,0,0,0⟩,⟨3,3,2,1,0,0,0,0⟩,⟨2,4,2,1,0,0,0,0⟩,⟨3,2,3,1,0,0,0,0⟩,⟨2,3,3,1,0,0,0,0⟩,⟨2,2,4,1,0,0,0,0⟩] ++
    [⟨5,2,0,2,0,0,0,0⟩,⟨4,3,0,2,0,0,0,0⟩,⟨3,4,0,2,0,0,0,0⟩,⟨2,5,0,2,0,0,0,0⟩,⟨4,2,1,2,0,0,0,0⟩,⟨3,3,1,2,0,0,0,0⟩,⟨2,4,1,2,0,0,0,0⟩,⟨5,0,2,2,0,0,0,0⟩,⟨4,1,2,2,0,0,0,0⟩] ++
    [⟨3,2,2,2,0,0,0,0⟩] ++
    [⟨2,3,2,2,0,0,0,0⟩] ++
    [⟨1,4,2,2,0,0,0,0⟩,⟨0,5,2,2,0,0,0,0⟩,⟨4,0,3,2,0,0,0,0⟩,⟨3,1,3,2,0,0,0,0⟩] ++
    [⟨2,2,3,2,0,0,0,0⟩] ++
    [⟨1,3,3,2,0,0,0,0⟩,⟨0,4,3,2,0,0,0,0⟩,⟨3,0,4,2,0,0,0,0⟩,⟨2,1,4,2,0,0,0,0⟩,⟨1,2,4,2,0,0,0,0⟩,⟨0,3,4,2,0,0,0,0⟩,⟨2,0,5,2,0,0,0,0⟩,⟨0,2,5,2,0,0,0,0⟩,⟨4,2,0,3,0,0,0,0⟩,⟨3,3,0,3,0,0,0,0⟩,⟨2,4,0,3,0,0,0,0⟩,⟨3,2,1,3,0,0,0,0⟩,⟨2,3,1,3,0,0,0,0⟩,⟨4,0,2,3,0,0,0,0⟩,⟨3,1,2,3,0,0,0,0⟩] ++
    [⟨2,2,2,3,0,0,0,0⟩] ++
    [⟨1,3,2,3,0,0,0,0⟩,⟨0,4,2,3,0,0,0,0⟩,⟨3,0,3,3,0,0,0,0⟩,⟨2,1,3,3,0,0,0,0⟩,⟨1,2,3,3,0,0,0,0⟩,⟨0,3,3,3,0,0,0,0⟩,⟨2,0,4,3,0,0,0,0⟩,⟨0,2,4,3,0,0,0,0⟩,⟨3,2,0,4,0,0,0,0⟩,⟨2,3,0,4,0,0,0,0⟩,⟨2,2,1,4,0,0,0,0⟩,⟨3,0,2,4,0,0,0,0⟩,⟨2,1,2,4,0,0,0,0⟩,⟨1,2,2,4,0,0,0,0⟩,⟨0,3,2,4,0,0,0,0⟩,⟨2,0,3,4,0,0,0,0⟩] ++
    [⟨0,2,3,4,0,0,0,0⟩,⟨2,2,0,5,0,0,0,0⟩,⟨2,0,2,5,0,0,0,0⟩,⟨0,2,2,5,0,0,0,0⟩] := by decide +kernel
  rw [h]
  simp only [List.all_append,
    part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Nonic
