module

public import Erdos699.EightDoubleMirror
public import Erdos699.EightWideTest6Part00
public import Erdos699.EightWideTest6Part01
public import Erdos699.EightWideTest6Part02
public import Erdos699.EightWideTest6Part03
public import Erdos699.EightWideTest6Part04
public import Erdos699.EightWideTest6Part05
public import Erdos699.EightWideTest6Part06
public import Erdos699.EightWideTest6Part07
public import Erdos699.EightWideTest6Part08
public import Erdos699.EightWideTest6Part09
public import Erdos699.EightWideTest6Part10
public import Erdos699.EightWideTest6Part11
public import Erdos699.EightWideTest6Part12
public import Erdos699.EightWideTest6Part13
public import Erdos699.EightWideTest6Part14
public import Erdos699.EightWideTest6Part15
public import Erdos699.EightWideTest6Part16
public import Erdos699.EightWideTest6Part17
public import Erdos699.EightWideTest6Part18
public import Erdos699.EightWideTest6Part19
public import Erdos699.EightWideTest6Part20

/-! # Exhaustion of all oriented sections in degree 6 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

theorem checked6 : ((freeRows 3 6).filter front).all
    (scanOne sixth6 seventh6 6 (fastOccupied 6)) = true := by
  have h : (freeRows 3 6).filter front =
      [⟨0,3,3,0,0,0,0,0⟩, ⟨0,2,4,0,0,0,0,0⟩] ++
      [⟨0,1,5,0,0,0,0,0⟩, ⟨0,5,0,1,0,0,0,0⟩] ++
      [⟨0,4,1,1,0,0,0,0⟩, ⟨1,2,2,1,0,0,0,0⟩] ++
      [⟨0,3,2,1,0,0,0,0⟩, ⟨1,1,3,1,0,0,0,0⟩] ++
      [⟨0,2,3,1,0,0,0,0⟩, ⟨1,0,4,1,0,0,0,0⟩] ++
      [⟨0,1,4,1,0,0,0,0⟩, ⟨0,0,5,1,0,0,0,0⟩] ++
      [⟨1,3,0,2,0,0,0,0⟩, ⟨0,4,0,2,0,0,0,0⟩] ++
      [⟨2,1,1,2,0,0,0,0⟩, ⟨1,2,1,2,0,0,0,0⟩] ++
      [⟨0,3,1,2,0,0,0,0⟩, ⟨2,0,2,2,0,0,0,0⟩] ++
      [⟨1,1,2,2,0,0,0,0⟩, ⟨0,2,2,2,0,0,0,0⟩] ++
      [⟨1,0,3,2,0,0,0,0⟩, ⟨0,1,3,2,0,0,0,0⟩] ++
      [⟨0,0,4,2,0,0,0,0⟩, ⟨3,0,0,3,0,0,0,0⟩] ++
      [⟨2,1,0,3,0,0,0,0⟩, ⟨1,2,0,3,0,0,0,0⟩] ++
      [⟨0,3,0,3,0,0,0,0⟩, ⟨2,0,1,3,0,0,0,0⟩] ++
      [⟨1,1,1,3,0,0,0,0⟩, ⟨0,2,1,3,0,0,0,0⟩] ++
      [⟨1,0,2,3,0,0,0,0⟩, ⟨0,1,2,3,0,0,0,0⟩] ++
      [⟨0,0,3,3,0,0,0,0⟩, ⟨2,0,0,4,0,0,0,0⟩] ++
      [⟨1,1,0,4,0,0,0,0⟩, ⟨0,2,0,4,0,0,0,0⟩] ++
      [⟨1,0,1,4,0,0,0,0⟩, ⟨0,1,1,4,0,0,0,0⟩] ++
      [⟨0,0,2,4,0,0,0,0⟩, ⟨1,0,0,5,0,0,0,0⟩] ++
      [⟨0,1,0,5,0,0,0,0⟩, ⟨0,0,1,5,0,0,0,0⟩] := by decide +kernel
  rw [h]
  simp only [List.all_append,
    batch6_00, batch6_01, batch6_02, batch6_03, batch6_04, batch6_05, batch6_06, batch6_07, batch6_08, batch6_09, batch6_10, batch6_11, batch6_12, batch6_13, batch6_14, batch6_15, batch6_16, batch6_17, batch6_18, batch6_19, batch6_20, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
