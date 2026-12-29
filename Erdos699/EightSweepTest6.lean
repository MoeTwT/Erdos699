module

public import Erdos699.EightDoubleMirror
public import Erdos699.EightSweepTest6Part00
public import Erdos699.EightSweepTest6Part01
public import Erdos699.EightSweepTest6Part02
public import Erdos699.EightSweepTest6Part03
public import Erdos699.EightSweepTest6Part04
public import Erdos699.EightSweepTest6Part05
public import Erdos699.EightSweepTest6Part06
public import Erdos699.EightSweepTest6Part07
public import Erdos699.EightSweepTest6Part08
public import Erdos699.EightSweepTest6Part09
public import Erdos699.EightSweepTest6Part10
public import Erdos699.EightSweepTest6Part11
public import Erdos699.EightSweepTest6Part12
public import Erdos699.EightSweepTest6Part13

/-! # Exhaustion of all oriented sections in degree 6 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

theorem checked6 : ((freeRows 3 6).filter front).all
    (firstRow sixth6 seventh6 6) = true := by
  have h : (freeRows 3 6).filter front =
      [⟨0,3,3,0,0,0,0,0⟩, ⟨0,2,4,0,0,0,0,0⟩, ⟨0,1,5,0,0,0,0,0⟩] ++
      [⟨0,5,0,1,0,0,0,0⟩, ⟨0,4,1,1,0,0,0,0⟩, ⟨1,2,2,1,0,0,0,0⟩] ++
      [⟨0,3,2,1,0,0,0,0⟩, ⟨1,1,3,1,0,0,0,0⟩, ⟨0,2,3,1,0,0,0,0⟩] ++
      [⟨1,0,4,1,0,0,0,0⟩, ⟨0,1,4,1,0,0,0,0⟩, ⟨0,0,5,1,0,0,0,0⟩] ++
      [⟨1,3,0,2,0,0,0,0⟩, ⟨0,4,0,2,0,0,0,0⟩, ⟨2,1,1,2,0,0,0,0⟩] ++
      [⟨1,2,1,2,0,0,0,0⟩, ⟨0,3,1,2,0,0,0,0⟩, ⟨2,0,2,2,0,0,0,0⟩] ++
      [⟨1,1,2,2,0,0,0,0⟩, ⟨0,2,2,2,0,0,0,0⟩, ⟨1,0,3,2,0,0,0,0⟩] ++
      [⟨0,1,3,2,0,0,0,0⟩, ⟨0,0,4,2,0,0,0,0⟩, ⟨3,0,0,3,0,0,0,0⟩] ++
      [⟨2,1,0,3,0,0,0,0⟩, ⟨1,2,0,3,0,0,0,0⟩, ⟨0,3,0,3,0,0,0,0⟩] ++
      [⟨2,0,1,3,0,0,0,0⟩, ⟨1,1,1,3,0,0,0,0⟩, ⟨0,2,1,3,0,0,0,0⟩] ++
      [⟨1,0,2,3,0,0,0,0⟩, ⟨0,1,2,3,0,0,0,0⟩, ⟨0,0,3,3,0,0,0,0⟩] ++
      [⟨2,0,0,4,0,0,0,0⟩, ⟨1,1,0,4,0,0,0,0⟩, ⟨0,2,0,4,0,0,0,0⟩] ++
      [⟨1,0,1,4,0,0,0,0⟩, ⟨0,1,1,4,0,0,0,0⟩, ⟨0,0,2,4,0,0,0,0⟩] ++
      [⟨1,0,0,5,0,0,0,0⟩, ⟨0,1,0,5,0,0,0,0⟩, ⟨0,0,1,5,0,0,0,0⟩] := by decide +kernel
  rw [h]
  simp only [List.all_append,
    batch6_00, batch6_01, batch6_02, batch6_03, batch6_04, batch6_05, batch6_06, batch6_07, batch6_08, batch6_09, batch6_10, batch6_11, batch6_12, batch6_13, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
