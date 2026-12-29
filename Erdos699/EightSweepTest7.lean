module

public import Erdos699.EightDoubleMirror
public import Erdos699.EightSweepTest7Part00
public import Erdos699.EightSweepTest7Part01
public import Erdos699.EightSweepTest7Part02
public import Erdos699.EightSweepTest7Part03
public import Erdos699.EightSweepTest7Part04
public import Erdos699.EightSweepTest7Part05
public import Erdos699.EightSweepTest7Part06
public import Erdos699.EightSweepTest7Part07
public import Erdos699.EightSweepTest7Part08
public import Erdos699.EightSweepTest7Part09
public import Erdos699.EightSweepTest7Part10
public import Erdos699.EightSweepTest7Part11
public import Erdos699.EightSweepTest7Part12
public import Erdos699.EightSweepTest7Part13
public import Erdos699.EightSweepTest7Part14
public import Erdos699.EightSweepTest7Part15
public import Erdos699.EightSweepTest7Part16
public import Erdos699.EightSweepTest7Part17
public import Erdos699.EightSweepTest7Part18
public import Erdos699.EightSweepTest7Part19

/-! # Exhaustion of all oriented sections in degree 7 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

theorem checked7 : ((freeRows 3 7).filter front).all
    (firstRow sixth7 seventh7 7) = true := by
  have h : (freeRows 3 7).filter front =
      [⟨0,3,4,0,0,0,0,0⟩, ⟨0,2,5,0,0,0,0,0⟩, ⟨0,1,6,0,0,0,0,0⟩] ++
      [⟨0,6,0,1,0,0,0,0⟩, ⟨0,5,1,1,0,0,0,0⟩, ⟨0,4,2,1,0,0,0,0⟩] ++
      [⟨1,2,3,1,0,0,0,0⟩, ⟨0,3,3,1,0,0,0,0⟩, ⟨1,1,4,1,0,0,0,0⟩] ++
      [⟨0,2,4,1,0,0,0,0⟩, ⟨1,0,5,1,0,0,0,0⟩, ⟨0,1,5,1,0,0,0,0⟩] ++
      [⟨0,0,6,1,0,0,0,0⟩, ⟨1,4,0,2,0,0,0,0⟩, ⟨0,5,0,2,0,0,0,0⟩] ++
      [⟨1,3,1,2,0,0,0,0⟩, ⟨0,4,1,2,0,0,0,0⟩, ⟨2,1,2,2,0,0,0,0⟩] ++
      [⟨1,2,2,2,0,0,0,0⟩, ⟨0,3,2,2,0,0,0,0⟩, ⟨2,0,3,2,0,0,0,0⟩] ++
      [⟨1,1,3,2,0,0,0,0⟩, ⟨0,2,3,2,0,0,0,0⟩, ⟨1,0,4,2,0,0,0,0⟩] ++
      [⟨0,1,4,2,0,0,0,0⟩, ⟨0,0,5,2,0,0,0,0⟩, ⟨2,2,0,3,0,0,0,0⟩] ++
      [⟨1,3,0,3,0,0,0,0⟩, ⟨0,4,0,3,0,0,0,0⟩, ⟨3,0,1,3,0,0,0,0⟩] ++
      [⟨2,1,1,3,0,0,0,0⟩, ⟨1,2,1,3,0,0,0,0⟩, ⟨0,3,1,3,0,0,0,0⟩] ++
      [⟨2,0,2,3,0,0,0,0⟩, ⟨1,1,2,3,0,0,0,0⟩, ⟨0,2,2,3,0,0,0,0⟩] ++
      [⟨1,0,3,3,0,0,0,0⟩, ⟨0,1,3,3,0,0,0,0⟩, ⟨0,0,4,3,0,0,0,0⟩] ++
      [⟨3,0,0,4,0,0,0,0⟩, ⟨2,1,0,4,0,0,0,0⟩, ⟨1,2,0,4,0,0,0,0⟩] ++
      [⟨0,3,0,4,0,0,0,0⟩, ⟨2,0,1,4,0,0,0,0⟩, ⟨1,1,1,4,0,0,0,0⟩] ++
      [⟨0,2,1,4,0,0,0,0⟩, ⟨1,0,2,4,0,0,0,0⟩, ⟨0,1,2,4,0,0,0,0⟩] ++
      [⟨0,0,3,4,0,0,0,0⟩, ⟨2,0,0,5,0,0,0,0⟩, ⟨1,1,0,5,0,0,0,0⟩] ++
      [⟨0,2,0,5,0,0,0,0⟩, ⟨1,0,1,5,0,0,0,0⟩, ⟨0,1,1,5,0,0,0,0⟩] ++
      [⟨0,0,2,5,0,0,0,0⟩, ⟨1,0,0,6,0,0,0,0⟩, ⟨0,1,0,6,0,0,0,0⟩] ++
      [⟨0,0,1,6,0,0,0,0⟩] := by decide +kernel
  rw [h]
  simp only [List.all_append,
    batch7_00, batch7_01, batch7_02, batch7_03, batch7_04, batch7_05, batch7_06, batch7_07, batch7_08, batch7_09, batch7_10, batch7_11, batch7_12, batch7_13, batch7_14, batch7_15, batch7_16, batch7_17, batch7_18, batch7_19, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
