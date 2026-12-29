module

public import Erdos699.EightDoubleMirror
public import Erdos699.EightSweepTest8Part00
public import Erdos699.EightSweepTest8Part01
public import Erdos699.EightSweepTest8Part02
public import Erdos699.EightSweepTest8Part03
public import Erdos699.EightSweepTest8Part04
public import Erdos699.EightSweepTest8Part05
public import Erdos699.EightSweepTest8Part06
public import Erdos699.EightSweepTest8Part07
public import Erdos699.EightSweepTest8Part08
public import Erdos699.EightSweepTest8Part09
public import Erdos699.EightSweepTest8Part10
public import Erdos699.EightSweepTest8Part11
public import Erdos699.EightSweepTest8Part12
public import Erdos699.EightSweepTest8Part13
public import Erdos699.EightSweepTest8Part14
public import Erdos699.EightSweepTest8Part15
public import Erdos699.EightSweepTest8Part16
public import Erdos699.EightSweepTest8Part17
public import Erdos699.EightSweepTest8Part18
public import Erdos699.EightSweepTest8Part19
public import Erdos699.EightSweepTest8Part20
public import Erdos699.EightSweepTest8Part21
public import Erdos699.EightSweepTest8Part22
public import Erdos699.EightSweepTest8Part23
public import Erdos699.EightSweepTest8Part24
public import Erdos699.EightSweepTest8Part25
public import Erdos699.EightSweepTest8Part26
public import Erdos699.EightSweepTest8Part27

/-! # Exhaustion of all oriented sections in degree 8 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

theorem checked8 : ((freeRows 3 8).filter front).all
    (firstRow sixth8 seventh8 8) = true := by
  have h : (freeRows 3 8).filter front =
      [⟨0,4,4,0,0,0,0,0⟩, ⟨0,3,5,0,0,0,0,0⟩, ⟨0,2,6,0,0,0,0,0⟩] ++
      [⟨0,1,7,0,0,0,0,0⟩, ⟨0,7,0,1,0,0,0,0⟩, ⟨0,6,1,1,0,0,0,0⟩] ++
      [⟨0,5,2,1,0,0,0,0⟩, ⟨1,3,3,1,0,0,0,0⟩, ⟨0,4,3,1,0,0,0,0⟩] ++
      [⟨1,2,4,1,0,0,0,0⟩, ⟨0,3,4,1,0,0,0,0⟩, ⟨1,1,5,1,0,0,0,0⟩] ++
      [⟨0,2,5,1,0,0,0,0⟩, ⟨1,0,6,1,0,0,0,0⟩, ⟨0,1,6,1,0,0,0,0⟩] ++
      [⟨0,0,7,1,0,0,0,0⟩, ⟨1,5,0,2,0,0,0,0⟩, ⟨0,6,0,2,0,0,0,0⟩] ++
      [⟨1,4,1,2,0,0,0,0⟩, ⟨0,5,1,2,0,0,0,0⟩, ⟨2,2,2,2,0,0,0,0⟩] ++
      [⟨1,3,2,2,0,0,0,0⟩, ⟨0,4,2,2,0,0,0,0⟩, ⟨2,1,3,2,0,0,0,0⟩] ++
      [⟨1,2,3,2,0,0,0,0⟩, ⟨0,3,3,2,0,0,0,0⟩, ⟨2,0,4,2,0,0,0,0⟩] ++
      [⟨1,1,4,2,0,0,0,0⟩, ⟨0,2,4,2,0,0,0,0⟩, ⟨1,0,5,2,0,0,0,0⟩] ++
      [⟨0,1,5,2,0,0,0,0⟩, ⟨0,0,6,2,0,0,0,0⟩, ⟨2,3,0,3,0,0,0,0⟩] ++
      [⟨1,4,0,3,0,0,0,0⟩, ⟨0,5,0,3,0,0,0,0⟩, ⟨3,1,1,3,0,0,0,0⟩] ++
      [⟨2,2,1,3,0,0,0,0⟩, ⟨1,3,1,3,0,0,0,0⟩, ⟨0,4,1,3,0,0,0,0⟩] ++
      [⟨3,0,2,3,0,0,0,0⟩, ⟨2,1,2,3,0,0,0,0⟩, ⟨1,2,2,3,0,0,0,0⟩] ++
      [⟨0,3,2,3,0,0,0,0⟩, ⟨2,0,3,3,0,0,0,0⟩, ⟨1,1,3,3,0,0,0,0⟩] ++
      [⟨0,2,3,3,0,0,0,0⟩, ⟨1,0,4,3,0,0,0,0⟩, ⟨0,1,4,3,0,0,0,0⟩] ++
      [⟨0,0,5,3,0,0,0,0⟩, ⟨4,0,0,4,0,0,0,0⟩, ⟨3,1,0,4,0,0,0,0⟩] ++
      [⟨2,2,0,4,0,0,0,0⟩, ⟨1,3,0,4,0,0,0,0⟩, ⟨0,4,0,4,0,0,0,0⟩] ++
      [⟨3,0,1,4,0,0,0,0⟩, ⟨2,1,1,4,0,0,0,0⟩, ⟨1,2,1,4,0,0,0,0⟩] ++
      [⟨0,3,1,4,0,0,0,0⟩, ⟨2,0,2,4,0,0,0,0⟩, ⟨1,1,2,4,0,0,0,0⟩] ++
      [⟨0,2,2,4,0,0,0,0⟩, ⟨1,0,3,4,0,0,0,0⟩, ⟨0,1,3,4,0,0,0,0⟩] ++
      [⟨0,0,4,4,0,0,0,0⟩, ⟨3,0,0,5,0,0,0,0⟩, ⟨2,1,0,5,0,0,0,0⟩] ++
      [⟨1,2,0,5,0,0,0,0⟩, ⟨0,3,0,5,0,0,0,0⟩, ⟨2,0,1,5,0,0,0,0⟩] ++
      [⟨1,1,1,5,0,0,0,0⟩, ⟨0,2,1,5,0,0,0,0⟩, ⟨1,0,2,5,0,0,0,0⟩] ++
      [⟨0,1,2,5,0,0,0,0⟩, ⟨0,0,3,5,0,0,0,0⟩, ⟨2,0,0,6,0,0,0,0⟩] ++
      [⟨1,1,0,6,0,0,0,0⟩, ⟨0,2,0,6,0,0,0,0⟩, ⟨1,0,1,6,0,0,0,0⟩] ++
      [⟨0,1,1,6,0,0,0,0⟩, ⟨0,0,2,6,0,0,0,0⟩, ⟨1,0,0,7,0,0,0,0⟩] ++
      [⟨0,1,0,7,0,0,0,0⟩, ⟨0,0,1,7,0,0,0,0⟩] := by decide +kernel
  rw [h]
  simp only [List.all_append,
    batch8_00, batch8_01, batch8_02, batch8_03, batch8_04, batch8_05, batch8_06, batch8_07, batch8_08, batch8_09, batch8_10, batch8_11, batch8_12, batch8_13, batch8_14, batch8_15, batch8_16, batch8_17, batch8_18, batch8_19, batch8_20, batch8_21, batch8_22, batch8_23, batch8_24, batch8_25, batch8_26, batch8_27, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
