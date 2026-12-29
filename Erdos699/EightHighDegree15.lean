module

public import Erdos699.EightHighScan
public import Erdos699.EightHighIndex1565
public import Erdos699.EightHighIndex1575
public import Erdos699.EightHighIndex1564
public import Erdos699.EightHighIndex1574
public import Erdos699.EightHighIndex1576
public import Erdos699.EightHighIndex1566

/-! # Free support patterns in degree 15 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

private def second15_0 : List Row :=
  [⟨1,2,4,4,4,0,0,0⟩,⟨1,3,3,3,5,0,0,0⟩,⟨1,3,3,4,4,0,0,0⟩,⟨1,3,3,5,3,0,0,0⟩,⟨1,3,4,3,4,0,0,0⟩,⟨1,3,4,4,3,0,0,0⟩,⟨1,3,5,3,3,0,0,0⟩,⟨1,4,2,4,4,0,0,0⟩,⟨1,4,3,3,4,0,0,0⟩,⟨1,4,3,4,3,0,0,0⟩,⟨1,4,4,2,4,0,0,0⟩,⟨1,4,4,3,3,0,0,0⟩]

private def second15_1 : List Row :=
  [⟨1,4,4,4,2,0,0,0⟩,⟨1,5,3,3,3,0,0,0⟩,⟨2,1,4,4,4,0,0,0⟩,⟨2,2,3,3,5,0,0,0⟩,⟨2,2,3,4,4,0,0,0⟩,⟨2,2,3,5,3,0,0,0⟩,⟨2,2,4,3,4,0,0,0⟩,⟨2,2,4,4,3,0,0,0⟩,⟨2,2,5,3,3,0,0,0⟩,⟨2,3,2,3,5,0,0,0⟩,⟨2,3,2,4,4,0,0,0⟩,⟨2,3,2,5,3,0,0,0⟩]

private def second15_2 : List Row :=
  [⟨2,3,3,2,5,0,0,0⟩,⟨2,3,3,3,4,0,0,0⟩,⟨2,3,3,4,3,0,0,0⟩,⟨2,3,3,5,2,0,0,0⟩,⟨2,3,4,2,4,0,0,0⟩,⟨2,3,4,3,3,0,0,0⟩,⟨2,3,4,4,2,0,0,0⟩,⟨2,3,5,2,3,0,0,0⟩,⟨2,3,5,3,2,0,0,0⟩,⟨2,4,1,4,4,0,0,0⟩,⟨2,4,2,3,4,0,0,0⟩,⟨2,4,2,4,3,0,0,0⟩]

private def second15_3 : List Row :=
  [⟨2,4,3,2,4,0,0,0⟩,⟨2,4,3,3,3,0,0,0⟩,⟨2,4,3,4,2,0,0,0⟩,⟨2,4,4,1,4,0,0,0⟩,⟨2,4,4,2,3,0,0,0⟩,⟨2,4,4,3,2,0,0,0⟩,⟨2,4,4,4,1,0,0,0⟩,⟨2,5,2,3,3,0,0,0⟩,⟨2,5,3,2,3,0,0,0⟩,⟨2,5,3,3,2,0,0,0⟩,⟨3,1,3,3,5,0,0,0⟩,⟨3,1,3,4,4,0,0,0⟩]

private def second15_4 : List Row :=
  [⟨3,1,3,5,3,0,0,0⟩,⟨3,1,4,3,4,0,0,0⟩,⟨3,1,4,4,3,0,0,0⟩,⟨3,1,5,3,3,0,0,0⟩,⟨3,2,2,3,5,0,0,0⟩,⟨3,2,2,4,4,0,0,0⟩,⟨3,2,2,5,3,0,0,0⟩,⟨3,2,3,2,5,0,0,0⟩,⟨3,2,3,3,4,0,0,0⟩,⟨3,2,3,4,3,0,0,0⟩,⟨3,2,3,5,2,0,0,0⟩,⟨3,2,4,2,4,0,0,0⟩]

private def second15_5 : List Row :=
  [⟨3,2,4,3,3,0,0,0⟩,⟨3,2,4,4,2,0,0,0⟩,⟨3,2,5,2,3,0,0,0⟩,⟨3,2,5,3,2,0,0,0⟩,⟨3,3,1,3,5,0,0,0⟩,⟨3,3,1,4,4,0,0,0⟩,⟨3,3,1,5,3,0,0,0⟩,⟨3,3,2,2,5,0,0,0⟩,⟨3,3,2,3,4,0,0,0⟩,⟨3,3,2,4,3,0,0,0⟩,⟨3,3,2,5,2,0,0,0⟩,⟨3,3,3,1,5,0,0,0⟩]

private def second15_6 : List Row :=
  [⟨3,3,3,2,4,0,0,0⟩,⟨3,3,3,3,3,0,0,0⟩,⟨3,3,3,4,2,0,0,0⟩,⟨3,3,3,5,1,0,0,0⟩,⟨3,3,4,1,4,0,0,0⟩,⟨3,3,4,2,3,0,0,0⟩,⟨3,3,4,3,2,0,0,0⟩,⟨3,3,4,4,1,0,0,0⟩,⟨3,3,5,1,3,0,0,0⟩,⟨3,3,5,2,2,0,0,0⟩,⟨3,3,5,3,1,0,0,0⟩,⟨3,4,1,3,4,0,0,0⟩]

private def second15_7 : List Row :=
  [⟨3,4,1,4,3,0,0,0⟩,⟨3,4,2,2,4,0,0,0⟩,⟨3,4,2,3,3,0,0,0⟩,⟨3,4,2,4,2,0,0,0⟩,⟨3,4,3,1,4,0,0,0⟩,⟨3,4,3,2,3,0,0,0⟩,⟨3,4,3,3,2,0,0,0⟩,⟨3,4,3,4,1,0,0,0⟩,⟨3,4,4,1,3,0,0,0⟩,⟨3,4,4,2,2,0,0,0⟩,⟨3,4,4,3,1,0,0,0⟩,⟨3,5,1,3,3,0,0,0⟩]

private def second15_8 : List Row :=
  [⟨3,5,2,2,3,0,0,0⟩,⟨3,5,2,3,2,0,0,0⟩,⟨3,5,3,1,3,0,0,0⟩,⟨3,5,3,2,2,0,0,0⟩,⟨3,5,3,3,1,0,0,0⟩,⟨4,1,2,4,4,0,0,0⟩,⟨4,1,3,3,4,0,0,0⟩,⟨4,1,3,4,3,0,0,0⟩,⟨4,1,4,2,4,0,0,0⟩,⟨4,1,4,3,3,0,0,0⟩,⟨4,1,4,4,2,0,0,0⟩,⟨4,2,1,4,4,0,0,0⟩]

private def second15_9 : List Row :=
  [⟨4,2,2,3,4,0,0,0⟩,⟨4,2,2,4,3,0,0,0⟩,⟨4,2,3,2,4,0,0,0⟩,⟨4,2,3,3,3,0,0,0⟩,⟨4,2,3,4,2,0,0,0⟩,⟨4,2,4,1,4,0,0,0⟩,⟨4,2,4,2,3,0,0,0⟩,⟨4,2,4,3,2,0,0,0⟩,⟨4,2,4,4,1,0,0,0⟩,⟨4,3,1,3,4,0,0,0⟩,⟨4,3,1,4,3,0,0,0⟩,⟨4,3,2,2,4,0,0,0⟩]

private def second15_10 : List Row :=
  [⟨4,3,2,3,3,0,0,0⟩,⟨4,3,2,4,2,0,0,0⟩,⟨4,3,3,1,4,0,0,0⟩,⟨4,3,3,2,3,0,0,0⟩,⟨4,3,3,3,2,0,0,0⟩,⟨4,3,3,4,1,0,0,0⟩,⟨4,3,4,1,3,0,0,0⟩,⟨4,3,4,2,2,0,0,0⟩,⟨4,3,4,3,1,0,0,0⟩,⟨4,4,1,2,4,0,0,0⟩,⟨4,4,1,3,3,0,0,0⟩,⟨4,4,1,4,2,0,0,0⟩]

private def second15_11 : List Row :=
  [⟨4,4,2,1,4,0,0,0⟩,⟨4,4,2,2,3,0,0,0⟩,⟨4,4,2,3,2,0,0,0⟩,⟨4,4,2,4,1,0,0,0⟩,⟨4,4,3,1,3,0,0,0⟩,⟨4,4,3,2,2,0,0,0⟩,⟨4,4,3,3,1,0,0,0⟩,⟨4,4,4,1,2,0,0,0⟩,⟨4,4,4,2,1,0,0,0⟩,⟨5,1,3,3,3,0,0,0⟩,⟨5,2,2,3,3,0,0,0⟩,⟨5,2,3,2,3,0,0,0⟩]

private def second15_12 : List Row :=
  [⟨5,2,3,3,2,0,0,0⟩,⟨5,3,1,3,3,0,0,0⟩,⟨5,3,2,2,3,0,0,0⟩,⟨5,3,2,3,2,0,0,0⟩,⟨5,3,3,1,3,0,0,0⟩,⟨5,3,3,2,2,0,0,0⟩,⟨5,3,3,3,1,0,0,0⟩]

private theorem splitB15 : rowList 15 4 5 3 =
    second15_0 ++ second15_1 ++ second15_2 ++ second15_3 ++ second15_4 ++ second15_5 ++ second15_6 ++ second15_7 ++ second15_8 ++ second15_9 ++ second15_10 ++ second15_11 ++ second15_12 := by decide +kernel

private theorem runcase15_3545_4455_0 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨2,4,4,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_1 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨2,4,5,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_2 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨2,5,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_3 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨3,3,3,6,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_4 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨3,3,4,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_5 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨3,3,5,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_6 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨3,3,6,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_7 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨3,4,3,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_8 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨3,4,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_9 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨3,4,5,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_10 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨3,5,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_11 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨3,5,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_12 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨3,6,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_13 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨4,2,4,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_14 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨4,2,5,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_15 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨4,3,3,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_16 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨4,3,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_17 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨4,3,5,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_18 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨4,4,2,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_19 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨4,4,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_20 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨4,4,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_21 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨4,4,5,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_22 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨4,5,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_23 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨4,5,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_24 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨4,5,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_25 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨5,2,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_26 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨5,3,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_27 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨5,3,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_28 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨5,4,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_29 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨5,4,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_30 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨5,4,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4455_31 : testA 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 ⟨6,3,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem proofcase15_3545_4455 : scan 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ index1565 index1575 = true := by
  have h : rowList 15 3 4 2 = [⟨2,4,4,5,0,0,0,0⟩,⟨2,4,5,4,0,0,0,0⟩,⟨2,5,4,4,0,0,0,0⟩,⟨3,3,3,6,0,0,0,0⟩,⟨3,3,4,5,0,0,0,0⟩,⟨3,3,5,4,0,0,0,0⟩,⟨3,3,6,3,0,0,0,0⟩,⟨3,4,3,5,0,0,0,0⟩,⟨3,4,4,4,0,0,0,0⟩,⟨3,4,5,3,0,0,0,0⟩,⟨3,5,3,4,0,0,0,0⟩,⟨3,5,4,3,0,0,0,0⟩,⟨3,6,3,3,0,0,0,0⟩,⟨4,2,4,5,0,0,0,0⟩,⟨4,2,5,4,0,0,0,0⟩,⟨4,3,3,5,0,0,0,0⟩,⟨4,3,4,4,0,0,0,0⟩,⟨4,3,5,3,0,0,0,0⟩,⟨4,4,2,5,0,0,0,0⟩,⟨4,4,3,4,0,0,0,0⟩,⟨4,4,4,3,0,0,0,0⟩,⟨4,4,5,2,0,0,0,0⟩,⟨4,5,2,4,0,0,0,0⟩,⟨4,5,3,3,0,0,0,0⟩,⟨4,5,4,2,0,0,0,0⟩,⟨5,2,4,4,0,0,0,0⟩,⟨5,3,3,4,0,0,0,0⟩,⟨5,3,4,3,0,0,0,0⟩,⟨5,4,2,4,0,0,0,0⟩,⟨5,4,3,3,0,0,0,0⟩,⟨5,4,4,2,0,0,0,0⟩,⟨6,3,3,3,0,0,0,0⟩] := by decide +kernel
  unfold scan
  rw [h]
  simp only [List.all_cons,List.all_nil,Bool.true_and,runcase15_3545_4455_0, runcase15_3545_4455_1, runcase15_3545_4455_2, runcase15_3545_4455_3, runcase15_3545_4455_4, runcase15_3545_4455_5, runcase15_3545_4455_6, runcase15_3545_4455_7, runcase15_3545_4455_8, runcase15_3545_4455_9, runcase15_3545_4455_10, runcase15_3545_4455_11, runcase15_3545_4455_12, runcase15_3545_4455_13, runcase15_3545_4455_14, runcase15_3545_4455_15, runcase15_3545_4455_16, runcase15_3545_4455_17, runcase15_3545_4455_18, runcase15_3545_4455_19, runcase15_3545_4455_20, runcase15_3545_4455_21, runcase15_3545_4455_22, runcase15_3545_4455_23, runcase15_3545_4455_24, runcase15_3545_4455_25, runcase15_3545_4455_26, runcase15_3545_4455_27, runcase15_3545_4455_28, runcase15_3545_4455_29, runcase15_3545_4455_30, runcase15_3545_4455_31]

private theorem case15_3545_4455 : Excluded 15 ⟨3,5,4,5⟩ ⟨4,5,5,2⟩ :=
  reject (i:=3) (j:=3) (six:=index1565) (seven:=index1575)
    (by decide) (by decide) mem_index1565 mem_index1575 proofcase15_3545_4455

private theorem runcase15_3545_4545_0 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨2,4,4,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_1 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨2,4,5,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_2 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨2,5,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_3 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨3,3,3,6,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_4 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨3,3,4,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_5 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨3,3,5,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_6 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨3,3,6,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_7 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨3,4,3,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_8 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨3,4,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_9 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨3,4,5,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_10 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨3,5,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_11 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨3,5,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_12 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨3,6,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_13 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨4,2,4,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_14 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨4,2,5,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_15 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨4,3,3,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_16 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨4,3,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_17 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨4,3,5,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_18 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨4,4,2,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_19 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨4,4,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_20 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨4,4,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_21 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨4,4,5,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_22 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨4,5,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_23 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨4,5,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_24 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨4,5,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_25 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨5,2,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_26 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨5,3,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_27 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨5,3,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_28 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨5,4,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_29 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨5,4,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_30 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨5,4,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4545_31 : testA 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 ⟨6,3,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem proofcase15_3545_4545 : scan 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ index1564 index1575 = true := by
  have h : rowList 15 3 4 2 = [⟨2,4,4,5,0,0,0,0⟩,⟨2,4,5,4,0,0,0,0⟩,⟨2,5,4,4,0,0,0,0⟩,⟨3,3,3,6,0,0,0,0⟩,⟨3,3,4,5,0,0,0,0⟩,⟨3,3,5,4,0,0,0,0⟩,⟨3,3,6,3,0,0,0,0⟩,⟨3,4,3,5,0,0,0,0⟩,⟨3,4,4,4,0,0,0,0⟩,⟨3,4,5,3,0,0,0,0⟩,⟨3,5,3,4,0,0,0,0⟩,⟨3,5,4,3,0,0,0,0⟩,⟨3,6,3,3,0,0,0,0⟩,⟨4,2,4,5,0,0,0,0⟩,⟨4,2,5,4,0,0,0,0⟩,⟨4,3,3,5,0,0,0,0⟩,⟨4,3,4,4,0,0,0,0⟩,⟨4,3,5,3,0,0,0,0⟩,⟨4,4,2,5,0,0,0,0⟩,⟨4,4,3,4,0,0,0,0⟩,⟨4,4,4,3,0,0,0,0⟩,⟨4,4,5,2,0,0,0,0⟩,⟨4,5,2,4,0,0,0,0⟩,⟨4,5,3,3,0,0,0,0⟩,⟨4,5,4,2,0,0,0,0⟩,⟨5,2,4,4,0,0,0,0⟩,⟨5,3,3,4,0,0,0,0⟩,⟨5,3,4,3,0,0,0,0⟩,⟨5,4,2,4,0,0,0,0⟩,⟨5,4,3,3,0,0,0,0⟩,⟨5,4,4,2,0,0,0,0⟩,⟨6,3,3,3,0,0,0,0⟩] := by decide +kernel
  unfold scan
  rw [h]
  simp only [List.all_cons,List.all_nil,Bool.true_and,runcase15_3545_4545_0, runcase15_3545_4545_1, runcase15_3545_4545_2, runcase15_3545_4545_3, runcase15_3545_4545_4, runcase15_3545_4545_5, runcase15_3545_4545_6, runcase15_3545_4545_7, runcase15_3545_4545_8, runcase15_3545_4545_9, runcase15_3545_4545_10, runcase15_3545_4545_11, runcase15_3545_4545_12, runcase15_3545_4545_13, runcase15_3545_4545_14, runcase15_3545_4545_15, runcase15_3545_4545_16, runcase15_3545_4545_17, runcase15_3545_4545_18, runcase15_3545_4545_19, runcase15_3545_4545_20, runcase15_3545_4545_21, runcase15_3545_4545_22, runcase15_3545_4545_23, runcase15_3545_4545_24, runcase15_3545_4545_25, runcase15_3545_4545_26, runcase15_3545_4545_27, runcase15_3545_4545_28, runcase15_3545_4545_29, runcase15_3545_4545_30, runcase15_3545_4545_31]

private theorem case15_3545_4545 : Excluded 15 ⟨3,5,4,5⟩ ⟨5,4,5,2⟩ :=
  reject (i:=2) (j:=3) (six:=index1564) (seven:=index1575)
    (by decide) (by decide) mem_index1564 mem_index1575 proofcase15_3545_4545

private theorem runcase15_3545_4554_0 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨2,4,4,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_1 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨2,4,5,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_2 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨2,5,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_3 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨3,3,3,6,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_4 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨3,3,4,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_5 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨3,3,5,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_6 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨3,3,6,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_7 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨3,4,3,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_8 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨3,4,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_9 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨3,4,5,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_10 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨3,5,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_11 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨3,5,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_12 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨3,6,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_13 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨4,2,4,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_14 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨4,2,5,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_15 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨4,3,3,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_16 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨4,3,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_17 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨4,3,5,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_18 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨4,4,2,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_19 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨4,4,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_20 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨4,4,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_21 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨4,4,5,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_22 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨4,5,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_23 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨4,5,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_24 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨4,5,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_25 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨5,2,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_26 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨5,3,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_27 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨5,3,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_28 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨5,4,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_29 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨5,4,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_30 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨5,4,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4554_31 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 ⟨6,3,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem proofcase15_3545_4554 : scan 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ index1565 index1574 = true := by
  have h : rowList 15 3 4 2 = [⟨2,4,4,5,0,0,0,0⟩,⟨2,4,5,4,0,0,0,0⟩,⟨2,5,4,4,0,0,0,0⟩,⟨3,3,3,6,0,0,0,0⟩,⟨3,3,4,5,0,0,0,0⟩,⟨3,3,5,4,0,0,0,0⟩,⟨3,3,6,3,0,0,0,0⟩,⟨3,4,3,5,0,0,0,0⟩,⟨3,4,4,4,0,0,0,0⟩,⟨3,4,5,3,0,0,0,0⟩,⟨3,5,3,4,0,0,0,0⟩,⟨3,5,4,3,0,0,0,0⟩,⟨3,6,3,3,0,0,0,0⟩,⟨4,2,4,5,0,0,0,0⟩,⟨4,2,5,4,0,0,0,0⟩,⟨4,3,3,5,0,0,0,0⟩,⟨4,3,4,4,0,0,0,0⟩,⟨4,3,5,3,0,0,0,0⟩,⟨4,4,2,5,0,0,0,0⟩,⟨4,4,3,4,0,0,0,0⟩,⟨4,4,4,3,0,0,0,0⟩,⟨4,4,5,2,0,0,0,0⟩,⟨4,5,2,4,0,0,0,0⟩,⟨4,5,3,3,0,0,0,0⟩,⟨4,5,4,2,0,0,0,0⟩,⟨5,2,4,4,0,0,0,0⟩,⟨5,3,3,4,0,0,0,0⟩,⟨5,3,4,3,0,0,0,0⟩,⟨5,4,2,4,0,0,0,0⟩,⟨5,4,3,3,0,0,0,0⟩,⟨5,4,4,2,0,0,0,0⟩,⟨6,3,3,3,0,0,0,0⟩] := by decide +kernel
  unfold scan
  rw [h]
  simp only [List.all_cons,List.all_nil,Bool.true_and,runcase15_3545_4554_0, runcase15_3545_4554_1, runcase15_3545_4554_2, runcase15_3545_4554_3, runcase15_3545_4554_4, runcase15_3545_4554_5, runcase15_3545_4554_6, runcase15_3545_4554_7, runcase15_3545_4554_8, runcase15_3545_4554_9, runcase15_3545_4554_10, runcase15_3545_4554_11, runcase15_3545_4554_12, runcase15_3545_4554_13, runcase15_3545_4554_14, runcase15_3545_4554_15, runcase15_3545_4554_16, runcase15_3545_4554_17, runcase15_3545_4554_18, runcase15_3545_4554_19, runcase15_3545_4554_20, runcase15_3545_4554_21, runcase15_3545_4554_22, runcase15_3545_4554_23, runcase15_3545_4554_24, runcase15_3545_4554_25, runcase15_3545_4554_26, runcase15_3545_4554_27, runcase15_3545_4554_28, runcase15_3545_4554_29, runcase15_3545_4554_30, runcase15_3545_4554_31]

private theorem case15_3545_4554 : Excluded 15 ⟨3,5,4,5⟩ ⟨5,5,4,2⟩ :=
  reject (i:=3) (j:=2) (six:=index1565) (seven:=index1574)
    (by decide) (by decide) mem_index1565 mem_index1574 proofcase15_3545_4554

private theorem runcase15_3545_4555_0 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨2,4,4,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_1 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨2,4,5,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_2 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨2,5,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_3 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨3,3,3,6,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_4 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨3,3,4,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_5 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨3,3,5,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_6 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨3,3,6,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_7 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨3,4,3,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_8 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨3,4,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_9 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨3,4,5,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_10 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨3,5,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_11 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨3,5,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_12 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨3,6,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_13 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨4,2,4,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_14 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨4,2,5,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_15 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨4,3,3,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_16 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨4,3,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_17 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨4,3,5,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_18 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨4,4,2,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_19 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨4,4,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_20 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨4,4,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_21 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨4,4,5,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_22 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨4,5,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_23 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨4,5,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_24 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨4,5,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_25 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨5,2,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_26 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨5,3,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_27 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨5,3,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_28 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨5,4,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_29 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨5,4,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_30 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨5,4,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_3545_4555_31 : testA 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 ⟨6,3,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem proofcase15_3545_4555 : scan 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ index1565 index1575 = true := by
  have h : rowList 15 3 4 2 = [⟨2,4,4,5,0,0,0,0⟩,⟨2,4,5,4,0,0,0,0⟩,⟨2,5,4,4,0,0,0,0⟩,⟨3,3,3,6,0,0,0,0⟩,⟨3,3,4,5,0,0,0,0⟩,⟨3,3,5,4,0,0,0,0⟩,⟨3,3,6,3,0,0,0,0⟩,⟨3,4,3,5,0,0,0,0⟩,⟨3,4,4,4,0,0,0,0⟩,⟨3,4,5,3,0,0,0,0⟩,⟨3,5,3,4,0,0,0,0⟩,⟨3,5,4,3,0,0,0,0⟩,⟨3,6,3,3,0,0,0,0⟩,⟨4,2,4,5,0,0,0,0⟩,⟨4,2,5,4,0,0,0,0⟩,⟨4,3,3,5,0,0,0,0⟩,⟨4,3,4,4,0,0,0,0⟩,⟨4,3,5,3,0,0,0,0⟩,⟨4,4,2,5,0,0,0,0⟩,⟨4,4,3,4,0,0,0,0⟩,⟨4,4,4,3,0,0,0,0⟩,⟨4,4,5,2,0,0,0,0⟩,⟨4,5,2,4,0,0,0,0⟩,⟨4,5,3,3,0,0,0,0⟩,⟨4,5,4,2,0,0,0,0⟩,⟨5,2,4,4,0,0,0,0⟩,⟨5,3,3,4,0,0,0,0⟩,⟨5,3,4,3,0,0,0,0⟩,⟨5,4,2,4,0,0,0,0⟩,⟨5,4,3,3,0,0,0,0⟩,⟨5,4,4,2,0,0,0,0⟩,⟨6,3,3,3,0,0,0,0⟩] := by decide +kernel
  unfold scan
  rw [h]
  simp only [List.all_cons,List.all_nil,Bool.true_and,runcase15_3545_4555_0, runcase15_3545_4555_1, runcase15_3545_4555_2, runcase15_3545_4555_3, runcase15_3545_4555_4, runcase15_3545_4555_5, runcase15_3545_4555_6, runcase15_3545_4555_7, runcase15_3545_4555_8, runcase15_3545_4555_9, runcase15_3545_4555_10, runcase15_3545_4555_11, runcase15_3545_4555_12, runcase15_3545_4555_13, runcase15_3545_4555_14, runcase15_3545_4555_15, runcase15_3545_4555_16, runcase15_3545_4555_17, runcase15_3545_4555_18, runcase15_3545_4555_19, runcase15_3545_4555_20, runcase15_3545_4555_21, runcase15_3545_4555_22, runcase15_3545_4555_23, runcase15_3545_4555_24, runcase15_3545_4555_25, runcase15_3545_4555_26, runcase15_3545_4555_27, runcase15_3545_4555_28, runcase15_3545_4555_29, runcase15_3545_4555_30, runcase15_3545_4555_31]

private theorem case15_3545_4555 : Excluded 15 ⟨3,5,4,5⟩ ⟨5,5,5,2⟩ :=
  reject (i:=3) (j:=3) (six:=index1565) (seven:=index1575)
    (by decide) (by decide) mem_index1565 mem_index1575 proofcase15_3545_4555

private theorem vec15_3545 (s : Shape) (h : s ∈ shapes 15 ⟨3,5,4,5⟩) : Excluded 15 ⟨3,5,4,5⟩ s := by
  change s ∈ [⟨4,5,5,2⟩, ⟨5,4,5,2⟩, ⟨5,5,4,2⟩, ⟨5,5,5,2⟩] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact case15_3545_4455
  · exact case15_3545_4545
  · exact case15_3545_4554
  · exact case15_3545_4555

private theorem runcase15_4544_4455_0 : testA 15 ⟨4,5,4,4⟩ ⟨4,5,5,1⟩ index1565 index1575 ⟨3,3,4,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4455_1 : testA 15 ⟨4,5,4,4⟩ ⟨4,5,5,1⟩ index1565 index1575 ⟨3,3,5,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4455_2 : testA 15 ⟨4,5,4,4⟩ ⟨4,5,5,1⟩ index1565 index1575 ⟨3,4,3,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4455_3 : testA 15 ⟨4,5,4,4⟩ ⟨4,5,5,1⟩ index1565 index1575 ⟨3,4,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4455_4 : testA 15 ⟨4,5,4,4⟩ ⟨4,5,5,1⟩ index1565 index1575 ⟨3,4,5,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4455_5 : testA 15 ⟨4,5,4,4⟩ ⟨4,5,5,1⟩ index1565 index1575 ⟨3,5,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4455_6 : testA 15 ⟨4,5,4,4⟩ ⟨4,5,5,1⟩ index1565 index1575 ⟨3,5,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4455_7 : testA 15 ⟨4,5,4,4⟩ ⟨4,5,5,1⟩ index1565 index1575 ⟨4,3,3,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4455_8 : testA 15 ⟨4,5,4,4⟩ ⟨4,5,5,1⟩ index1565 index1575 ⟨4,3,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4455_9 : testA 15 ⟨4,5,4,4⟩ ⟨4,5,5,1⟩ index1565 index1575 ⟨4,3,5,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4455_10 : testA 15 ⟨4,5,4,4⟩ ⟨4,5,5,1⟩ index1565 index1575 ⟨4,4,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4455_11 : testA 15 ⟨4,5,4,4⟩ ⟨4,5,5,1⟩ index1565 index1575 ⟨4,4,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4455_12 : testA 15 ⟨4,5,4,4⟩ ⟨4,5,5,1⟩ index1565 index1575 ⟨4,5,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4455_13 : testA 15 ⟨4,5,4,4⟩ ⟨4,5,5,1⟩ index1565 index1575 ⟨5,3,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4455_14 : testA 15 ⟨4,5,4,4⟩ ⟨4,5,5,1⟩ index1565 index1575 ⟨5,3,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4455_15 : testA 15 ⟨4,5,4,4⟩ ⟨4,5,5,1⟩ index1565 index1575 ⟨5,4,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem proofcase15_4544_4455 : scan 15 ⟨4,5,4,4⟩ ⟨4,5,5,1⟩ index1565 index1575 = true := by
  have h : rowList 15 3 4 1 = [⟨3,3,4,5,0,0,0,0⟩,⟨3,3,5,4,0,0,0,0⟩,⟨3,4,3,5,0,0,0,0⟩,⟨3,4,4,4,0,0,0,0⟩,⟨3,4,5,3,0,0,0,0⟩,⟨3,5,3,4,0,0,0,0⟩,⟨3,5,4,3,0,0,0,0⟩,⟨4,3,3,5,0,0,0,0⟩,⟨4,3,4,4,0,0,0,0⟩,⟨4,3,5,3,0,0,0,0⟩,⟨4,4,3,4,0,0,0,0⟩,⟨4,4,4,3,0,0,0,0⟩,⟨4,5,3,3,0,0,0,0⟩,⟨5,3,3,4,0,0,0,0⟩,⟨5,3,4,3,0,0,0,0⟩,⟨5,4,3,3,0,0,0,0⟩] := by decide +kernel
  unfold scan
  rw [h]
  simp only [List.all_cons,List.all_nil,Bool.true_and,runcase15_4544_4455_0, runcase15_4544_4455_1, runcase15_4544_4455_2, runcase15_4544_4455_3, runcase15_4544_4455_4, runcase15_4544_4455_5, runcase15_4544_4455_6, runcase15_4544_4455_7, runcase15_4544_4455_8, runcase15_4544_4455_9, runcase15_4544_4455_10, runcase15_4544_4455_11, runcase15_4544_4455_12, runcase15_4544_4455_13, runcase15_4544_4455_14, runcase15_4544_4455_15]

private theorem case15_4544_4455 : Excluded 15 ⟨4,5,4,4⟩ ⟨4,5,5,1⟩ :=
  reject (i:=3) (j:=3) (six:=index1565) (seven:=index1575)
    (by decide) (by decide) mem_index1565 mem_index1575 proofcase15_4544_4455

private theorem proofcase15_4544_4456 : scan 15 ⟨4,5,4,4⟩ ⟨4,5,6,0⟩ index1565 index1576 = true := by decide +kernel

private theorem case15_4544_4456 : Excluded 15 ⟨4,5,4,4⟩ ⟨4,5,6,0⟩ :=
  reject (i:=3) (j:=0) (six:=index1565) (seven:=index1576)
    (by decide) (by decide) mem_index1565 mem_index1576 proofcase15_4544_4456

private theorem proofcase15_4544_4465 : scan 15 ⟨4,5,4,4⟩ ⟨4,6,5,0⟩ index1566 index1575 = true := by decide +kernel

private theorem case15_4544_4465 : Excluded 15 ⟨4,5,4,4⟩ ⟨4,6,5,0⟩ :=
  reject (i:=0) (j:=3) (six:=index1566) (seven:=index1575)
    (by decide) (by decide) mem_index1566 mem_index1575 proofcase15_4544_4465

private theorem proofcase15_4544_4545 : scan 15 ⟨4,5,4,4⟩ ⟨5,4,5,1⟩ index1564 index1575 = true := by decide +kernel

private theorem case15_4544_4545 : Excluded 15 ⟨4,5,4,4⟩ ⟨5,4,5,1⟩ :=
  reject (i:=2) (j:=3) (six:=index1564) (seven:=index1575)
    (by decide) (by decide) mem_index1564 mem_index1575 proofcase15_4544_4545

private theorem proofcase15_4544_4546 : scan 15 ⟨4,5,4,4⟩ ⟨5,4,6,0⟩ index1564 index1576 = true := by decide +kernel

private theorem case15_4544_4546 : Excluded 15 ⟨4,5,4,4⟩ ⟨5,4,6,0⟩ :=
  reject (i:=2) (j:=0) (six:=index1564) (seven:=index1576)
    (by decide) (by decide) mem_index1564 mem_index1576 proofcase15_4544_4546

private theorem proofcase15_4544_4554 : scan 15 ⟨4,5,4,4⟩ ⟨5,5,4,1⟩ index1565 index1574 = true := by decide +kernel

private theorem case15_4544_4554 : Excluded 15 ⟨4,5,4,4⟩ ⟨5,5,4,1⟩ :=
  reject (i:=3) (j:=2) (six:=index1565) (seven:=index1574)
    (by decide) (by decide) mem_index1565 mem_index1574 proofcase15_4544_4554

private theorem runcase15_4544_4555_0 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨2,3,4,6,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_1 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨2,3,5,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_2 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨2,3,6,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_3 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨2,4,3,6,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_4 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨2,4,4,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_5 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨2,4,5,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_6 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨2,4,6,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_7 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨2,5,3,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_8 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨2,5,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_9 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨2,5,5,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_10 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨2,6,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_11 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨2,6,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_12 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨3,2,4,6,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_13 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨3,2,5,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_14 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨3,2,6,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_15 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨3,3,3,6,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_16 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨3,3,4,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_17 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨3,3,5,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_18 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨3,3,6,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_19 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨3,4,2,6,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_20 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨3,4,3,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_21_part0 :
    second15_0.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨3,4,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_21_part1 :
    second15_1.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨3,4,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_21_part2 :
    second15_2.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨3,4,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_21_part3 :
    second15_3.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨3,4,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_21_part4 :
    second15_4.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨3,4,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_21_part5 :
    second15_5.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨3,4,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_21_part6 :
    second15_6.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨3,4,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_21_part7 :
    second15_7.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨3,4,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_21_part8 :
    second15_8.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨3,4,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_21_part9 :
    second15_9.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨3,4,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_21_part10 :
    second15_10.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨3,4,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_21_part11 :
    second15_11.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨3,4,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_21_part12 :
    second15_12.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨3,4,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_21 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨3,4,4,4,0,0,0,0⟩ = true := by
  change (rowList 15 4 5 3).all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨3,4,4,4,0,0,0,0⟩ 3) = true
  rw [splitB15]
  simp only [List.all_append,Bool.true_and,runcase15_4544_4555_21_part0, runcase15_4544_4555_21_part1, runcase15_4544_4555_21_part2, runcase15_4544_4555_21_part3, runcase15_4544_4555_21_part4, runcase15_4544_4555_21_part5, runcase15_4544_4555_21_part6, runcase15_4544_4555_21_part7, runcase15_4544_4555_21_part8, runcase15_4544_4555_21_part9, runcase15_4544_4555_21_part10, runcase15_4544_4555_21_part11, runcase15_4544_4555_21_part12]

private theorem runcase15_4544_4555_22 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨3,4,5,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_23 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨3,4,6,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_24 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨3,5,2,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_25 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨3,5,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_26 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨3,5,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_27 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨3,5,5,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_28 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨3,6,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_29 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨3,6,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_30 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨3,6,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_31 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨4,2,3,6,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_32 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨4,2,4,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_33 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨4,2,5,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_34 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨4,2,6,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_35 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨4,3,2,6,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_36 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨4,3,3,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_37_part0 :
    second15_0.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,3,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_37_part1 :
    second15_1.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,3,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_37_part2 :
    second15_2.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,3,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_37_part3 :
    second15_3.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,3,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_37_part4 :
    second15_4.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,3,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_37_part5 :
    second15_5.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,3,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_37_part6 :
    second15_6.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,3,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_37_part7 :
    second15_7.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,3,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_37_part8 :
    second15_8.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,3,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_37_part9 :
    second15_9.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,3,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_37_part10 :
    second15_10.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,3,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_37_part11 :
    second15_11.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,3,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_37_part12 :
    second15_12.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,3,4,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_37 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨4,3,4,4,0,0,0,0⟩ = true := by
  change (rowList 15 4 5 3).all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,3,4,4,0,0,0,0⟩ 3) = true
  rw [splitB15]
  simp only [List.all_append,Bool.true_and,runcase15_4544_4555_37_part0, runcase15_4544_4555_37_part1, runcase15_4544_4555_37_part2, runcase15_4544_4555_37_part3, runcase15_4544_4555_37_part4, runcase15_4544_4555_37_part5, runcase15_4544_4555_37_part6, runcase15_4544_4555_37_part7, runcase15_4544_4555_37_part8, runcase15_4544_4555_37_part9, runcase15_4544_4555_37_part10, runcase15_4544_4555_37_part11, runcase15_4544_4555_37_part12]

private theorem runcase15_4544_4555_38 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨4,3,5,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_39 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨4,3,6,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_40 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨4,4,2,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_41_part0 :
    second15_0.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,3,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_41_part1 :
    second15_1.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,3,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_41_part2 :
    second15_2.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,3,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_41_part3 :
    second15_3.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,3,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_41_part4 :
    second15_4.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,3,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_41_part5 :
    second15_5.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,3,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_41_part6 :
    second15_6.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,3,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_41_part7 :
    second15_7.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,3,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_41_part8 :
    second15_8.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,3,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_41_part9 :
    second15_9.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,3,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_41_part10 :
    second15_10.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,3,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_41_part11 :
    second15_11.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,3,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_41_part12 :
    second15_12.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,3,4,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_41 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨4,4,3,4,0,0,0,0⟩ = true := by
  change (rowList 15 4 5 3).all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,3,4,0,0,0,0⟩ 3) = true
  rw [splitB15]
  simp only [List.all_append,Bool.true_and,runcase15_4544_4555_41_part0, runcase15_4544_4555_41_part1, runcase15_4544_4555_41_part2, runcase15_4544_4555_41_part3, runcase15_4544_4555_41_part4, runcase15_4544_4555_41_part5, runcase15_4544_4555_41_part6, runcase15_4544_4555_41_part7, runcase15_4544_4555_41_part8, runcase15_4544_4555_41_part9, runcase15_4544_4555_41_part10, runcase15_4544_4555_41_part11, runcase15_4544_4555_41_part12]

private theorem runcase15_4544_4555_42_part0 :
    second15_0.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,4,3,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_42_part1 :
    second15_1.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,4,3,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_42_part2 :
    second15_2.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,4,3,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_42_part3 :
    second15_3.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,4,3,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_42_part4 :
    second15_4.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,4,3,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_42_part5 :
    second15_5.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,4,3,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_42_part6 :
    second15_6.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,4,3,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_42_part7 :
    second15_7.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,4,3,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_42_part8 :
    second15_8.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,4,3,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_42_part9 :
    second15_9.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,4,3,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_42_part10 :
    second15_10.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,4,3,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_42_part11 :
    second15_11.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,4,3,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_42_part12 :
    second15_12.all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,4,3,0,0,0,0⟩ 3) = true := by decide +kernel

private theorem runcase15_4544_4555_42 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨4,4,4,3,0,0,0,0⟩ = true := by
  change (rowList 15 4 5 3).all (testB 15 ⟨4,5,4,4⟩ index1565 index1575 ⟨4,4,4,3,0,0,0,0⟩ 3) = true
  rw [splitB15]
  simp only [List.all_append,Bool.true_and,runcase15_4544_4555_42_part0, runcase15_4544_4555_42_part1, runcase15_4544_4555_42_part2, runcase15_4544_4555_42_part3, runcase15_4544_4555_42_part4, runcase15_4544_4555_42_part5, runcase15_4544_4555_42_part6, runcase15_4544_4555_42_part7, runcase15_4544_4555_42_part8, runcase15_4544_4555_42_part9, runcase15_4544_4555_42_part10, runcase15_4544_4555_42_part11, runcase15_4544_4555_42_part12]

private theorem runcase15_4544_4555_43 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨4,4,5,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_44 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨4,5,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_45 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨4,5,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_46 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨4,5,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_47 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨4,6,2,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_48 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨4,6,3,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_49 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨5,2,3,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_50 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨5,2,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_51 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨5,2,5,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_52 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨5,3,2,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_53 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨5,3,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_54 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨5,3,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_55 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨5,3,5,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_56 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨5,4,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_57 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨5,4,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_58 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨5,4,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_59 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨5,5,2,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_60 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨5,5,3,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_61 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨6,2,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_62 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨6,2,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_63 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨6,3,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_64 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨6,3,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_65 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨6,3,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_66 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨6,4,2,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase15_4544_4555_67 : testA 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 ⟨6,4,3,2,0,0,0,0⟩ = true := by decide +kernel

private theorem proofcase15_4544_4555 : scan 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ index1565 index1575 = true := by
  have h : rowList 15 3 4 3 = [⟨2,3,4,6,0,0,0,0⟩,⟨2,3,5,5,0,0,0,0⟩,⟨2,3,6,4,0,0,0,0⟩,⟨2,4,3,6,0,0,0,0⟩,⟨2,4,4,5,0,0,0,0⟩,⟨2,4,5,4,0,0,0,0⟩,⟨2,4,6,3,0,0,0,0⟩,⟨2,5,3,5,0,0,0,0⟩,⟨2,5,4,4,0,0,0,0⟩,⟨2,5,5,3,0,0,0,0⟩,⟨2,6,3,4,0,0,0,0⟩,⟨2,6,4,3,0,0,0,0⟩,⟨3,2,4,6,0,0,0,0⟩,⟨3,2,5,5,0,0,0,0⟩,⟨3,2,6,4,0,0,0,0⟩,⟨3,3,3,6,0,0,0,0⟩,⟨3,3,4,5,0,0,0,0⟩,⟨3,3,5,4,0,0,0,0⟩,⟨3,3,6,3,0,0,0,0⟩,⟨3,4,2,6,0,0,0,0⟩,⟨3,4,3,5,0,0,0,0⟩,⟨3,4,4,4,0,0,0,0⟩,⟨3,4,5,3,0,0,0,0⟩,⟨3,4,6,2,0,0,0,0⟩,⟨3,5,2,5,0,0,0,0⟩,⟨3,5,3,4,0,0,0,0⟩,⟨3,5,4,3,0,0,0,0⟩,⟨3,5,5,2,0,0,0,0⟩,⟨3,6,2,4,0,0,0,0⟩,⟨3,6,3,3,0,0,0,0⟩,⟨3,6,4,2,0,0,0,0⟩,⟨4,2,3,6,0,0,0,0⟩,⟨4,2,4,5,0,0,0,0⟩,⟨4,2,5,4,0,0,0,0⟩,⟨4,2,6,3,0,0,0,0⟩,⟨4,3,2,6,0,0,0,0⟩,⟨4,3,3,5,0,0,0,0⟩,⟨4,3,4,4,0,0,0,0⟩,⟨4,3,5,3,0,0,0,0⟩,⟨4,3,6,2,0,0,0,0⟩,⟨4,4,2,5,0,0,0,0⟩,⟨4,4,3,4,0,0,0,0⟩,⟨4,4,4,3,0,0,0,0⟩,⟨4,4,5,2,0,0,0,0⟩,⟨4,5,2,4,0,0,0,0⟩,⟨4,5,3,3,0,0,0,0⟩,⟨4,5,4,2,0,0,0,0⟩,⟨4,6,2,3,0,0,0,0⟩,⟨4,6,3,2,0,0,0,0⟩,⟨5,2,3,5,0,0,0,0⟩,⟨5,2,4,4,0,0,0,0⟩,⟨5,2,5,3,0,0,0,0⟩,⟨5,3,2,5,0,0,0,0⟩,⟨5,3,3,4,0,0,0,0⟩,⟨5,3,4,3,0,0,0,0⟩,⟨5,3,5,2,0,0,0,0⟩,⟨5,4,2,4,0,0,0,0⟩,⟨5,4,3,3,0,0,0,0⟩,⟨5,4,4,2,0,0,0,0⟩,⟨5,5,2,3,0,0,0,0⟩,⟨5,5,3,2,0,0,0,0⟩,⟨6,2,3,4,0,0,0,0⟩,⟨6,2,4,3,0,0,0,0⟩,⟨6,3,2,4,0,0,0,0⟩,⟨6,3,3,3,0,0,0,0⟩,⟨6,3,4,2,0,0,0,0⟩,⟨6,4,2,3,0,0,0,0⟩,⟨6,4,3,2,0,0,0,0⟩] := by decide +kernel
  unfold scan
  rw [h]
  simp only [List.all_cons,List.all_nil,Bool.true_and,runcase15_4544_4555_0, runcase15_4544_4555_1, runcase15_4544_4555_2, runcase15_4544_4555_3, runcase15_4544_4555_4, runcase15_4544_4555_5, runcase15_4544_4555_6, runcase15_4544_4555_7, runcase15_4544_4555_8, runcase15_4544_4555_9, runcase15_4544_4555_10, runcase15_4544_4555_11, runcase15_4544_4555_12, runcase15_4544_4555_13, runcase15_4544_4555_14, runcase15_4544_4555_15, runcase15_4544_4555_16, runcase15_4544_4555_17, runcase15_4544_4555_18, runcase15_4544_4555_19, runcase15_4544_4555_20, runcase15_4544_4555_21, runcase15_4544_4555_22, runcase15_4544_4555_23, runcase15_4544_4555_24, runcase15_4544_4555_25, runcase15_4544_4555_26, runcase15_4544_4555_27, runcase15_4544_4555_28, runcase15_4544_4555_29, runcase15_4544_4555_30, runcase15_4544_4555_31, runcase15_4544_4555_32, runcase15_4544_4555_33, runcase15_4544_4555_34, runcase15_4544_4555_35, runcase15_4544_4555_36, runcase15_4544_4555_37, runcase15_4544_4555_38, runcase15_4544_4555_39, runcase15_4544_4555_40, runcase15_4544_4555_41, runcase15_4544_4555_42, runcase15_4544_4555_43, runcase15_4544_4555_44, runcase15_4544_4555_45, runcase15_4544_4555_46, runcase15_4544_4555_47, runcase15_4544_4555_48, runcase15_4544_4555_49, runcase15_4544_4555_50, runcase15_4544_4555_51, runcase15_4544_4555_52, runcase15_4544_4555_53, runcase15_4544_4555_54, runcase15_4544_4555_55, runcase15_4544_4555_56, runcase15_4544_4555_57, runcase15_4544_4555_58, runcase15_4544_4555_59, runcase15_4544_4555_60, runcase15_4544_4555_61, runcase15_4544_4555_62, runcase15_4544_4555_63, runcase15_4544_4555_64, runcase15_4544_4555_65, runcase15_4544_4555_66, runcase15_4544_4555_67]

private theorem case15_4544_4555 : Excluded 15 ⟨4,5,4,4⟩ ⟨5,5,5,3⟩ :=
  reject (i:=3) (j:=3) (six:=index1565) (seven:=index1575)
    (by decide) (by decide) mem_index1565 mem_index1575 proofcase15_4544_4555

private theorem proofcase15_4544_4556 : scan 15 ⟨4,5,4,4⟩ ⟨5,5,6,0⟩ index1565 index1576 = true := by decide +kernel

private theorem case15_4544_4556 : Excluded 15 ⟨4,5,4,4⟩ ⟨5,5,6,0⟩ :=
  reject (i:=3) (j:=0) (six:=index1565) (seven:=index1576)
    (by decide) (by decide) mem_index1565 mem_index1576 proofcase15_4544_4556

private theorem proofcase15_4544_4564 : scan 15 ⟨4,5,4,4⟩ ⟨5,6,4,0⟩ index1566 index1574 = true := by decide +kernel

private theorem case15_4544_4564 : Excluded 15 ⟨4,5,4,4⟩ ⟨5,6,4,0⟩ :=
  reject (i:=0) (j:=2) (six:=index1566) (seven:=index1574)
    (by decide) (by decide) mem_index1566 mem_index1574 proofcase15_4544_4564

private theorem proofcase15_4544_4565 : scan 15 ⟨4,5,4,4⟩ ⟨5,6,5,0⟩ index1566 index1575 = true := by decide +kernel

private theorem case15_4544_4565 : Excluded 15 ⟨4,5,4,4⟩ ⟨5,6,5,0⟩ :=
  reject (i:=0) (j:=3) (six:=index1566) (seven:=index1575)
    (by decide) (by decide) mem_index1566 mem_index1575 proofcase15_4544_4565

private theorem vec15_4544 (s : Shape) (h : s ∈ shapes 15 ⟨4,5,4,4⟩) : Excluded 15 ⟨4,5,4,4⟩ s := by
  change s ∈ [⟨4,5,5,1⟩, ⟨4,5,6,0⟩, ⟨4,6,5,0⟩, ⟨5,4,5,1⟩, ⟨5,4,6,0⟩, ⟨5,5,4,1⟩, ⟨5,5,5,3⟩, ⟨5,5,6,0⟩, ⟨5,6,4,0⟩, ⟨5,6,5,0⟩] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case15_4544_4455
  · exact case15_4544_4456
  · exact case15_4544_4465
  · exact case15_4544_4545
  · exact case15_4544_4546
  · exact case15_4544_4554
  · exact case15_4544_4555
  · exact case15_4544_4556
  · exact case15_4544_4564
  · exact case15_4544_4565

private theorem proofcase15_5363_4555 : scan 15 ⟨5,3,6,3⟩ ⟨5,5,5,1⟩ index1565 index1575 = true := by decide +kernel

private theorem case15_5363_4555 : Excluded 15 ⟨5,3,6,3⟩ ⟨5,5,5,1⟩ :=
  reject (i:=3) (j:=3) (six:=index1565) (seven:=index1575)
    (by decide) (by decide) mem_index1565 mem_index1575 proofcase15_5363_4555

private theorem vec15_5363 (s : Shape) (h : s ∈ shapes 15 ⟨5,3,6,3⟩) : Excluded 15 ⟨5,3,6,3⟩ s := by
  change s ∈ [⟨5,5,5,1⟩] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact case15_5363_4555

theorem degree15 (v : Quad) (hv : v ∈ targets 15) (s : Shape) (hs : s ∈ shapes 15 v) :
    Excluded 15 v s := by
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · exact vec15_3545 _ hs
  · exact vec15_4544 _ hs
  · exact vec15_5363 _ hs

end Erdos699.Peaks.Eight.Quint.Geo.High
