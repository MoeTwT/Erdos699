module

public import Erdos699.EightHighScan
public import Erdos699.EightHighIndex1465
public import Erdos699.EightHighIndex1475
public import Erdos699.EightHighIndex1476
public import Erdos699.EightHighIndex1466
public import Erdos699.EightHighIndex1464
public import Erdos699.EightHighIndex1474

/-! # Free support patterns in degree 14 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

private def second14_0 : List Row :=
  [⟨1,2,3,4,4,0,0,0⟩,⟨1,2,4,3,4,0,0,0⟩,⟨1,2,4,4,3,0,0,0⟩,⟨1,3,2,4,4,0,0,0⟩,⟨1,3,3,3,4,0,0,0⟩,⟨1,3,3,4,3,0,0,0⟩,⟨1,3,4,2,4,0,0,0⟩,⟨1,3,4,3,3,0,0,0⟩,⟨1,3,4,4,2,0,0,0⟩,⟨1,4,2,3,4,0,0,0⟩,⟨1,4,2,4,3,0,0,0⟩,⟨1,4,3,2,4,0,0,0⟩]

private def second14_1 : List Row :=
  [⟨1,4,3,3,3,0,0,0⟩,⟨1,4,3,4,2,0,0,0⟩,⟨1,4,4,2,3,0,0,0⟩,⟨1,4,4,3,2,0,0,0⟩,⟨2,1,3,4,4,0,0,0⟩,⟨2,1,4,3,4,0,0,0⟩,⟨2,1,4,4,3,0,0,0⟩,⟨2,2,2,4,4,0,0,0⟩,⟨2,2,3,3,4,0,0,0⟩,⟨2,2,3,4,3,0,0,0⟩,⟨2,2,4,2,4,0,0,0⟩,⟨2,2,4,3,3,0,0,0⟩]

private def second14_2 : List Row :=
  [⟨2,2,4,4,2,0,0,0⟩,⟨2,3,1,4,4,0,0,0⟩,⟨2,3,2,3,4,0,0,0⟩,⟨2,3,2,4,3,0,0,0⟩,⟨2,3,3,2,4,0,0,0⟩,⟨2,3,3,3,3,0,0,0⟩,⟨2,3,3,4,2,0,0,0⟩,⟨2,3,4,1,4,0,0,0⟩,⟨2,3,4,2,3,0,0,0⟩,⟨2,3,4,3,2,0,0,0⟩,⟨2,3,4,4,1,0,0,0⟩,⟨2,4,1,3,4,0,0,0⟩]

private def second14_3 : List Row :=
  [⟨2,4,1,4,3,0,0,0⟩,⟨2,4,2,2,4,0,0,0⟩,⟨2,4,2,3,3,0,0,0⟩,⟨2,4,2,4,2,0,0,0⟩,⟨2,4,3,1,4,0,0,0⟩,⟨2,4,3,2,3,0,0,0⟩,⟨2,4,3,3,2,0,0,0⟩,⟨2,4,3,4,1,0,0,0⟩,⟨2,4,4,1,3,0,0,0⟩,⟨2,4,4,2,2,0,0,0⟩,⟨2,4,4,3,1,0,0,0⟩,⟨3,1,2,4,4,0,0,0⟩]

private def second14_4 : List Row :=
  [⟨3,1,3,3,4,0,0,0⟩,⟨3,1,3,4,3,0,0,0⟩,⟨3,1,4,2,4,0,0,0⟩,⟨3,1,4,3,3,0,0,0⟩,⟨3,1,4,4,2,0,0,0⟩,⟨3,2,1,4,4,0,0,0⟩,⟨3,2,2,3,4,0,0,0⟩,⟨3,2,2,4,3,0,0,0⟩,⟨3,2,3,2,4,0,0,0⟩,⟨3,2,3,3,3,0,0,0⟩,⟨3,2,3,4,2,0,0,0⟩,⟨3,2,4,1,4,0,0,0⟩]

private def second14_5 : List Row :=
  [⟨3,2,4,2,3,0,0,0⟩,⟨3,2,4,3,2,0,0,0⟩,⟨3,2,4,4,1,0,0,0⟩,⟨3,3,1,3,4,0,0,0⟩,⟨3,3,1,4,3,0,0,0⟩,⟨3,3,2,2,4,0,0,0⟩,⟨3,3,2,3,3,0,0,0⟩,⟨3,3,2,4,2,0,0,0⟩,⟨3,3,3,1,4,0,0,0⟩,⟨3,3,3,2,3,0,0,0⟩,⟨3,3,3,3,2,0,0,0⟩,⟨3,3,3,4,1,0,0,0⟩]

private def second14_6 : List Row :=
  [⟨3,3,4,1,3,0,0,0⟩,⟨3,3,4,2,2,0,0,0⟩,⟨3,3,4,3,1,0,0,0⟩,⟨3,4,1,2,4,0,0,0⟩,⟨3,4,1,3,3,0,0,0⟩,⟨3,4,1,4,2,0,0,0⟩,⟨3,4,2,1,4,0,0,0⟩,⟨3,4,2,2,3,0,0,0⟩,⟨3,4,2,3,2,0,0,0⟩,⟨3,4,2,4,1,0,0,0⟩,⟨3,4,3,1,3,0,0,0⟩,⟨3,4,3,2,2,0,0,0⟩]

private def second14_7 : List Row :=
  [⟨3,4,3,3,1,0,0,0⟩,⟨3,4,4,1,2,0,0,0⟩,⟨3,4,4,2,1,0,0,0⟩,⟨4,1,2,3,4,0,0,0⟩,⟨4,1,2,4,3,0,0,0⟩,⟨4,1,3,2,4,0,0,0⟩,⟨4,1,3,3,3,0,0,0⟩,⟨4,1,3,4,2,0,0,0⟩,⟨4,1,4,2,3,0,0,0⟩,⟨4,1,4,3,2,0,0,0⟩,⟨4,2,1,3,4,0,0,0⟩,⟨4,2,1,4,3,0,0,0⟩]

private def second14_8 : List Row :=
  [⟨4,2,2,2,4,0,0,0⟩,⟨4,2,2,3,3,0,0,0⟩,⟨4,2,2,4,2,0,0,0⟩,⟨4,2,3,1,4,0,0,0⟩,⟨4,2,3,2,3,0,0,0⟩,⟨4,2,3,3,2,0,0,0⟩,⟨4,2,3,4,1,0,0,0⟩,⟨4,2,4,1,3,0,0,0⟩,⟨4,2,4,2,2,0,0,0⟩,⟨4,2,4,3,1,0,0,0⟩,⟨4,3,1,2,4,0,0,0⟩,⟨4,3,1,3,3,0,0,0⟩]

private def second14_9 : List Row :=
  [⟨4,3,1,4,2,0,0,0⟩,⟨4,3,2,1,4,0,0,0⟩,⟨4,3,2,2,3,0,0,0⟩,⟨4,3,2,3,2,0,0,0⟩,⟨4,3,2,4,1,0,0,0⟩,⟨4,3,3,1,3,0,0,0⟩,⟨4,3,3,2,2,0,0,0⟩,⟨4,3,3,3,1,0,0,0⟩,⟨4,3,4,1,2,0,0,0⟩,⟨4,3,4,2,1,0,0,0⟩,⟨4,4,1,2,3,0,0,0⟩,⟨4,4,1,3,2,0,0,0⟩]

private def second14_10 : List Row :=
  [⟨4,4,2,1,3,0,0,0⟩,⟨4,4,2,2,2,0,0,0⟩,⟨4,4,2,3,1,0,0,0⟩,⟨4,4,3,1,2,0,0,0⟩,⟨4,4,3,2,1,0,0,0⟩]

private theorem splitB14 : rowList 14 4 5 2 =
    second14_0 ++ second14_1 ++ second14_2 ++ second14_3 ++ second14_4 ++ second14_5 ++ second14_6 ++ second14_7 ++ second14_8 ++ second14_9 ++ second14_10 := by decide +kernel

private theorem runcase14_3445_4455_0 : testA 14 ⟨3,4,4,5⟩ ⟨4,5,5,1⟩ index1465 index1475 ⟨2,4,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4455_1 : testA 14 ⟨3,4,4,5⟩ ⟨4,5,5,1⟩ index1465 index1475 ⟨3,3,3,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4455_2 : testA 14 ⟨3,4,4,5⟩ ⟨4,5,5,1⟩ index1465 index1475 ⟨3,3,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4455_3 : testA 14 ⟨3,4,4,5⟩ ⟨4,5,5,1⟩ index1465 index1475 ⟨3,3,5,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4455_4 : testA 14 ⟨3,4,4,5⟩ ⟨4,5,5,1⟩ index1465 index1475 ⟨3,4,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4455_5 : testA 14 ⟨3,4,4,5⟩ ⟨4,5,5,1⟩ index1465 index1475 ⟨3,4,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4455_6 : testA 14 ⟨3,4,4,5⟩ ⟨4,5,5,1⟩ index1465 index1475 ⟨3,5,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4455_7 : testA 14 ⟨3,4,4,5⟩ ⟨4,5,5,1⟩ index1465 index1475 ⟨4,2,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4455_8 : testA 14 ⟨3,4,4,5⟩ ⟨4,5,5,1⟩ index1465 index1475 ⟨4,3,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4455_9 : testA 14 ⟨3,4,4,5⟩ ⟨4,5,5,1⟩ index1465 index1475 ⟨4,3,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4455_10 : testA 14 ⟨3,4,4,5⟩ ⟨4,5,5,1⟩ index1465 index1475 ⟨4,4,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4455_11 : testA 14 ⟨3,4,4,5⟩ ⟨4,5,5,1⟩ index1465 index1475 ⟨4,4,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4455_12 : testA 14 ⟨3,4,4,5⟩ ⟨4,5,5,1⟩ index1465 index1475 ⟨4,4,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4455_13 : testA 14 ⟨3,4,4,5⟩ ⟨4,5,5,1⟩ index1465 index1475 ⟨5,3,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem proofcase14_3445_4455 : scan 14 ⟨3,4,4,5⟩ ⟨4,5,5,1⟩ index1465 index1475 = true := by
  have h : rowList 14 3 4 1 = [⟨2,4,4,4,0,0,0,0⟩,⟨3,3,3,5,0,0,0,0⟩,⟨3,3,4,4,0,0,0,0⟩,⟨3,3,5,3,0,0,0,0⟩,⟨3,4,3,4,0,0,0,0⟩,⟨3,4,4,3,0,0,0,0⟩,⟨3,5,3,3,0,0,0,0⟩,⟨4,2,4,4,0,0,0,0⟩,⟨4,3,3,4,0,0,0,0⟩,⟨4,3,4,3,0,0,0,0⟩,⟨4,4,2,4,0,0,0,0⟩,⟨4,4,3,3,0,0,0,0⟩,⟨4,4,4,2,0,0,0,0⟩,⟨5,3,3,3,0,0,0,0⟩] := by decide +kernel
  unfold scan
  rw [h]
  simp only [List.all_cons,List.all_nil,Bool.true_and,runcase14_3445_4455_0, runcase14_3445_4455_1, runcase14_3445_4455_2, runcase14_3445_4455_3, runcase14_3445_4455_4, runcase14_3445_4455_5, runcase14_3445_4455_6, runcase14_3445_4455_7, runcase14_3445_4455_8, runcase14_3445_4455_9, runcase14_3445_4455_10, runcase14_3445_4455_11, runcase14_3445_4455_12, runcase14_3445_4455_13]

private theorem case14_3445_4455 : Excluded 14 ⟨3,4,4,5⟩ ⟨4,5,5,1⟩ :=
  reject (i:=2) (j:=2) (six:=index1465) (seven:=index1475)
    (by decide) (by decide) mem_index1465 mem_index1475 proofcase14_3445_4455

private theorem runcase14_3445_4456_0 : testA 14 ⟨3,4,4,5⟩ ⟨4,5,6,0⟩ index1465 index1476 ⟨3,3,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4456_1 : testA 14 ⟨3,4,4,5⟩ ⟨4,5,6,0⟩ index1465 index1476 ⟨3,4,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4456_2 : testA 14 ⟨3,4,4,5⟩ ⟨4,5,6,0⟩ index1465 index1476 ⟨3,4,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4456_3 : testA 14 ⟨3,4,4,5⟩ ⟨4,5,6,0⟩ index1465 index1476 ⟨4,3,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4456_4 : testA 14 ⟨3,4,4,5⟩ ⟨4,5,6,0⟩ index1465 index1476 ⟨4,3,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4456_5 : testA 14 ⟨3,4,4,5⟩ ⟨4,5,6,0⟩ index1465 index1476 ⟨4,4,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem proofcase14_3445_4456 : scan 14 ⟨3,4,4,5⟩ ⟨4,5,6,0⟩ index1465 index1476 = true := by
  have h : rowList 14 3 4 0 = [⟨3,3,4,4,0,0,0,0⟩,⟨3,4,3,4,0,0,0,0⟩,⟨3,4,4,3,0,0,0,0⟩,⟨4,3,3,4,0,0,0,0⟩,⟨4,3,4,3,0,0,0,0⟩,⟨4,4,3,3,0,0,0,0⟩] := by decide +kernel
  unfold scan
  rw [h]
  simp only [List.all_cons,List.all_nil,Bool.true_and,runcase14_3445_4456_0, runcase14_3445_4456_1, runcase14_3445_4456_2, runcase14_3445_4456_3, runcase14_3445_4456_4, runcase14_3445_4456_5]

private theorem case14_3445_4456 : Excluded 14 ⟨3,4,4,5⟩ ⟨4,5,6,0⟩ :=
  reject (i:=2) (j:=0) (six:=index1465) (seven:=index1476)
    (by decide) (by decide) mem_index1465 mem_index1476 proofcase14_3445_4456

private theorem runcase14_3445_4465_0 : testA 14 ⟨3,4,4,5⟩ ⟨4,6,5,0⟩ index1466 index1475 ⟨3,3,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4465_1 : testA 14 ⟨3,4,4,5⟩ ⟨4,6,5,0⟩ index1466 index1475 ⟨3,4,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4465_2 : testA 14 ⟨3,4,4,5⟩ ⟨4,6,5,0⟩ index1466 index1475 ⟨3,4,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4465_3 : testA 14 ⟨3,4,4,5⟩ ⟨4,6,5,0⟩ index1466 index1475 ⟨4,3,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4465_4 : testA 14 ⟨3,4,4,5⟩ ⟨4,6,5,0⟩ index1466 index1475 ⟨4,3,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4465_5 : testA 14 ⟨3,4,4,5⟩ ⟨4,6,5,0⟩ index1466 index1475 ⟨4,4,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem proofcase14_3445_4465 : scan 14 ⟨3,4,4,5⟩ ⟨4,6,5,0⟩ index1466 index1475 = true := by
  have h : rowList 14 3 4 0 = [⟨3,3,4,4,0,0,0,0⟩,⟨3,4,3,4,0,0,0,0⟩,⟨3,4,4,3,0,0,0,0⟩,⟨4,3,3,4,0,0,0,0⟩,⟨4,3,4,3,0,0,0,0⟩,⟨4,4,3,3,0,0,0,0⟩] := by decide +kernel
  unfold scan
  rw [h]
  simp only [List.all_cons,List.all_nil,Bool.true_and,runcase14_3445_4465_0, runcase14_3445_4465_1, runcase14_3445_4465_2, runcase14_3445_4465_3, runcase14_3445_4465_4, runcase14_3445_4465_5]

private theorem case14_3445_4465 : Excluded 14 ⟨3,4,4,5⟩ ⟨4,6,5,0⟩ :=
  reject (i:=0) (j:=2) (six:=index1466) (seven:=index1475)
    (by decide) (by decide) mem_index1466 mem_index1475 proofcase14_3445_4465

private theorem runcase14_3445_4545_0 : testA 14 ⟨3,4,4,5⟩ ⟨5,4,5,1⟩ index1464 index1475 ⟨2,4,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4545_1 : testA 14 ⟨3,4,4,5⟩ ⟨5,4,5,1⟩ index1464 index1475 ⟨3,3,3,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4545_2 : testA 14 ⟨3,4,4,5⟩ ⟨5,4,5,1⟩ index1464 index1475 ⟨3,3,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4545_3 : testA 14 ⟨3,4,4,5⟩ ⟨5,4,5,1⟩ index1464 index1475 ⟨3,3,5,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4545_4 : testA 14 ⟨3,4,4,5⟩ ⟨5,4,5,1⟩ index1464 index1475 ⟨3,4,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4545_5 : testA 14 ⟨3,4,4,5⟩ ⟨5,4,5,1⟩ index1464 index1475 ⟨3,4,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4545_6 : testA 14 ⟨3,4,4,5⟩ ⟨5,4,5,1⟩ index1464 index1475 ⟨3,5,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4545_7 : testA 14 ⟨3,4,4,5⟩ ⟨5,4,5,1⟩ index1464 index1475 ⟨4,2,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4545_8 : testA 14 ⟨3,4,4,5⟩ ⟨5,4,5,1⟩ index1464 index1475 ⟨4,3,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4545_9 : testA 14 ⟨3,4,4,5⟩ ⟨5,4,5,1⟩ index1464 index1475 ⟨4,3,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4545_10 : testA 14 ⟨3,4,4,5⟩ ⟨5,4,5,1⟩ index1464 index1475 ⟨4,4,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4545_11 : testA 14 ⟨3,4,4,5⟩ ⟨5,4,5,1⟩ index1464 index1475 ⟨4,4,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4545_12 : testA 14 ⟨3,4,4,5⟩ ⟨5,4,5,1⟩ index1464 index1475 ⟨4,4,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4545_13 : testA 14 ⟨3,4,4,5⟩ ⟨5,4,5,1⟩ index1464 index1475 ⟨5,3,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem proofcase14_3445_4545 : scan 14 ⟨3,4,4,5⟩ ⟨5,4,5,1⟩ index1464 index1475 = true := by
  have h : rowList 14 3 4 1 = [⟨2,4,4,4,0,0,0,0⟩,⟨3,3,3,5,0,0,0,0⟩,⟨3,3,4,4,0,0,0,0⟩,⟨3,3,5,3,0,0,0,0⟩,⟨3,4,3,4,0,0,0,0⟩,⟨3,4,4,3,0,0,0,0⟩,⟨3,5,3,3,0,0,0,0⟩,⟨4,2,4,4,0,0,0,0⟩,⟨4,3,3,4,0,0,0,0⟩,⟨4,3,4,3,0,0,0,0⟩,⟨4,4,2,4,0,0,0,0⟩,⟨4,4,3,3,0,0,0,0⟩,⟨4,4,4,2,0,0,0,0⟩,⟨5,3,3,3,0,0,0,0⟩] := by decide +kernel
  unfold scan
  rw [h]
  simp only [List.all_cons,List.all_nil,Bool.true_and,runcase14_3445_4545_0, runcase14_3445_4545_1, runcase14_3445_4545_2, runcase14_3445_4545_3, runcase14_3445_4545_4, runcase14_3445_4545_5, runcase14_3445_4545_6, runcase14_3445_4545_7, runcase14_3445_4545_8, runcase14_3445_4545_9, runcase14_3445_4545_10, runcase14_3445_4545_11, runcase14_3445_4545_12, runcase14_3445_4545_13]

private theorem case14_3445_4545 : Excluded 14 ⟨3,4,4,5⟩ ⟨5,4,5,1⟩ :=
  reject (i:=1) (j:=2) (six:=index1464) (seven:=index1475)
    (by decide) (by decide) mem_index1464 mem_index1475 proofcase14_3445_4545

private theorem proofcase14_3445_4546 : scan 14 ⟨3,4,4,5⟩ ⟨5,4,6,0⟩ index1464 index1476 = true := by decide +kernel

private theorem case14_3445_4546 : Excluded 14 ⟨3,4,4,5⟩ ⟨5,4,6,0⟩ :=
  reject (i:=1) (j:=0) (six:=index1464) (seven:=index1476)
    (by decide) (by decide) mem_index1464 mem_index1476 proofcase14_3445_4546

private theorem runcase14_3445_4554_0 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,4,1⟩ index1465 index1474 ⟨2,4,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4554_1 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,4,1⟩ index1465 index1474 ⟨3,3,3,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4554_2 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,4,1⟩ index1465 index1474 ⟨3,3,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4554_3 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,4,1⟩ index1465 index1474 ⟨3,3,5,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4554_4 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,4,1⟩ index1465 index1474 ⟨3,4,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4554_5 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,4,1⟩ index1465 index1474 ⟨3,4,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4554_6 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,4,1⟩ index1465 index1474 ⟨3,5,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4554_7 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,4,1⟩ index1465 index1474 ⟨4,2,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4554_8 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,4,1⟩ index1465 index1474 ⟨4,3,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4554_9 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,4,1⟩ index1465 index1474 ⟨4,3,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4554_10 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,4,1⟩ index1465 index1474 ⟨4,4,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4554_11 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,4,1⟩ index1465 index1474 ⟨4,4,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4554_12 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,4,1⟩ index1465 index1474 ⟨4,4,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4554_13 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,4,1⟩ index1465 index1474 ⟨5,3,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem proofcase14_3445_4554 : scan 14 ⟨3,4,4,5⟩ ⟨5,5,4,1⟩ index1465 index1474 = true := by
  have h : rowList 14 3 4 1 = [⟨2,4,4,4,0,0,0,0⟩,⟨3,3,3,5,0,0,0,0⟩,⟨3,3,4,4,0,0,0,0⟩,⟨3,3,5,3,0,0,0,0⟩,⟨3,4,3,4,0,0,0,0⟩,⟨3,4,4,3,0,0,0,0⟩,⟨3,5,3,3,0,0,0,0⟩,⟨4,2,4,4,0,0,0,0⟩,⟨4,3,3,4,0,0,0,0⟩,⟨4,3,4,3,0,0,0,0⟩,⟨4,4,2,4,0,0,0,0⟩,⟨4,4,3,3,0,0,0,0⟩,⟨4,4,4,2,0,0,0,0⟩,⟨5,3,3,3,0,0,0,0⟩] := by decide +kernel
  unfold scan
  rw [h]
  simp only [List.all_cons,List.all_nil,Bool.true_and,runcase14_3445_4554_0, runcase14_3445_4554_1, runcase14_3445_4554_2, runcase14_3445_4554_3, runcase14_3445_4554_4, runcase14_3445_4554_5, runcase14_3445_4554_6, runcase14_3445_4554_7, runcase14_3445_4554_8, runcase14_3445_4554_9, runcase14_3445_4554_10, runcase14_3445_4554_11, runcase14_3445_4554_12, runcase14_3445_4554_13]

private theorem case14_3445_4554 : Excluded 14 ⟨3,4,4,5⟩ ⟨5,5,4,1⟩ :=
  reject (i:=2) (j:=1) (six:=index1465) (seven:=index1474)
    (by decide) (by decide) mem_index1465 mem_index1474 proofcase14_3445_4554

private theorem runcase14_3445_4555_0 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨2,3,4,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_1 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨2,3,5,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_2 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨2,4,3,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_3 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨2,4,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_4 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨2,4,5,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_5 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨2,5,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_6 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨2,5,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_7 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨3,2,4,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_8 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨3,2,5,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_9 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨3,3,3,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_10_part0 :
    second14_0.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,3,4,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_10_part1 :
    second14_1.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,3,4,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_10_part2 :
    second14_2.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,3,4,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_10_part3 :
    second14_3.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,3,4,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_10_part4 :
    second14_4.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,3,4,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_10_part5 :
    second14_5.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,3,4,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_10_part6 :
    second14_6.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,3,4,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_10_part7 :
    second14_7.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,3,4,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_10_part8 :
    second14_8.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,3,4,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_10_part9 :
    second14_9.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,3,4,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_10_part10 :
    second14_10.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,3,4,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_10 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨3,3,4,4,0,0,0,0⟩ = true := by
  change (rowList 14 4 5 2).all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,3,4,4,0,0,0,0⟩ 2) = true
  rw [splitB14]
  simp only [List.all_append,Bool.true_and,runcase14_3445_4555_10_part0, runcase14_3445_4555_10_part1, runcase14_3445_4555_10_part2, runcase14_3445_4555_10_part3, runcase14_3445_4555_10_part4, runcase14_3445_4555_10_part5, runcase14_3445_4555_10_part6, runcase14_3445_4555_10_part7, runcase14_3445_4555_10_part8, runcase14_3445_4555_10_part9, runcase14_3445_4555_10_part10]

private theorem runcase14_3445_4555_11 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨3,3,5,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_12 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨3,4,2,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_13_part0 :
    second14_0.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,3,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_13_part1 :
    second14_1.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,3,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_13_part2 :
    second14_2.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,3,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_13_part3 :
    second14_3.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,3,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_13_part4 :
    second14_4.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,3,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_13_part5 :
    second14_5.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,3,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_13_part6 :
    second14_6.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,3,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_13_part7 :
    second14_7.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,3,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_13_part8 :
    second14_8.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,3,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_13_part9 :
    second14_9.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,3,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_13_part10 :
    second14_10.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,3,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_13 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨3,4,3,4,0,0,0,0⟩ = true := by
  change (rowList 14 4 5 2).all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,3,4,0,0,0,0⟩ 2) = true
  rw [splitB14]
  simp only [List.all_append,Bool.true_and,runcase14_3445_4555_13_part0, runcase14_3445_4555_13_part1, runcase14_3445_4555_13_part2, runcase14_3445_4555_13_part3, runcase14_3445_4555_13_part4, runcase14_3445_4555_13_part5, runcase14_3445_4555_13_part6, runcase14_3445_4555_13_part7, runcase14_3445_4555_13_part8, runcase14_3445_4555_13_part9, runcase14_3445_4555_13_part10]

private theorem runcase14_3445_4555_14_part0 :
    second14_0.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,4,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_14_part1 :
    second14_1.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,4,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_14_part2 :
    second14_2.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,4,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_14_part3 :
    second14_3.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,4,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_14_part4 :
    second14_4.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,4,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_14_part5 :
    second14_5.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,4,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_14_part6 :
    second14_6.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,4,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_14_part7 :
    second14_7.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,4,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_14_part8 :
    second14_8.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,4,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_14_part9 :
    second14_9.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,4,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_14_part10 :
    second14_10.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,4,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_14 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨3,4,4,3,0,0,0,0⟩ = true := by
  change (rowList 14 4 5 2).all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨3,4,4,3,0,0,0,0⟩ 2) = true
  rw [splitB14]
  simp only [List.all_append,Bool.true_and,runcase14_3445_4555_14_part0, runcase14_3445_4555_14_part1, runcase14_3445_4555_14_part2, runcase14_3445_4555_14_part3, runcase14_3445_4555_14_part4, runcase14_3445_4555_14_part5, runcase14_3445_4555_14_part6, runcase14_3445_4555_14_part7, runcase14_3445_4555_14_part8, runcase14_3445_4555_14_part9, runcase14_3445_4555_14_part10]

private theorem runcase14_3445_4555_15 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨3,4,5,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_16 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨3,5,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_17 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨3,5,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_18 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨3,5,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_19 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨4,2,3,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_20 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨4,2,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_21 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨4,2,5,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_22 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨4,3,2,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_23_part0 :
    second14_0.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,3,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_23_part1 :
    second14_1.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,3,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_23_part2 :
    second14_2.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,3,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_23_part3 :
    second14_3.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,3,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_23_part4 :
    second14_4.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,3,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_23_part5 :
    second14_5.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,3,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_23_part6 :
    second14_6.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,3,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_23_part7 :
    second14_7.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,3,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_23_part8 :
    second14_8.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,3,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_23_part9 :
    second14_9.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,3,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_23_part10 :
    second14_10.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,3,4,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_23 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨4,3,3,4,0,0,0,0⟩ = true := by
  change (rowList 14 4 5 2).all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,3,4,0,0,0,0⟩ 2) = true
  rw [splitB14]
  simp only [List.all_append,Bool.true_and,runcase14_3445_4555_23_part0, runcase14_3445_4555_23_part1, runcase14_3445_4555_23_part2, runcase14_3445_4555_23_part3, runcase14_3445_4555_23_part4, runcase14_3445_4555_23_part5, runcase14_3445_4555_23_part6, runcase14_3445_4555_23_part7, runcase14_3445_4555_23_part8, runcase14_3445_4555_23_part9, runcase14_3445_4555_23_part10]

private theorem runcase14_3445_4555_24_part0 :
    second14_0.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,4,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_24_part1 :
    second14_1.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,4,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_24_part2 :
    second14_2.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,4,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_24_part3 :
    second14_3.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,4,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_24_part4 :
    second14_4.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,4,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_24_part5 :
    second14_5.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,4,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_24_part6 :
    second14_6.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,4,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_24_part7 :
    second14_7.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,4,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_24_part8 :
    second14_8.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,4,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_24_part9 :
    second14_9.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,4,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_24_part10 :
    second14_10.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,4,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_24 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨4,3,4,3,0,0,0,0⟩ = true := by
  change (rowList 14 4 5 2).all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,3,4,3,0,0,0,0⟩ 2) = true
  rw [splitB14]
  simp only [List.all_append,Bool.true_and,runcase14_3445_4555_24_part0, runcase14_3445_4555_24_part1, runcase14_3445_4555_24_part2, runcase14_3445_4555_24_part3, runcase14_3445_4555_24_part4, runcase14_3445_4555_24_part5, runcase14_3445_4555_24_part6, runcase14_3445_4555_24_part7, runcase14_3445_4555_24_part8, runcase14_3445_4555_24_part9, runcase14_3445_4555_24_part10]

private theorem runcase14_3445_4555_25 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨4,3,5,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_26 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨4,4,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_27_part0 :
    second14_0.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,4,3,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_27_part1 :
    second14_1.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,4,3,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_27_part2 :
    second14_2.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,4,3,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_27_part3 :
    second14_3.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,4,3,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_27_part4 :
    second14_4.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,4,3,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_27_part5 :
    second14_5.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,4,3,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_27_part6 :
    second14_6.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,4,3,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_27_part7 :
    second14_7.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,4,3,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_27_part8 :
    second14_8.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,4,3,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_27_part9 :
    second14_9.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,4,3,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_27_part10 :
    second14_10.all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,4,3,3,0,0,0,0⟩ 2) = true := by decide +kernel

private theorem runcase14_3445_4555_27 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨4,4,3,3,0,0,0,0⟩ = true := by
  change (rowList 14 4 5 2).all (testB 14 ⟨3,4,4,5⟩ index1465 index1475 ⟨4,4,3,3,0,0,0,0⟩ 2) = true
  rw [splitB14]
  simp only [List.all_append,Bool.true_and,runcase14_3445_4555_27_part0, runcase14_3445_4555_27_part1, runcase14_3445_4555_27_part2, runcase14_3445_4555_27_part3, runcase14_3445_4555_27_part4, runcase14_3445_4555_27_part5, runcase14_3445_4555_27_part6, runcase14_3445_4555_27_part7, runcase14_3445_4555_27_part8, runcase14_3445_4555_27_part9, runcase14_3445_4555_27_part10]

private theorem runcase14_3445_4555_28 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨4,4,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_29 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨4,5,2,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_30 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨4,5,3,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_31 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨5,2,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_32 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨5,2,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_33 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨5,3,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_34 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨5,3,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_35 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨5,3,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_36 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨5,4,2,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4555_37 : testA 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 ⟨5,4,3,2,0,0,0,0⟩ = true := by decide +kernel

private theorem proofcase14_3445_4555 : scan 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ index1465 index1475 = true := by
  have h : rowList 14 3 4 2 = [⟨2,3,4,5,0,0,0,0⟩,⟨2,3,5,4,0,0,0,0⟩,⟨2,4,3,5,0,0,0,0⟩,⟨2,4,4,4,0,0,0,0⟩,⟨2,4,5,3,0,0,0,0⟩,⟨2,5,3,4,0,0,0,0⟩,⟨2,5,4,3,0,0,0,0⟩,⟨3,2,4,5,0,0,0,0⟩,⟨3,2,5,4,0,0,0,0⟩,⟨3,3,3,5,0,0,0,0⟩,⟨3,3,4,4,0,0,0,0⟩,⟨3,3,5,3,0,0,0,0⟩,⟨3,4,2,5,0,0,0,0⟩,⟨3,4,3,4,0,0,0,0⟩,⟨3,4,4,3,0,0,0,0⟩,⟨3,4,5,2,0,0,0,0⟩,⟨3,5,2,4,0,0,0,0⟩,⟨3,5,3,3,0,0,0,0⟩,⟨3,5,4,2,0,0,0,0⟩,⟨4,2,3,5,0,0,0,0⟩,⟨4,2,4,4,0,0,0,0⟩,⟨4,2,5,3,0,0,0,0⟩,⟨4,3,2,5,0,0,0,0⟩,⟨4,3,3,4,0,0,0,0⟩,⟨4,3,4,3,0,0,0,0⟩,⟨4,3,5,2,0,0,0,0⟩,⟨4,4,2,4,0,0,0,0⟩,⟨4,4,3,3,0,0,0,0⟩,⟨4,4,4,2,0,0,0,0⟩,⟨4,5,2,3,0,0,0,0⟩,⟨4,5,3,2,0,0,0,0⟩,⟨5,2,3,4,0,0,0,0⟩,⟨5,2,4,3,0,0,0,0⟩,⟨5,3,2,4,0,0,0,0⟩,⟨5,3,3,3,0,0,0,0⟩,⟨5,3,4,2,0,0,0,0⟩,⟨5,4,2,3,0,0,0,0⟩,⟨5,4,3,2,0,0,0,0⟩] := by decide +kernel
  unfold scan
  rw [h]
  simp only [List.all_cons,List.all_nil,Bool.true_and,runcase14_3445_4555_0, runcase14_3445_4555_1, runcase14_3445_4555_2, runcase14_3445_4555_3, runcase14_3445_4555_4, runcase14_3445_4555_5, runcase14_3445_4555_6, runcase14_3445_4555_7, runcase14_3445_4555_8, runcase14_3445_4555_9, runcase14_3445_4555_10, runcase14_3445_4555_11, runcase14_3445_4555_12, runcase14_3445_4555_13, runcase14_3445_4555_14, runcase14_3445_4555_15, runcase14_3445_4555_16, runcase14_3445_4555_17, runcase14_3445_4555_18, runcase14_3445_4555_19, runcase14_3445_4555_20, runcase14_3445_4555_21, runcase14_3445_4555_22, runcase14_3445_4555_23, runcase14_3445_4555_24, runcase14_3445_4555_25, runcase14_3445_4555_26, runcase14_3445_4555_27, runcase14_3445_4555_28, runcase14_3445_4555_29, runcase14_3445_4555_30, runcase14_3445_4555_31, runcase14_3445_4555_32, runcase14_3445_4555_33, runcase14_3445_4555_34, runcase14_3445_4555_35, runcase14_3445_4555_36, runcase14_3445_4555_37]

private theorem case14_3445_4555 : Excluded 14 ⟨3,4,4,5⟩ ⟨5,5,5,2⟩ :=
  reject (i:=2) (j:=2) (six:=index1465) (seven:=index1475)
    (by decide) (by decide) mem_index1465 mem_index1475 proofcase14_3445_4555

private theorem runcase14_3445_4564_0 : testA 14 ⟨3,4,4,5⟩ ⟨5,6,4,0⟩ index1466 index1474 ⟨3,3,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4564_1 : testA 14 ⟨3,4,4,5⟩ ⟨5,6,4,0⟩ index1466 index1474 ⟨3,4,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4564_2 : testA 14 ⟨3,4,4,5⟩ ⟨5,6,4,0⟩ index1466 index1474 ⟨3,4,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4564_3 : testA 14 ⟨3,4,4,5⟩ ⟨5,6,4,0⟩ index1466 index1474 ⟨4,3,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4564_4 : testA 14 ⟨3,4,4,5⟩ ⟨5,6,4,0⟩ index1466 index1474 ⟨4,3,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_3445_4564_5 : testA 14 ⟨3,4,4,5⟩ ⟨5,6,4,0⟩ index1466 index1474 ⟨4,4,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem proofcase14_3445_4564 : scan 14 ⟨3,4,4,5⟩ ⟨5,6,4,0⟩ index1466 index1474 = true := by
  have h : rowList 14 3 4 0 = [⟨3,3,4,4,0,0,0,0⟩,⟨3,4,3,4,0,0,0,0⟩,⟨3,4,4,3,0,0,0,0⟩,⟨4,3,3,4,0,0,0,0⟩,⟨4,3,4,3,0,0,0,0⟩,⟨4,4,3,3,0,0,0,0⟩] := by decide +kernel
  unfold scan
  rw [h]
  simp only [List.all_cons,List.all_nil,Bool.true_and,runcase14_3445_4564_0, runcase14_3445_4564_1, runcase14_3445_4564_2, runcase14_3445_4564_3, runcase14_3445_4564_4, runcase14_3445_4564_5]

private theorem case14_3445_4564 : Excluded 14 ⟨3,4,4,5⟩ ⟨5,6,4,0⟩ :=
  reject (i:=0) (j:=1) (six:=index1466) (seven:=index1474)
    (by decide) (by decide) mem_index1466 mem_index1474 proofcase14_3445_4564

private theorem vec14_3445 (s : Shape) (h : s ∈ shapes 14 ⟨3,4,4,5⟩) : Excluded 14 ⟨3,4,4,5⟩ s := by
  change s ∈ [⟨4,5,5,1⟩, ⟨4,5,6,0⟩, ⟨4,6,5,0⟩, ⟨5,4,5,1⟩, ⟨5,4,6,0⟩, ⟨5,5,4,1⟩, ⟨5,5,5,2⟩, ⟨5,6,4,0⟩] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case14_3445_4455
  · exact case14_3445_4456
  · exact case14_3445_4465
  · exact case14_3445_4545
  · exact case14_3445_4546
  · exact case14_3445_4554
  · exact case14_3445_4555
  · exact case14_3445_4564

private theorem proofcase14_4444_4455 : scan 14 ⟨4,4,4,4⟩ ⟨4,5,5,0⟩ index1465 index1475 = true := by decide +kernel

private theorem case14_4444_4455 : Excluded 14 ⟨4,4,4,4⟩ ⟨4,5,5,0⟩ :=
  reject (i:=2) (j:=2) (six:=index1465) (seven:=index1475)
    (by decide) (by decide) mem_index1465 mem_index1475 proofcase14_4444_4455

private theorem proofcase14_4444_4545 : scan 14 ⟨4,4,4,4⟩ ⟨5,4,5,0⟩ index1464 index1475 = true := by decide +kernel

private theorem case14_4444_4545 : Excluded 14 ⟨4,4,4,4⟩ ⟨5,4,5,0⟩ :=
  reject (i:=1) (j:=2) (six:=index1464) (seven:=index1475)
    (by decide) (by decide) mem_index1464 mem_index1475 proofcase14_4444_4545

private theorem proofcase14_4444_4554 : scan 14 ⟨4,4,4,4⟩ ⟨5,5,4,0⟩ index1465 index1474 = true := by decide +kernel

private theorem case14_4444_4554 : Excluded 14 ⟨4,4,4,4⟩ ⟨5,5,4,0⟩ :=
  reject (i:=2) (j:=1) (six:=index1465) (seven:=index1474)
    (by decide) (by decide) mem_index1465 mem_index1474 proofcase14_4444_4554

private theorem runcase14_4444_4555_0 : testA 14 ⟨4,4,4,4⟩ ⟨5,5,5,1⟩ index1465 index1475 ⟨2,4,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_4444_4555_1 : testA 14 ⟨4,4,4,4⟩ ⟨5,5,5,1⟩ index1465 index1475 ⟨3,3,3,5,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_4444_4555_2 : testA 14 ⟨4,4,4,4⟩ ⟨5,5,5,1⟩ index1465 index1475 ⟨3,3,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_4444_4555_3 : testA 14 ⟨4,4,4,4⟩ ⟨5,5,5,1⟩ index1465 index1475 ⟨3,3,5,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_4444_4555_4 : testA 14 ⟨4,4,4,4⟩ ⟨5,5,5,1⟩ index1465 index1475 ⟨3,4,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_4444_4555_5 : testA 14 ⟨4,4,4,4⟩ ⟨5,5,5,1⟩ index1465 index1475 ⟨3,4,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_4444_4555_6 : testA 14 ⟨4,4,4,4⟩ ⟨5,5,5,1⟩ index1465 index1475 ⟨3,5,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_4444_4555_7 : testA 14 ⟨4,4,4,4⟩ ⟨5,5,5,1⟩ index1465 index1475 ⟨4,2,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_4444_4555_8 : testA 14 ⟨4,4,4,4⟩ ⟨5,5,5,1⟩ index1465 index1475 ⟨4,3,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_4444_4555_9 : testA 14 ⟨4,4,4,4⟩ ⟨5,5,5,1⟩ index1465 index1475 ⟨4,3,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_4444_4555_10 : testA 14 ⟨4,4,4,4⟩ ⟨5,5,5,1⟩ index1465 index1475 ⟨4,4,2,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_4444_4555_11 : testA 14 ⟨4,4,4,4⟩ ⟨5,5,5,1⟩ index1465 index1475 ⟨4,4,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_4444_4555_12 : testA 14 ⟨4,4,4,4⟩ ⟨5,5,5,1⟩ index1465 index1475 ⟨4,4,4,2,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_4444_4555_13 : testA 14 ⟨4,4,4,4⟩ ⟨5,5,5,1⟩ index1465 index1475 ⟨5,3,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem proofcase14_4444_4555 : scan 14 ⟨4,4,4,4⟩ ⟨5,5,5,1⟩ index1465 index1475 = true := by
  have h : rowList 14 3 4 1 = [⟨2,4,4,4,0,0,0,0⟩,⟨3,3,3,5,0,0,0,0⟩,⟨3,3,4,4,0,0,0,0⟩,⟨3,3,5,3,0,0,0,0⟩,⟨3,4,3,4,0,0,0,0⟩,⟨3,4,4,3,0,0,0,0⟩,⟨3,5,3,3,0,0,0,0⟩,⟨4,2,4,4,0,0,0,0⟩,⟨4,3,3,4,0,0,0,0⟩,⟨4,3,4,3,0,0,0,0⟩,⟨4,4,2,4,0,0,0,0⟩,⟨4,4,3,3,0,0,0,0⟩,⟨4,4,4,2,0,0,0,0⟩,⟨5,3,3,3,0,0,0,0⟩] := by decide +kernel
  unfold scan
  rw [h]
  simp only [List.all_cons,List.all_nil,Bool.true_and,runcase14_4444_4555_0, runcase14_4444_4555_1, runcase14_4444_4555_2, runcase14_4444_4555_3, runcase14_4444_4555_4, runcase14_4444_4555_5, runcase14_4444_4555_6, runcase14_4444_4555_7, runcase14_4444_4555_8, runcase14_4444_4555_9, runcase14_4444_4555_10, runcase14_4444_4555_11, runcase14_4444_4555_12, runcase14_4444_4555_13]

private theorem case14_4444_4555 : Excluded 14 ⟨4,4,4,4⟩ ⟨5,5,5,1⟩ :=
  reject (i:=2) (j:=2) (six:=index1465) (seven:=index1475)
    (by decide) (by decide) mem_index1465 mem_index1475 proofcase14_4444_4555

private theorem proofcase14_4444_4556 : scan 14 ⟨4,4,4,4⟩ ⟨5,5,6,0⟩ index1465 index1476 = true := by decide +kernel

private theorem case14_4444_4556 : Excluded 14 ⟨4,4,4,4⟩ ⟨5,5,6,0⟩ :=
  reject (i:=2) (j:=0) (six:=index1465) (seven:=index1476)
    (by decide) (by decide) mem_index1465 mem_index1476 proofcase14_4444_4556

private theorem runcase14_4444_4565_0 : testA 14 ⟨4,4,4,4⟩ ⟨5,6,5,0⟩ index1466 index1475 ⟨3,3,4,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_4444_4565_1 : testA 14 ⟨4,4,4,4⟩ ⟨5,6,5,0⟩ index1466 index1475 ⟨3,4,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_4444_4565_2 : testA 14 ⟨4,4,4,4⟩ ⟨5,6,5,0⟩ index1466 index1475 ⟨3,4,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_4444_4565_3 : testA 14 ⟨4,4,4,4⟩ ⟨5,6,5,0⟩ index1466 index1475 ⟨4,3,3,4,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_4444_4565_4 : testA 14 ⟨4,4,4,4⟩ ⟨5,6,5,0⟩ index1466 index1475 ⟨4,3,4,3,0,0,0,0⟩ = true := by decide +kernel

private theorem runcase14_4444_4565_5 : testA 14 ⟨4,4,4,4⟩ ⟨5,6,5,0⟩ index1466 index1475 ⟨4,4,3,3,0,0,0,0⟩ = true := by decide +kernel

private theorem proofcase14_4444_4565 : scan 14 ⟨4,4,4,4⟩ ⟨5,6,5,0⟩ index1466 index1475 = true := by
  have h : rowList 14 3 4 0 = [⟨3,3,4,4,0,0,0,0⟩,⟨3,4,3,4,0,0,0,0⟩,⟨3,4,4,3,0,0,0,0⟩,⟨4,3,3,4,0,0,0,0⟩,⟨4,3,4,3,0,0,0,0⟩,⟨4,4,3,3,0,0,0,0⟩] := by decide +kernel
  unfold scan
  rw [h]
  simp only [List.all_cons,List.all_nil,Bool.true_and,runcase14_4444_4565_0, runcase14_4444_4565_1, runcase14_4444_4565_2, runcase14_4444_4565_3, runcase14_4444_4565_4, runcase14_4444_4565_5]

private theorem case14_4444_4565 : Excluded 14 ⟨4,4,4,4⟩ ⟨5,6,5,0⟩ :=
  reject (i:=0) (j:=2) (six:=index1466) (seven:=index1475)
    (by decide) (by decide) mem_index1466 mem_index1475 proofcase14_4444_4565

private theorem vec14_4444 (s : Shape) (h : s ∈ shapes 14 ⟨4,4,4,4⟩) : Excluded 14 ⟨4,4,4,4⟩ s := by
  change s ∈ [⟨4,5,5,0⟩, ⟨5,4,5,0⟩, ⟨5,5,4,0⟩, ⟨5,5,5,1⟩, ⟨5,5,6,0⟩, ⟨5,6,5,0⟩] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact case14_4444_4455
  · exact case14_4444_4545
  · exact case14_4444_4554
  · exact case14_4444_4555
  · exact case14_4444_4556
  · exact case14_4444_4565

private theorem vec14_5362 (s : Shape) (h : s ∈ shapes 14 ⟨5,3,6,2⟩) : Excluded 14 ⟨5,3,6,2⟩ s := by
  change s ∈ ([] : List Shape) at h
  contradiction

theorem degree14 (v : Quad) (hv : v ∈ targets 14) (s : Shape) (hs : s ∈ shapes 14 v) :
    Excluded 14 v s := by
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · exact vec14_3445 _ hs
  · exact vec14_4444 _ hs
  · exact vec14_5362 _ hs

end Erdos699.Peaks.Eight.Quint.Geo.High
