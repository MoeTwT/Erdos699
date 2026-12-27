module

public import Erdos699.EightOrd0143Poly232AR3T3REdges

/-!
# Rows 0 through 46 for form A, table R, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR33_45 : Nat :=
  fastBlock! R 23500 66 3 3 45 2 vR33_47

private theorem pR33_45 :
    Nodes.pack ((R.drop 45).take 2) 23500 66 3 3 vR33_47 = vR33_45 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_45 (next : Nodes.pack (R.drop 47) 23500 66 3 3 0 = vR33_47) : Nodes.pack (R.drop 45) 23500 66 3 3 0 = vR33_45 :=
  Nodes.suffix (start := 45) (count := 2) next pR33_45

private noncomputable def vR33_42 : Nat :=
  fastBlock! R 23500 66 3 3 42 3 vR33_45

private theorem pR33_42 :
    Nodes.pack ((R.drop 42).take 3) 23500 66 3 3 vR33_45 = vR33_42 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_42 (next : Nodes.pack (R.drop 47) 23500 66 3 3 0 = vR33_47) : Nodes.pack (R.drop 42) 23500 66 3 3 0 = vR33_42 :=
  Nodes.suffix (start := 42) (count := 3) (qR33_45 next) pR33_42

private noncomputable def vR33_39 : Nat :=
  fastBlock! R 23500 66 3 3 39 3 vR33_42

private theorem pR33_39 :
    Nodes.pack ((R.drop 39).take 3) 23500 66 3 3 vR33_42 = vR33_39 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_39 (next : Nodes.pack (R.drop 47) 23500 66 3 3 0 = vR33_47) : Nodes.pack (R.drop 39) 23500 66 3 3 0 = vR33_39 :=
  Nodes.suffix (start := 39) (count := 3) (qR33_42 next) pR33_39

private noncomputable def vR33_36 : Nat :=
  fastBlock! R 23500 66 3 3 36 3 vR33_39

private theorem pR33_36 :
    Nodes.pack ((R.drop 36).take 3) 23500 66 3 3 vR33_39 = vR33_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_36 (next : Nodes.pack (R.drop 47) 23500 66 3 3 0 = vR33_47) : Nodes.pack (R.drop 36) 23500 66 3 3 0 = vR33_36 :=
  Nodes.suffix (start := 36) (count := 3) (qR33_39 next) pR33_36

private noncomputable def vR33_33 : Nat :=
  fastBlock! R 23500 66 3 3 33 3 vR33_36

private theorem pR33_33 :
    Nodes.pack ((R.drop 33).take 3) 23500 66 3 3 vR33_36 = vR33_33 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_33 (next : Nodes.pack (R.drop 47) 23500 66 3 3 0 = vR33_47) : Nodes.pack (R.drop 33) 23500 66 3 3 0 = vR33_33 :=
  Nodes.suffix (start := 33) (count := 3) (qR33_36 next) pR33_33

private noncomputable def vR33_30 : Nat :=
  fastBlock! R 23500 66 3 3 30 3 vR33_33

private theorem pR33_30 :
    Nodes.pack ((R.drop 30).take 3) 23500 66 3 3 vR33_33 = vR33_30 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_30 (next : Nodes.pack (R.drop 47) 23500 66 3 3 0 = vR33_47) : Nodes.pack (R.drop 30) 23500 66 3 3 0 = vR33_30 :=
  Nodes.suffix (start := 30) (count := 3) (qR33_33 next) pR33_30

private noncomputable def vR33_27 : Nat :=
  fastBlock! R 23500 66 3 3 27 3 vR33_30

private theorem pR33_27 :
    Nodes.pack ((R.drop 27).take 3) 23500 66 3 3 vR33_30 = vR33_27 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_27 (next : Nodes.pack (R.drop 47) 23500 66 3 3 0 = vR33_47) : Nodes.pack (R.drop 27) 23500 66 3 3 0 = vR33_27 :=
  Nodes.suffix (start := 27) (count := 3) (qR33_30 next) pR33_27

private noncomputable def vR33_24 : Nat :=
  fastBlock! R 23500 66 3 3 24 3 vR33_27

private theorem pR33_24 :
    Nodes.pack ((R.drop 24).take 3) 23500 66 3 3 vR33_27 = vR33_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_24 (next : Nodes.pack (R.drop 47) 23500 66 3 3 0 = vR33_47) : Nodes.pack (R.drop 24) 23500 66 3 3 0 = vR33_24 :=
  Nodes.suffix (start := 24) (count := 3) (qR33_27 next) pR33_24

private noncomputable def vR33_21 : Nat :=
  fastBlock! R 23500 66 3 3 21 3 vR33_24

private theorem pR33_21 :
    Nodes.pack ((R.drop 21).take 3) 23500 66 3 3 vR33_24 = vR33_21 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_21 (next : Nodes.pack (R.drop 47) 23500 66 3 3 0 = vR33_47) : Nodes.pack (R.drop 21) 23500 66 3 3 0 = vR33_21 :=
  Nodes.suffix (start := 21) (count := 3) (qR33_24 next) pR33_21

private noncomputable def vR33_18 : Nat :=
  fastBlock! R 23500 66 3 3 18 3 vR33_21

private theorem pR33_18 :
    Nodes.pack ((R.drop 18).take 3) 23500 66 3 3 vR33_21 = vR33_18 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_18 (next : Nodes.pack (R.drop 47) 23500 66 3 3 0 = vR33_47) : Nodes.pack (R.drop 18) 23500 66 3 3 0 = vR33_18 :=
  Nodes.suffix (start := 18) (count := 3) (qR33_21 next) pR33_18

private noncomputable def vR33_15 : Nat :=
  fastBlock! R 23500 66 3 3 15 3 vR33_18

private theorem pR33_15 :
    Nodes.pack ((R.drop 15).take 3) 23500 66 3 3 vR33_18 = vR33_15 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_15 (next : Nodes.pack (R.drop 47) 23500 66 3 3 0 = vR33_47) : Nodes.pack (R.drop 15) 23500 66 3 3 0 = vR33_15 :=
  Nodes.suffix (start := 15) (count := 3) (qR33_18 next) pR33_15

private noncomputable def vR33_12 : Nat :=
  fastBlock! R 23500 66 3 3 12 3 vR33_15

private theorem pR33_12 :
    Nodes.pack ((R.drop 12).take 3) 23500 66 3 3 vR33_15 = vR33_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_12 (next : Nodes.pack (R.drop 47) 23500 66 3 3 0 = vR33_47) : Nodes.pack (R.drop 12) 23500 66 3 3 0 = vR33_12 :=
  Nodes.suffix (start := 12) (count := 3) (qR33_15 next) pR33_12

private noncomputable def vR33_9 : Nat :=
  fastBlock! R 23500 66 3 3 9 3 vR33_12

private theorem pR33_9 :
    Nodes.pack ((R.drop 9).take 3) 23500 66 3 3 vR33_12 = vR33_9 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_9 (next : Nodes.pack (R.drop 47) 23500 66 3 3 0 = vR33_47) : Nodes.pack (R.drop 9) 23500 66 3 3 0 = vR33_9 :=
  Nodes.suffix (start := 9) (count := 3) (qR33_12 next) pR33_9

private noncomputable def vR33_6 : Nat :=
  fastBlock! R 23500 66 3 3 6 3 vR33_9

private theorem pR33_6 :
    Nodes.pack ((R.drop 6).take 3) 23500 66 3 3 vR33_9 = vR33_6 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_6 (next : Nodes.pack (R.drop 47) 23500 66 3 3 0 = vR33_47) : Nodes.pack (R.drop 6) 23500 66 3 3 0 = vR33_6 :=
  Nodes.suffix (start := 6) (count := 3) (qR33_9 next) pR33_6

private noncomputable def vR33_3 : Nat :=
  fastBlock! R 23500 66 3 3 3 3 vR33_6

private theorem pR33_3 :
    Nodes.pack ((R.drop 3).take 3) 23500 66 3 3 vR33_6 = vR33_3 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_3 (next : Nodes.pack (R.drop 47) 23500 66 3 3 0 = vR33_47) : Nodes.pack (R.drop 3) 23500 66 3 3 0 = vR33_3 :=
  Nodes.suffix (start := 3) (count := 3) (qR33_6 next) pR33_3

private theorem pR33_0 :
    Nodes.pack (R.take 3) 23500 66 3 3 vR33_3 = vR33_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR33_0 (next : Nodes.pack (R.drop 47) 23500 66 3 3 0 = vR33_47) : Nodes.pack R 23500 66 3 3 0 = vR33_0 :=
  Nodes.first (count := 3) (qR33_3 next) pR33_0

end Erdos699.Peaks.Eight.Ord0143.P232
