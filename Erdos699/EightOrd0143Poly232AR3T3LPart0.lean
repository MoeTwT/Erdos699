module

public import Erdos699.EightOrd0143Poly232AR3T3LEdges

/-!
# Rows 0 through 46 for form A, table L, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL33_45 : Nat :=
  fastBlock! L 23500 66 3 3 45 2 vL33_47

private theorem pL33_45 :
    Nodes.pack ((L.drop 45).take 2) 23500 66 3 3 vL33_47 = vL33_45 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_45 (next : Nodes.pack (L.drop 47) 23500 66 3 3 0 = vL33_47) : Nodes.pack (L.drop 45) 23500 66 3 3 0 = vL33_45 :=
  Nodes.suffix (start := 45) (count := 2) next pL33_45

private noncomputable def vL33_42 : Nat :=
  fastBlock! L 23500 66 3 3 42 3 vL33_45

private theorem pL33_42 :
    Nodes.pack ((L.drop 42).take 3) 23500 66 3 3 vL33_45 = vL33_42 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_42 (next : Nodes.pack (L.drop 47) 23500 66 3 3 0 = vL33_47) : Nodes.pack (L.drop 42) 23500 66 3 3 0 = vL33_42 :=
  Nodes.suffix (start := 42) (count := 3) (qL33_45 next) pL33_42

private noncomputable def vL33_39 : Nat :=
  fastBlock! L 23500 66 3 3 39 3 vL33_42

private theorem pL33_39 :
    Nodes.pack ((L.drop 39).take 3) 23500 66 3 3 vL33_42 = vL33_39 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_39 (next : Nodes.pack (L.drop 47) 23500 66 3 3 0 = vL33_47) : Nodes.pack (L.drop 39) 23500 66 3 3 0 = vL33_39 :=
  Nodes.suffix (start := 39) (count := 3) (qL33_42 next) pL33_39

private noncomputable def vL33_36 : Nat :=
  fastBlock! L 23500 66 3 3 36 3 vL33_39

private theorem pL33_36 :
    Nodes.pack ((L.drop 36).take 3) 23500 66 3 3 vL33_39 = vL33_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_36 (next : Nodes.pack (L.drop 47) 23500 66 3 3 0 = vL33_47) : Nodes.pack (L.drop 36) 23500 66 3 3 0 = vL33_36 :=
  Nodes.suffix (start := 36) (count := 3) (qL33_39 next) pL33_36

private noncomputable def vL33_33 : Nat :=
  fastBlock! L 23500 66 3 3 33 3 vL33_36

private theorem pL33_33 :
    Nodes.pack ((L.drop 33).take 3) 23500 66 3 3 vL33_36 = vL33_33 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_33 (next : Nodes.pack (L.drop 47) 23500 66 3 3 0 = vL33_47) : Nodes.pack (L.drop 33) 23500 66 3 3 0 = vL33_33 :=
  Nodes.suffix (start := 33) (count := 3) (qL33_36 next) pL33_33

private noncomputable def vL33_30 : Nat :=
  fastBlock! L 23500 66 3 3 30 3 vL33_33

private theorem pL33_30 :
    Nodes.pack ((L.drop 30).take 3) 23500 66 3 3 vL33_33 = vL33_30 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_30 (next : Nodes.pack (L.drop 47) 23500 66 3 3 0 = vL33_47) : Nodes.pack (L.drop 30) 23500 66 3 3 0 = vL33_30 :=
  Nodes.suffix (start := 30) (count := 3) (qL33_33 next) pL33_30

private noncomputable def vL33_27 : Nat :=
  fastBlock! L 23500 66 3 3 27 3 vL33_30

private theorem pL33_27 :
    Nodes.pack ((L.drop 27).take 3) 23500 66 3 3 vL33_30 = vL33_27 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_27 (next : Nodes.pack (L.drop 47) 23500 66 3 3 0 = vL33_47) : Nodes.pack (L.drop 27) 23500 66 3 3 0 = vL33_27 :=
  Nodes.suffix (start := 27) (count := 3) (qL33_30 next) pL33_27

private noncomputable def vL33_24 : Nat :=
  fastBlock! L 23500 66 3 3 24 3 vL33_27

private theorem pL33_24 :
    Nodes.pack ((L.drop 24).take 3) 23500 66 3 3 vL33_27 = vL33_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_24 (next : Nodes.pack (L.drop 47) 23500 66 3 3 0 = vL33_47) : Nodes.pack (L.drop 24) 23500 66 3 3 0 = vL33_24 :=
  Nodes.suffix (start := 24) (count := 3) (qL33_27 next) pL33_24

private noncomputable def vL33_21 : Nat :=
  fastBlock! L 23500 66 3 3 21 3 vL33_24

private theorem pL33_21 :
    Nodes.pack ((L.drop 21).take 3) 23500 66 3 3 vL33_24 = vL33_21 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_21 (next : Nodes.pack (L.drop 47) 23500 66 3 3 0 = vL33_47) : Nodes.pack (L.drop 21) 23500 66 3 3 0 = vL33_21 :=
  Nodes.suffix (start := 21) (count := 3) (qL33_24 next) pL33_21

private noncomputable def vL33_18 : Nat :=
  fastBlock! L 23500 66 3 3 18 3 vL33_21

private theorem pL33_18 :
    Nodes.pack ((L.drop 18).take 3) 23500 66 3 3 vL33_21 = vL33_18 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_18 (next : Nodes.pack (L.drop 47) 23500 66 3 3 0 = vL33_47) : Nodes.pack (L.drop 18) 23500 66 3 3 0 = vL33_18 :=
  Nodes.suffix (start := 18) (count := 3) (qL33_21 next) pL33_18

private noncomputable def vL33_15 : Nat :=
  fastBlock! L 23500 66 3 3 15 3 vL33_18

private theorem pL33_15 :
    Nodes.pack ((L.drop 15).take 3) 23500 66 3 3 vL33_18 = vL33_15 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_15 (next : Nodes.pack (L.drop 47) 23500 66 3 3 0 = vL33_47) : Nodes.pack (L.drop 15) 23500 66 3 3 0 = vL33_15 :=
  Nodes.suffix (start := 15) (count := 3) (qL33_18 next) pL33_15

private noncomputable def vL33_12 : Nat :=
  fastBlock! L 23500 66 3 3 12 3 vL33_15

private theorem pL33_12 :
    Nodes.pack ((L.drop 12).take 3) 23500 66 3 3 vL33_15 = vL33_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_12 (next : Nodes.pack (L.drop 47) 23500 66 3 3 0 = vL33_47) : Nodes.pack (L.drop 12) 23500 66 3 3 0 = vL33_12 :=
  Nodes.suffix (start := 12) (count := 3) (qL33_15 next) pL33_12

private noncomputable def vL33_9 : Nat :=
  fastBlock! L 23500 66 3 3 9 3 vL33_12

private theorem pL33_9 :
    Nodes.pack ((L.drop 9).take 3) 23500 66 3 3 vL33_12 = vL33_9 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_9 (next : Nodes.pack (L.drop 47) 23500 66 3 3 0 = vL33_47) : Nodes.pack (L.drop 9) 23500 66 3 3 0 = vL33_9 :=
  Nodes.suffix (start := 9) (count := 3) (qL33_12 next) pL33_9

private noncomputable def vL33_6 : Nat :=
  fastBlock! L 23500 66 3 3 6 3 vL33_9

private theorem pL33_6 :
    Nodes.pack ((L.drop 6).take 3) 23500 66 3 3 vL33_9 = vL33_6 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_6 (next : Nodes.pack (L.drop 47) 23500 66 3 3 0 = vL33_47) : Nodes.pack (L.drop 6) 23500 66 3 3 0 = vL33_6 :=
  Nodes.suffix (start := 6) (count := 3) (qL33_9 next) pL33_6

private noncomputable def vL33_3 : Nat :=
  fastBlock! L 23500 66 3 3 3 3 vL33_6

private theorem pL33_3 :
    Nodes.pack ((L.drop 3).take 3) 23500 66 3 3 vL33_6 = vL33_3 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_3 (next : Nodes.pack (L.drop 47) 23500 66 3 3 0 = vL33_47) : Nodes.pack (L.drop 3) 23500 66 3 3 0 = vL33_3 :=
  Nodes.suffix (start := 3) (count := 3) (qL33_6 next) pL33_3

private theorem pL33_0 :
    Nodes.pack (L.take 3) 23500 66 3 3 vL33_3 = vL33_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL33_0 (next : Nodes.pack (L.drop 47) 23500 66 3 3 0 = vL33_47) : Nodes.pack L 23500 66 3 3 0 = vL33_0 :=
  Nodes.first (count := 3) (qL33_3 next) pL33_0

end Erdos699.Peaks.Eight.Ord0143.P232
