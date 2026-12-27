module

public import Erdos699.EightOrd0143Poly232AR1T1LEdges

/-!
# Rows 0 through 38 for form A, table L, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL11_36 : Nat :=
  fastBlock! L 23500 76 1 1 36 3 vL11_39

private theorem pL11_36 :
    Nodes.pack ((L.drop 36).take 3) 23500 76 1 1 vL11_39 = vL11_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_36 (next : Nodes.pack (L.drop 39) 23500 76 1 1 0 = vL11_39) : Nodes.pack (L.drop 36) 23500 76 1 1 0 = vL11_36 :=
  Nodes.suffix (start := 36) (count := 3) next pL11_36

private noncomputable def vL11_33 : Nat :=
  fastBlock! L 23500 76 1 1 33 3 vL11_36

private theorem pL11_33 :
    Nodes.pack ((L.drop 33).take 3) 23500 76 1 1 vL11_36 = vL11_33 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_33 (next : Nodes.pack (L.drop 39) 23500 76 1 1 0 = vL11_39) : Nodes.pack (L.drop 33) 23500 76 1 1 0 = vL11_33 :=
  Nodes.suffix (start := 33) (count := 3) (qL11_36 next) pL11_33

private noncomputable def vL11_30 : Nat :=
  fastBlock! L 23500 76 1 1 30 3 vL11_33

private theorem pL11_30 :
    Nodes.pack ((L.drop 30).take 3) 23500 76 1 1 vL11_33 = vL11_30 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_30 (next : Nodes.pack (L.drop 39) 23500 76 1 1 0 = vL11_39) : Nodes.pack (L.drop 30) 23500 76 1 1 0 = vL11_30 :=
  Nodes.suffix (start := 30) (count := 3) (qL11_33 next) pL11_30

private noncomputable def vL11_27 : Nat :=
  fastBlock! L 23500 76 1 1 27 3 vL11_30

private theorem pL11_27 :
    Nodes.pack ((L.drop 27).take 3) 23500 76 1 1 vL11_30 = vL11_27 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_27 (next : Nodes.pack (L.drop 39) 23500 76 1 1 0 = vL11_39) : Nodes.pack (L.drop 27) 23500 76 1 1 0 = vL11_27 :=
  Nodes.suffix (start := 27) (count := 3) (qL11_30 next) pL11_27

private noncomputable def vL11_24 : Nat :=
  fastBlock! L 23500 76 1 1 24 3 vL11_27

private theorem pL11_24 :
    Nodes.pack ((L.drop 24).take 3) 23500 76 1 1 vL11_27 = vL11_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_24 (next : Nodes.pack (L.drop 39) 23500 76 1 1 0 = vL11_39) : Nodes.pack (L.drop 24) 23500 76 1 1 0 = vL11_24 :=
  Nodes.suffix (start := 24) (count := 3) (qL11_27 next) pL11_24

private noncomputable def vL11_21 : Nat :=
  fastBlock! L 23500 76 1 1 21 3 vL11_24

private theorem pL11_21 :
    Nodes.pack ((L.drop 21).take 3) 23500 76 1 1 vL11_24 = vL11_21 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_21 (next : Nodes.pack (L.drop 39) 23500 76 1 1 0 = vL11_39) : Nodes.pack (L.drop 21) 23500 76 1 1 0 = vL11_21 :=
  Nodes.suffix (start := 21) (count := 3) (qL11_24 next) pL11_21

private noncomputable def vL11_18 : Nat :=
  fastBlock! L 23500 76 1 1 18 3 vL11_21

private theorem pL11_18 :
    Nodes.pack ((L.drop 18).take 3) 23500 76 1 1 vL11_21 = vL11_18 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_18 (next : Nodes.pack (L.drop 39) 23500 76 1 1 0 = vL11_39) : Nodes.pack (L.drop 18) 23500 76 1 1 0 = vL11_18 :=
  Nodes.suffix (start := 18) (count := 3) (qL11_21 next) pL11_18

private noncomputable def vL11_15 : Nat :=
  fastBlock! L 23500 76 1 1 15 3 vL11_18

private theorem pL11_15 :
    Nodes.pack ((L.drop 15).take 3) 23500 76 1 1 vL11_18 = vL11_15 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_15 (next : Nodes.pack (L.drop 39) 23500 76 1 1 0 = vL11_39) : Nodes.pack (L.drop 15) 23500 76 1 1 0 = vL11_15 :=
  Nodes.suffix (start := 15) (count := 3) (qL11_18 next) pL11_15

private noncomputable def vL11_12 : Nat :=
  fastBlock! L 23500 76 1 1 12 3 vL11_15

private theorem pL11_12 :
    Nodes.pack ((L.drop 12).take 3) 23500 76 1 1 vL11_15 = vL11_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_12 (next : Nodes.pack (L.drop 39) 23500 76 1 1 0 = vL11_39) : Nodes.pack (L.drop 12) 23500 76 1 1 0 = vL11_12 :=
  Nodes.suffix (start := 12) (count := 3) (qL11_15 next) pL11_12

private noncomputable def vL11_9 : Nat :=
  fastBlock! L 23500 76 1 1 9 3 vL11_12

private theorem pL11_9 :
    Nodes.pack ((L.drop 9).take 3) 23500 76 1 1 vL11_12 = vL11_9 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_9 (next : Nodes.pack (L.drop 39) 23500 76 1 1 0 = vL11_39) : Nodes.pack (L.drop 9) 23500 76 1 1 0 = vL11_9 :=
  Nodes.suffix (start := 9) (count := 3) (qL11_12 next) pL11_9

private noncomputable def vL11_6 : Nat :=
  fastBlock! L 23500 76 1 1 6 3 vL11_9

private theorem pL11_6 :
    Nodes.pack ((L.drop 6).take 3) 23500 76 1 1 vL11_9 = vL11_6 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_6 (next : Nodes.pack (L.drop 39) 23500 76 1 1 0 = vL11_39) : Nodes.pack (L.drop 6) 23500 76 1 1 0 = vL11_6 :=
  Nodes.suffix (start := 6) (count := 3) (qL11_9 next) pL11_6

private noncomputable def vL11_3 : Nat :=
  fastBlock! L 23500 76 1 1 3 3 vL11_6

private theorem pL11_3 :
    Nodes.pack ((L.drop 3).take 3) 23500 76 1 1 vL11_6 = vL11_3 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_3 (next : Nodes.pack (L.drop 39) 23500 76 1 1 0 = vL11_39) : Nodes.pack (L.drop 3) 23500 76 1 1 0 = vL11_3 :=
  Nodes.suffix (start := 3) (count := 3) (qL11_6 next) pL11_3

private theorem pL11_0 :
    Nodes.pack (L.take 3) 23500 76 1 1 vL11_3 = vL11_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL11_0 (next : Nodes.pack (L.drop 39) 23500 76 1 1 0 = vL11_39) : Nodes.pack L 23500 76 1 1 0 = vL11_0 :=
  Nodes.first (count := 3) (qL11_3 next) pL11_0

end Erdos699.Peaks.Eight.Ord0143.P232
