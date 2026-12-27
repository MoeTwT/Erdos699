module

public import Erdos699.EightOrd0143Poly232AR0T2LEdges

/-!
# Rows 0 through 38 for form A, table L, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL02_36 : Nat :=
  fastBlock! L 23500 78 0 2 36 3 vL02_39

private theorem pL02_36 :
    Nodes.pack ((L.drop 36).take 3) 23500 78 0 2 vL02_39 = vL02_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_36 (next : Nodes.pack (L.drop 39) 23500 78 0 2 0 = vL02_39) : Nodes.pack (L.drop 36) 23500 78 0 2 0 = vL02_36 :=
  Nodes.suffix (start := 36) (count := 3) next pL02_36

private noncomputable def vL02_33 : Nat :=
  fastBlock! L 23500 78 0 2 33 3 vL02_36

private theorem pL02_33 :
    Nodes.pack ((L.drop 33).take 3) 23500 78 0 2 vL02_36 = vL02_33 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_33 (next : Nodes.pack (L.drop 39) 23500 78 0 2 0 = vL02_39) : Nodes.pack (L.drop 33) 23500 78 0 2 0 = vL02_33 :=
  Nodes.suffix (start := 33) (count := 3) (qL02_36 next) pL02_33

private noncomputable def vL02_30 : Nat :=
  fastBlock! L 23500 78 0 2 30 3 vL02_33

private theorem pL02_30 :
    Nodes.pack ((L.drop 30).take 3) 23500 78 0 2 vL02_33 = vL02_30 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_30 (next : Nodes.pack (L.drop 39) 23500 78 0 2 0 = vL02_39) : Nodes.pack (L.drop 30) 23500 78 0 2 0 = vL02_30 :=
  Nodes.suffix (start := 30) (count := 3) (qL02_33 next) pL02_30

private noncomputable def vL02_27 : Nat :=
  fastBlock! L 23500 78 0 2 27 3 vL02_30

private theorem pL02_27 :
    Nodes.pack ((L.drop 27).take 3) 23500 78 0 2 vL02_30 = vL02_27 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_27 (next : Nodes.pack (L.drop 39) 23500 78 0 2 0 = vL02_39) : Nodes.pack (L.drop 27) 23500 78 0 2 0 = vL02_27 :=
  Nodes.suffix (start := 27) (count := 3) (qL02_30 next) pL02_27

private noncomputable def vL02_24 : Nat :=
  fastBlock! L 23500 78 0 2 24 3 vL02_27

private theorem pL02_24 :
    Nodes.pack ((L.drop 24).take 3) 23500 78 0 2 vL02_27 = vL02_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_24 (next : Nodes.pack (L.drop 39) 23500 78 0 2 0 = vL02_39) : Nodes.pack (L.drop 24) 23500 78 0 2 0 = vL02_24 :=
  Nodes.suffix (start := 24) (count := 3) (qL02_27 next) pL02_24

private noncomputable def vL02_21 : Nat :=
  fastBlock! L 23500 78 0 2 21 3 vL02_24

private theorem pL02_21 :
    Nodes.pack ((L.drop 21).take 3) 23500 78 0 2 vL02_24 = vL02_21 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_21 (next : Nodes.pack (L.drop 39) 23500 78 0 2 0 = vL02_39) : Nodes.pack (L.drop 21) 23500 78 0 2 0 = vL02_21 :=
  Nodes.suffix (start := 21) (count := 3) (qL02_24 next) pL02_21

private noncomputable def vL02_18 : Nat :=
  fastBlock! L 23500 78 0 2 18 3 vL02_21

private theorem pL02_18 :
    Nodes.pack ((L.drop 18).take 3) 23500 78 0 2 vL02_21 = vL02_18 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_18 (next : Nodes.pack (L.drop 39) 23500 78 0 2 0 = vL02_39) : Nodes.pack (L.drop 18) 23500 78 0 2 0 = vL02_18 :=
  Nodes.suffix (start := 18) (count := 3) (qL02_21 next) pL02_18

private noncomputable def vL02_15 : Nat :=
  fastBlock! L 23500 78 0 2 15 3 vL02_18

private theorem pL02_15 :
    Nodes.pack ((L.drop 15).take 3) 23500 78 0 2 vL02_18 = vL02_15 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_15 (next : Nodes.pack (L.drop 39) 23500 78 0 2 0 = vL02_39) : Nodes.pack (L.drop 15) 23500 78 0 2 0 = vL02_15 :=
  Nodes.suffix (start := 15) (count := 3) (qL02_18 next) pL02_15

private noncomputable def vL02_12 : Nat :=
  fastBlock! L 23500 78 0 2 12 3 vL02_15

private theorem pL02_12 :
    Nodes.pack ((L.drop 12).take 3) 23500 78 0 2 vL02_15 = vL02_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_12 (next : Nodes.pack (L.drop 39) 23500 78 0 2 0 = vL02_39) : Nodes.pack (L.drop 12) 23500 78 0 2 0 = vL02_12 :=
  Nodes.suffix (start := 12) (count := 3) (qL02_15 next) pL02_12

private noncomputable def vL02_9 : Nat :=
  fastBlock! L 23500 78 0 2 9 3 vL02_12

private theorem pL02_9 :
    Nodes.pack ((L.drop 9).take 3) 23500 78 0 2 vL02_12 = vL02_9 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_9 (next : Nodes.pack (L.drop 39) 23500 78 0 2 0 = vL02_39) : Nodes.pack (L.drop 9) 23500 78 0 2 0 = vL02_9 :=
  Nodes.suffix (start := 9) (count := 3) (qL02_12 next) pL02_9

private noncomputable def vL02_6 : Nat :=
  fastBlock! L 23500 78 0 2 6 3 vL02_9

private theorem pL02_6 :
    Nodes.pack ((L.drop 6).take 3) 23500 78 0 2 vL02_9 = vL02_6 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_6 (next : Nodes.pack (L.drop 39) 23500 78 0 2 0 = vL02_39) : Nodes.pack (L.drop 6) 23500 78 0 2 0 = vL02_6 :=
  Nodes.suffix (start := 6) (count := 3) (qL02_9 next) pL02_6

private noncomputable def vL02_3 : Nat :=
  fastBlock! L 23500 78 0 2 3 3 vL02_6

private theorem pL02_3 :
    Nodes.pack ((L.drop 3).take 3) 23500 78 0 2 vL02_6 = vL02_3 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_3 (next : Nodes.pack (L.drop 39) 23500 78 0 2 0 = vL02_39) : Nodes.pack (L.drop 3) 23500 78 0 2 0 = vL02_3 :=
  Nodes.suffix (start := 3) (count := 3) (qL02_6 next) pL02_3

private theorem pL02_0 :
    Nodes.pack (L.take 3) 23500 78 0 2 vL02_3 = vL02_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL02_0 (next : Nodes.pack (L.drop 39) 23500 78 0 2 0 = vL02_39) : Nodes.pack L 23500 78 0 2 0 = vL02_0 :=
  Nodes.first (count := 3) (qL02_3 next) pL02_0

end Erdos699.Peaks.Eight.Ord0143.P232
