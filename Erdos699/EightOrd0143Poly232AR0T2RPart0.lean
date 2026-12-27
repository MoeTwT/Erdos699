module

public import Erdos699.EightOrd0143Poly232AR0T2REdges

/-!
# Rows 0 through 38 for form A, table R, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR02_36 : Nat :=
  fastBlock! R 23500 78 0 2 36 3 vR02_39

private theorem pR02_36 :
    Nodes.pack ((R.drop 36).take 3) 23500 78 0 2 vR02_39 = vR02_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_36 (next : Nodes.pack (R.drop 39) 23500 78 0 2 0 = vR02_39) : Nodes.pack (R.drop 36) 23500 78 0 2 0 = vR02_36 :=
  Nodes.suffix (start := 36) (count := 3) next pR02_36

private noncomputable def vR02_33 : Nat :=
  fastBlock! R 23500 78 0 2 33 3 vR02_36

private theorem pR02_33 :
    Nodes.pack ((R.drop 33).take 3) 23500 78 0 2 vR02_36 = vR02_33 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_33 (next : Nodes.pack (R.drop 39) 23500 78 0 2 0 = vR02_39) : Nodes.pack (R.drop 33) 23500 78 0 2 0 = vR02_33 :=
  Nodes.suffix (start := 33) (count := 3) (qR02_36 next) pR02_33

private noncomputable def vR02_30 : Nat :=
  fastBlock! R 23500 78 0 2 30 3 vR02_33

private theorem pR02_30 :
    Nodes.pack ((R.drop 30).take 3) 23500 78 0 2 vR02_33 = vR02_30 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_30 (next : Nodes.pack (R.drop 39) 23500 78 0 2 0 = vR02_39) : Nodes.pack (R.drop 30) 23500 78 0 2 0 = vR02_30 :=
  Nodes.suffix (start := 30) (count := 3) (qR02_33 next) pR02_30

private noncomputable def vR02_27 : Nat :=
  fastBlock! R 23500 78 0 2 27 3 vR02_30

private theorem pR02_27 :
    Nodes.pack ((R.drop 27).take 3) 23500 78 0 2 vR02_30 = vR02_27 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_27 (next : Nodes.pack (R.drop 39) 23500 78 0 2 0 = vR02_39) : Nodes.pack (R.drop 27) 23500 78 0 2 0 = vR02_27 :=
  Nodes.suffix (start := 27) (count := 3) (qR02_30 next) pR02_27

private noncomputable def vR02_24 : Nat :=
  fastBlock! R 23500 78 0 2 24 3 vR02_27

private theorem pR02_24 :
    Nodes.pack ((R.drop 24).take 3) 23500 78 0 2 vR02_27 = vR02_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_24 (next : Nodes.pack (R.drop 39) 23500 78 0 2 0 = vR02_39) : Nodes.pack (R.drop 24) 23500 78 0 2 0 = vR02_24 :=
  Nodes.suffix (start := 24) (count := 3) (qR02_27 next) pR02_24

private noncomputable def vR02_21 : Nat :=
  fastBlock! R 23500 78 0 2 21 3 vR02_24

private theorem pR02_21 :
    Nodes.pack ((R.drop 21).take 3) 23500 78 0 2 vR02_24 = vR02_21 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_21 (next : Nodes.pack (R.drop 39) 23500 78 0 2 0 = vR02_39) : Nodes.pack (R.drop 21) 23500 78 0 2 0 = vR02_21 :=
  Nodes.suffix (start := 21) (count := 3) (qR02_24 next) pR02_21

private noncomputable def vR02_18 : Nat :=
  fastBlock! R 23500 78 0 2 18 3 vR02_21

private theorem pR02_18 :
    Nodes.pack ((R.drop 18).take 3) 23500 78 0 2 vR02_21 = vR02_18 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_18 (next : Nodes.pack (R.drop 39) 23500 78 0 2 0 = vR02_39) : Nodes.pack (R.drop 18) 23500 78 0 2 0 = vR02_18 :=
  Nodes.suffix (start := 18) (count := 3) (qR02_21 next) pR02_18

private noncomputable def vR02_15 : Nat :=
  fastBlock! R 23500 78 0 2 15 3 vR02_18

private theorem pR02_15 :
    Nodes.pack ((R.drop 15).take 3) 23500 78 0 2 vR02_18 = vR02_15 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_15 (next : Nodes.pack (R.drop 39) 23500 78 0 2 0 = vR02_39) : Nodes.pack (R.drop 15) 23500 78 0 2 0 = vR02_15 :=
  Nodes.suffix (start := 15) (count := 3) (qR02_18 next) pR02_15

private noncomputable def vR02_12 : Nat :=
  fastBlock! R 23500 78 0 2 12 3 vR02_15

private theorem pR02_12 :
    Nodes.pack ((R.drop 12).take 3) 23500 78 0 2 vR02_15 = vR02_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_12 (next : Nodes.pack (R.drop 39) 23500 78 0 2 0 = vR02_39) : Nodes.pack (R.drop 12) 23500 78 0 2 0 = vR02_12 :=
  Nodes.suffix (start := 12) (count := 3) (qR02_15 next) pR02_12

private noncomputable def vR02_9 : Nat :=
  fastBlock! R 23500 78 0 2 9 3 vR02_12

private theorem pR02_9 :
    Nodes.pack ((R.drop 9).take 3) 23500 78 0 2 vR02_12 = vR02_9 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_9 (next : Nodes.pack (R.drop 39) 23500 78 0 2 0 = vR02_39) : Nodes.pack (R.drop 9) 23500 78 0 2 0 = vR02_9 :=
  Nodes.suffix (start := 9) (count := 3) (qR02_12 next) pR02_9

private noncomputable def vR02_6 : Nat :=
  fastBlock! R 23500 78 0 2 6 3 vR02_9

private theorem pR02_6 :
    Nodes.pack ((R.drop 6).take 3) 23500 78 0 2 vR02_9 = vR02_6 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_6 (next : Nodes.pack (R.drop 39) 23500 78 0 2 0 = vR02_39) : Nodes.pack (R.drop 6) 23500 78 0 2 0 = vR02_6 :=
  Nodes.suffix (start := 6) (count := 3) (qR02_9 next) pR02_6

private noncomputable def vR02_3 : Nat :=
  fastBlock! R 23500 78 0 2 3 3 vR02_6

private theorem pR02_3 :
    Nodes.pack ((R.drop 3).take 3) 23500 78 0 2 vR02_6 = vR02_3 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_3 (next : Nodes.pack (R.drop 39) 23500 78 0 2 0 = vR02_39) : Nodes.pack (R.drop 3) 23500 78 0 2 0 = vR02_3 :=
  Nodes.suffix (start := 3) (count := 3) (qR02_6 next) pR02_3

private theorem pR02_0 :
    Nodes.pack (R.take 3) 23500 78 0 2 vR02_3 = vR02_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR02_0 (next : Nodes.pack (R.drop 39) 23500 78 0 2 0 = vR02_39) : Nodes.pack R 23500 78 0 2 0 = vR02_0 :=
  Nodes.first (count := 3) (qR02_3 next) pR02_0

end Erdos699.Peaks.Eight.Ord0143.P232
