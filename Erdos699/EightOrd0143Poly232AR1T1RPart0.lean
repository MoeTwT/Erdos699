module

public import Erdos699.EightOrd0143Poly232AR1T1REdges

/-!
# Rows 0 through 38 for form A, table R, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR11_36 : Nat :=
  fastBlock! R 23500 76 1 1 36 3 vR11_39

private theorem pR11_36 :
    Nodes.pack ((R.drop 36).take 3) 23500 76 1 1 vR11_39 = vR11_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_36 (next : Nodes.pack (R.drop 39) 23500 76 1 1 0 = vR11_39) : Nodes.pack (R.drop 36) 23500 76 1 1 0 = vR11_36 :=
  Nodes.suffix (start := 36) (count := 3) next pR11_36

private noncomputable def vR11_33 : Nat :=
  fastBlock! R 23500 76 1 1 33 3 vR11_36

private theorem pR11_33 :
    Nodes.pack ((R.drop 33).take 3) 23500 76 1 1 vR11_36 = vR11_33 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_33 (next : Nodes.pack (R.drop 39) 23500 76 1 1 0 = vR11_39) : Nodes.pack (R.drop 33) 23500 76 1 1 0 = vR11_33 :=
  Nodes.suffix (start := 33) (count := 3) (qR11_36 next) pR11_33

private noncomputable def vR11_30 : Nat :=
  fastBlock! R 23500 76 1 1 30 3 vR11_33

private theorem pR11_30 :
    Nodes.pack ((R.drop 30).take 3) 23500 76 1 1 vR11_33 = vR11_30 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_30 (next : Nodes.pack (R.drop 39) 23500 76 1 1 0 = vR11_39) : Nodes.pack (R.drop 30) 23500 76 1 1 0 = vR11_30 :=
  Nodes.suffix (start := 30) (count := 3) (qR11_33 next) pR11_30

private noncomputable def vR11_27 : Nat :=
  fastBlock! R 23500 76 1 1 27 3 vR11_30

private theorem pR11_27 :
    Nodes.pack ((R.drop 27).take 3) 23500 76 1 1 vR11_30 = vR11_27 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_27 (next : Nodes.pack (R.drop 39) 23500 76 1 1 0 = vR11_39) : Nodes.pack (R.drop 27) 23500 76 1 1 0 = vR11_27 :=
  Nodes.suffix (start := 27) (count := 3) (qR11_30 next) pR11_27

private noncomputable def vR11_24 : Nat :=
  fastBlock! R 23500 76 1 1 24 3 vR11_27

private theorem pR11_24 :
    Nodes.pack ((R.drop 24).take 3) 23500 76 1 1 vR11_27 = vR11_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_24 (next : Nodes.pack (R.drop 39) 23500 76 1 1 0 = vR11_39) : Nodes.pack (R.drop 24) 23500 76 1 1 0 = vR11_24 :=
  Nodes.suffix (start := 24) (count := 3) (qR11_27 next) pR11_24

private noncomputable def vR11_21 : Nat :=
  fastBlock! R 23500 76 1 1 21 3 vR11_24

private theorem pR11_21 :
    Nodes.pack ((R.drop 21).take 3) 23500 76 1 1 vR11_24 = vR11_21 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_21 (next : Nodes.pack (R.drop 39) 23500 76 1 1 0 = vR11_39) : Nodes.pack (R.drop 21) 23500 76 1 1 0 = vR11_21 :=
  Nodes.suffix (start := 21) (count := 3) (qR11_24 next) pR11_21

private noncomputable def vR11_18 : Nat :=
  fastBlock! R 23500 76 1 1 18 3 vR11_21

private theorem pR11_18 :
    Nodes.pack ((R.drop 18).take 3) 23500 76 1 1 vR11_21 = vR11_18 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_18 (next : Nodes.pack (R.drop 39) 23500 76 1 1 0 = vR11_39) : Nodes.pack (R.drop 18) 23500 76 1 1 0 = vR11_18 :=
  Nodes.suffix (start := 18) (count := 3) (qR11_21 next) pR11_18

private noncomputable def vR11_15 : Nat :=
  fastBlock! R 23500 76 1 1 15 3 vR11_18

private theorem pR11_15 :
    Nodes.pack ((R.drop 15).take 3) 23500 76 1 1 vR11_18 = vR11_15 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_15 (next : Nodes.pack (R.drop 39) 23500 76 1 1 0 = vR11_39) : Nodes.pack (R.drop 15) 23500 76 1 1 0 = vR11_15 :=
  Nodes.suffix (start := 15) (count := 3) (qR11_18 next) pR11_15

private noncomputable def vR11_12 : Nat :=
  fastBlock! R 23500 76 1 1 12 3 vR11_15

private theorem pR11_12 :
    Nodes.pack ((R.drop 12).take 3) 23500 76 1 1 vR11_15 = vR11_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_12 (next : Nodes.pack (R.drop 39) 23500 76 1 1 0 = vR11_39) : Nodes.pack (R.drop 12) 23500 76 1 1 0 = vR11_12 :=
  Nodes.suffix (start := 12) (count := 3) (qR11_15 next) pR11_12

private noncomputable def vR11_9 : Nat :=
  fastBlock! R 23500 76 1 1 9 3 vR11_12

private theorem pR11_9 :
    Nodes.pack ((R.drop 9).take 3) 23500 76 1 1 vR11_12 = vR11_9 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_9 (next : Nodes.pack (R.drop 39) 23500 76 1 1 0 = vR11_39) : Nodes.pack (R.drop 9) 23500 76 1 1 0 = vR11_9 :=
  Nodes.suffix (start := 9) (count := 3) (qR11_12 next) pR11_9

private noncomputable def vR11_6 : Nat :=
  fastBlock! R 23500 76 1 1 6 3 vR11_9

private theorem pR11_6 :
    Nodes.pack ((R.drop 6).take 3) 23500 76 1 1 vR11_9 = vR11_6 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_6 (next : Nodes.pack (R.drop 39) 23500 76 1 1 0 = vR11_39) : Nodes.pack (R.drop 6) 23500 76 1 1 0 = vR11_6 :=
  Nodes.suffix (start := 6) (count := 3) (qR11_9 next) pR11_6

private noncomputable def vR11_3 : Nat :=
  fastBlock! R 23500 76 1 1 3 3 vR11_6

private theorem pR11_3 :
    Nodes.pack ((R.drop 3).take 3) 23500 76 1 1 vR11_6 = vR11_3 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_3 (next : Nodes.pack (R.drop 39) 23500 76 1 1 0 = vR11_39) : Nodes.pack (R.drop 3) 23500 76 1 1 0 = vR11_3 :=
  Nodes.suffix (start := 3) (count := 3) (qR11_6 next) pR11_3

private theorem pR11_0 :
    Nodes.pack (R.take 3) 23500 76 1 1 vR11_3 = vR11_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR11_0 (next : Nodes.pack (R.drop 39) 23500 76 1 1 0 = vR11_39) : Nodes.pack R 23500 76 1 1 0 = vR11_0 :=
  Nodes.first (count := 3) (qR11_3 next) pR11_0

end Erdos699.Peaks.Eight.Ord0143.P232
