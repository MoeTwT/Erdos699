module

public import Erdos699.EightOrd0143Poly232BR3T3PEdges

/-!
# Rows 0 through 46 for form B, table P, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP33_45 : Nat :=
  fastBlock! P 23500 66 3 3 45 2 vP33_47

private theorem pP33_45 :
    Nodes.pack ((P.drop 45).take 2) 23500 66 3 3 vP33_47 = vP33_45 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_45 (next : Nodes.pack (P.drop 47) 23500 66 3 3 0 = vP33_47) : Nodes.pack (P.drop 45) 23500 66 3 3 0 = vP33_45 :=
  Nodes.suffix (start := 45) (count := 2) next pP33_45

private noncomputable def vP33_42 : Nat :=
  fastBlock! P 23500 66 3 3 42 3 vP33_45

private theorem pP33_42 :
    Nodes.pack ((P.drop 42).take 3) 23500 66 3 3 vP33_45 = vP33_42 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_42 (next : Nodes.pack (P.drop 47) 23500 66 3 3 0 = vP33_47) : Nodes.pack (P.drop 42) 23500 66 3 3 0 = vP33_42 :=
  Nodes.suffix (start := 42) (count := 3) (qP33_45 next) pP33_42

private noncomputable def vP33_39 : Nat :=
  fastBlock! P 23500 66 3 3 39 3 vP33_42

private theorem pP33_39 :
    Nodes.pack ((P.drop 39).take 3) 23500 66 3 3 vP33_42 = vP33_39 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_39 (next : Nodes.pack (P.drop 47) 23500 66 3 3 0 = vP33_47) : Nodes.pack (P.drop 39) 23500 66 3 3 0 = vP33_39 :=
  Nodes.suffix (start := 39) (count := 3) (qP33_42 next) pP33_39

private noncomputable def vP33_36 : Nat :=
  fastBlock! P 23500 66 3 3 36 3 vP33_39

private theorem pP33_36 :
    Nodes.pack ((P.drop 36).take 3) 23500 66 3 3 vP33_39 = vP33_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_36 (next : Nodes.pack (P.drop 47) 23500 66 3 3 0 = vP33_47) : Nodes.pack (P.drop 36) 23500 66 3 3 0 = vP33_36 :=
  Nodes.suffix (start := 36) (count := 3) (qP33_39 next) pP33_36

private noncomputable def vP33_33 : Nat :=
  fastBlock! P 23500 66 3 3 33 3 vP33_36

private theorem pP33_33 :
    Nodes.pack ((P.drop 33).take 3) 23500 66 3 3 vP33_36 = vP33_33 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_33 (next : Nodes.pack (P.drop 47) 23500 66 3 3 0 = vP33_47) : Nodes.pack (P.drop 33) 23500 66 3 3 0 = vP33_33 :=
  Nodes.suffix (start := 33) (count := 3) (qP33_36 next) pP33_33

private noncomputable def vP33_30 : Nat :=
  fastBlock! P 23500 66 3 3 30 3 vP33_33

private theorem pP33_30 :
    Nodes.pack ((P.drop 30).take 3) 23500 66 3 3 vP33_33 = vP33_30 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_30 (next : Nodes.pack (P.drop 47) 23500 66 3 3 0 = vP33_47) : Nodes.pack (P.drop 30) 23500 66 3 3 0 = vP33_30 :=
  Nodes.suffix (start := 30) (count := 3) (qP33_33 next) pP33_30

private noncomputable def vP33_27 : Nat :=
  fastBlock! P 23500 66 3 3 27 3 vP33_30

private theorem pP33_27 :
    Nodes.pack ((P.drop 27).take 3) 23500 66 3 3 vP33_30 = vP33_27 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_27 (next : Nodes.pack (P.drop 47) 23500 66 3 3 0 = vP33_47) : Nodes.pack (P.drop 27) 23500 66 3 3 0 = vP33_27 :=
  Nodes.suffix (start := 27) (count := 3) (qP33_30 next) pP33_27

private noncomputable def vP33_24 : Nat :=
  fastBlock! P 23500 66 3 3 24 3 vP33_27

private theorem pP33_24 :
    Nodes.pack ((P.drop 24).take 3) 23500 66 3 3 vP33_27 = vP33_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_24 (next : Nodes.pack (P.drop 47) 23500 66 3 3 0 = vP33_47) : Nodes.pack (P.drop 24) 23500 66 3 3 0 = vP33_24 :=
  Nodes.suffix (start := 24) (count := 3) (qP33_27 next) pP33_24

private noncomputable def vP33_21 : Nat :=
  fastBlock! P 23500 66 3 3 21 3 vP33_24

private theorem pP33_21 :
    Nodes.pack ((P.drop 21).take 3) 23500 66 3 3 vP33_24 = vP33_21 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_21 (next : Nodes.pack (P.drop 47) 23500 66 3 3 0 = vP33_47) : Nodes.pack (P.drop 21) 23500 66 3 3 0 = vP33_21 :=
  Nodes.suffix (start := 21) (count := 3) (qP33_24 next) pP33_21

private noncomputable def vP33_18 : Nat :=
  fastBlock! P 23500 66 3 3 18 3 vP33_21

private theorem pP33_18 :
    Nodes.pack ((P.drop 18).take 3) 23500 66 3 3 vP33_21 = vP33_18 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_18 (next : Nodes.pack (P.drop 47) 23500 66 3 3 0 = vP33_47) : Nodes.pack (P.drop 18) 23500 66 3 3 0 = vP33_18 :=
  Nodes.suffix (start := 18) (count := 3) (qP33_21 next) pP33_18

private noncomputable def vP33_15 : Nat :=
  fastBlock! P 23500 66 3 3 15 3 vP33_18

private theorem pP33_15 :
    Nodes.pack ((P.drop 15).take 3) 23500 66 3 3 vP33_18 = vP33_15 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_15 (next : Nodes.pack (P.drop 47) 23500 66 3 3 0 = vP33_47) : Nodes.pack (P.drop 15) 23500 66 3 3 0 = vP33_15 :=
  Nodes.suffix (start := 15) (count := 3) (qP33_18 next) pP33_15

private noncomputable def vP33_12 : Nat :=
  fastBlock! P 23500 66 3 3 12 3 vP33_15

private theorem pP33_12 :
    Nodes.pack ((P.drop 12).take 3) 23500 66 3 3 vP33_15 = vP33_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_12 (next : Nodes.pack (P.drop 47) 23500 66 3 3 0 = vP33_47) : Nodes.pack (P.drop 12) 23500 66 3 3 0 = vP33_12 :=
  Nodes.suffix (start := 12) (count := 3) (qP33_15 next) pP33_12

private noncomputable def vP33_9 : Nat :=
  fastBlock! P 23500 66 3 3 9 3 vP33_12

private theorem pP33_9 :
    Nodes.pack ((P.drop 9).take 3) 23500 66 3 3 vP33_12 = vP33_9 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_9 (next : Nodes.pack (P.drop 47) 23500 66 3 3 0 = vP33_47) : Nodes.pack (P.drop 9) 23500 66 3 3 0 = vP33_9 :=
  Nodes.suffix (start := 9) (count := 3) (qP33_12 next) pP33_9

private noncomputable def vP33_6 : Nat :=
  fastBlock! P 23500 66 3 3 6 3 vP33_9

private theorem pP33_6 :
    Nodes.pack ((P.drop 6).take 3) 23500 66 3 3 vP33_9 = vP33_6 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_6 (next : Nodes.pack (P.drop 47) 23500 66 3 3 0 = vP33_47) : Nodes.pack (P.drop 6) 23500 66 3 3 0 = vP33_6 :=
  Nodes.suffix (start := 6) (count := 3) (qP33_9 next) pP33_6

private noncomputable def vP33_3 : Nat :=
  fastBlock! P 23500 66 3 3 3 3 vP33_6

private theorem pP33_3 :
    Nodes.pack ((P.drop 3).take 3) 23500 66 3 3 vP33_6 = vP33_3 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_3 (next : Nodes.pack (P.drop 47) 23500 66 3 3 0 = vP33_47) : Nodes.pack (P.drop 3) 23500 66 3 3 0 = vP33_3 :=
  Nodes.suffix (start := 3) (count := 3) (qP33_6 next) pP33_3

private theorem pP33_0 :
    Nodes.pack (P.take 3) 23500 66 3 3 vP33_3 = vP33_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP33_0 (next : Nodes.pack (P.drop 47) 23500 66 3 3 0 = vP33_47) : Nodes.pack P 23500 66 3 3 0 = vP33_0 :=
  Nodes.first (count := 3) (qP33_3 next) pP33_0

end Erdos699.Peaks.Eight.Ord0143.P232
