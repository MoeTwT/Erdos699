module

public import Erdos699.EightOrd0143Poly232BR1T1PEdges

/-!
# Rows 0 through 38 for form B, table P, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP11_36 : Nat :=
  fastBlock! P 23500 76 1 1 36 3 vP11_39

private theorem pP11_36 :
    Nodes.pack ((P.drop 36).take 3) 23500 76 1 1 vP11_39 = vP11_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_36 (next : Nodes.pack (P.drop 39) 23500 76 1 1 0 = vP11_39) : Nodes.pack (P.drop 36) 23500 76 1 1 0 = vP11_36 :=
  Nodes.suffix (start := 36) (count := 3) next pP11_36

private noncomputable def vP11_33 : Nat :=
  fastBlock! P 23500 76 1 1 33 3 vP11_36

private theorem pP11_33 :
    Nodes.pack ((P.drop 33).take 3) 23500 76 1 1 vP11_36 = vP11_33 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_33 (next : Nodes.pack (P.drop 39) 23500 76 1 1 0 = vP11_39) : Nodes.pack (P.drop 33) 23500 76 1 1 0 = vP11_33 :=
  Nodes.suffix (start := 33) (count := 3) (qP11_36 next) pP11_33

private noncomputable def vP11_30 : Nat :=
  fastBlock! P 23500 76 1 1 30 3 vP11_33

private theorem pP11_30 :
    Nodes.pack ((P.drop 30).take 3) 23500 76 1 1 vP11_33 = vP11_30 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_30 (next : Nodes.pack (P.drop 39) 23500 76 1 1 0 = vP11_39) : Nodes.pack (P.drop 30) 23500 76 1 1 0 = vP11_30 :=
  Nodes.suffix (start := 30) (count := 3) (qP11_33 next) pP11_30

private noncomputable def vP11_27 : Nat :=
  fastBlock! P 23500 76 1 1 27 3 vP11_30

private theorem pP11_27 :
    Nodes.pack ((P.drop 27).take 3) 23500 76 1 1 vP11_30 = vP11_27 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_27 (next : Nodes.pack (P.drop 39) 23500 76 1 1 0 = vP11_39) : Nodes.pack (P.drop 27) 23500 76 1 1 0 = vP11_27 :=
  Nodes.suffix (start := 27) (count := 3) (qP11_30 next) pP11_27

private noncomputable def vP11_24 : Nat :=
  fastBlock! P 23500 76 1 1 24 3 vP11_27

private theorem pP11_24 :
    Nodes.pack ((P.drop 24).take 3) 23500 76 1 1 vP11_27 = vP11_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_24 (next : Nodes.pack (P.drop 39) 23500 76 1 1 0 = vP11_39) : Nodes.pack (P.drop 24) 23500 76 1 1 0 = vP11_24 :=
  Nodes.suffix (start := 24) (count := 3) (qP11_27 next) pP11_24

private noncomputable def vP11_21 : Nat :=
  fastBlock! P 23500 76 1 1 21 3 vP11_24

private theorem pP11_21 :
    Nodes.pack ((P.drop 21).take 3) 23500 76 1 1 vP11_24 = vP11_21 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_21 (next : Nodes.pack (P.drop 39) 23500 76 1 1 0 = vP11_39) : Nodes.pack (P.drop 21) 23500 76 1 1 0 = vP11_21 :=
  Nodes.suffix (start := 21) (count := 3) (qP11_24 next) pP11_21

private noncomputable def vP11_18 : Nat :=
  fastBlock! P 23500 76 1 1 18 3 vP11_21

private theorem pP11_18 :
    Nodes.pack ((P.drop 18).take 3) 23500 76 1 1 vP11_21 = vP11_18 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_18 (next : Nodes.pack (P.drop 39) 23500 76 1 1 0 = vP11_39) : Nodes.pack (P.drop 18) 23500 76 1 1 0 = vP11_18 :=
  Nodes.suffix (start := 18) (count := 3) (qP11_21 next) pP11_18

private noncomputable def vP11_15 : Nat :=
  fastBlock! P 23500 76 1 1 15 3 vP11_18

private theorem pP11_15 :
    Nodes.pack ((P.drop 15).take 3) 23500 76 1 1 vP11_18 = vP11_15 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_15 (next : Nodes.pack (P.drop 39) 23500 76 1 1 0 = vP11_39) : Nodes.pack (P.drop 15) 23500 76 1 1 0 = vP11_15 :=
  Nodes.suffix (start := 15) (count := 3) (qP11_18 next) pP11_15

private noncomputable def vP11_12 : Nat :=
  fastBlock! P 23500 76 1 1 12 3 vP11_15

private theorem pP11_12 :
    Nodes.pack ((P.drop 12).take 3) 23500 76 1 1 vP11_15 = vP11_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_12 (next : Nodes.pack (P.drop 39) 23500 76 1 1 0 = vP11_39) : Nodes.pack (P.drop 12) 23500 76 1 1 0 = vP11_12 :=
  Nodes.suffix (start := 12) (count := 3) (qP11_15 next) pP11_12

private noncomputable def vP11_9 : Nat :=
  fastBlock! P 23500 76 1 1 9 3 vP11_12

private theorem pP11_9 :
    Nodes.pack ((P.drop 9).take 3) 23500 76 1 1 vP11_12 = vP11_9 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_9 (next : Nodes.pack (P.drop 39) 23500 76 1 1 0 = vP11_39) : Nodes.pack (P.drop 9) 23500 76 1 1 0 = vP11_9 :=
  Nodes.suffix (start := 9) (count := 3) (qP11_12 next) pP11_9

private noncomputable def vP11_6 : Nat :=
  fastBlock! P 23500 76 1 1 6 3 vP11_9

private theorem pP11_6 :
    Nodes.pack ((P.drop 6).take 3) 23500 76 1 1 vP11_9 = vP11_6 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_6 (next : Nodes.pack (P.drop 39) 23500 76 1 1 0 = vP11_39) : Nodes.pack (P.drop 6) 23500 76 1 1 0 = vP11_6 :=
  Nodes.suffix (start := 6) (count := 3) (qP11_9 next) pP11_6

private noncomputable def vP11_3 : Nat :=
  fastBlock! P 23500 76 1 1 3 3 vP11_6

private theorem pP11_3 :
    Nodes.pack ((P.drop 3).take 3) 23500 76 1 1 vP11_6 = vP11_3 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_3 (next : Nodes.pack (P.drop 39) 23500 76 1 1 0 = vP11_39) : Nodes.pack (P.drop 3) 23500 76 1 1 0 = vP11_3 :=
  Nodes.suffix (start := 3) (count := 3) (qP11_6 next) pP11_3

private theorem pP11_0 :
    Nodes.pack (P.take 3) 23500 76 1 1 vP11_3 = vP11_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP11_0 (next : Nodes.pack (P.drop 39) 23500 76 1 1 0 = vP11_39) : Nodes.pack P 23500 76 1 1 0 = vP11_0 :=
  Nodes.first (count := 3) (qP11_3 next) pP11_0

end Erdos699.Peaks.Eight.Ord0143.P232
