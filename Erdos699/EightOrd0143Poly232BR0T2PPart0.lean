module

public import Erdos699.EightOrd0143Poly232BR0T2PEdges

/-!
# Rows 0 through 38 for form B, table P, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP02_36 : Nat :=
  fastBlock! P 23500 78 0 2 36 3 vP02_39

private theorem pP02_36 :
    Nodes.pack ((P.drop 36).take 3) 23500 78 0 2 vP02_39 = vP02_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_36 (next : Nodes.pack (P.drop 39) 23500 78 0 2 0 = vP02_39) : Nodes.pack (P.drop 36) 23500 78 0 2 0 = vP02_36 :=
  Nodes.suffix (start := 36) (count := 3) next pP02_36

private noncomputable def vP02_33 : Nat :=
  fastBlock! P 23500 78 0 2 33 3 vP02_36

private theorem pP02_33 :
    Nodes.pack ((P.drop 33).take 3) 23500 78 0 2 vP02_36 = vP02_33 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_33 (next : Nodes.pack (P.drop 39) 23500 78 0 2 0 = vP02_39) : Nodes.pack (P.drop 33) 23500 78 0 2 0 = vP02_33 :=
  Nodes.suffix (start := 33) (count := 3) (qP02_36 next) pP02_33

private noncomputable def vP02_30 : Nat :=
  fastBlock! P 23500 78 0 2 30 3 vP02_33

private theorem pP02_30 :
    Nodes.pack ((P.drop 30).take 3) 23500 78 0 2 vP02_33 = vP02_30 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_30 (next : Nodes.pack (P.drop 39) 23500 78 0 2 0 = vP02_39) : Nodes.pack (P.drop 30) 23500 78 0 2 0 = vP02_30 :=
  Nodes.suffix (start := 30) (count := 3) (qP02_33 next) pP02_30

private noncomputable def vP02_27 : Nat :=
  fastBlock! P 23500 78 0 2 27 3 vP02_30

private theorem pP02_27 :
    Nodes.pack ((P.drop 27).take 3) 23500 78 0 2 vP02_30 = vP02_27 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_27 (next : Nodes.pack (P.drop 39) 23500 78 0 2 0 = vP02_39) : Nodes.pack (P.drop 27) 23500 78 0 2 0 = vP02_27 :=
  Nodes.suffix (start := 27) (count := 3) (qP02_30 next) pP02_27

private noncomputable def vP02_24 : Nat :=
  fastBlock! P 23500 78 0 2 24 3 vP02_27

private theorem pP02_24 :
    Nodes.pack ((P.drop 24).take 3) 23500 78 0 2 vP02_27 = vP02_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_24 (next : Nodes.pack (P.drop 39) 23500 78 0 2 0 = vP02_39) : Nodes.pack (P.drop 24) 23500 78 0 2 0 = vP02_24 :=
  Nodes.suffix (start := 24) (count := 3) (qP02_27 next) pP02_24

private noncomputable def vP02_21 : Nat :=
  fastBlock! P 23500 78 0 2 21 3 vP02_24

private theorem pP02_21 :
    Nodes.pack ((P.drop 21).take 3) 23500 78 0 2 vP02_24 = vP02_21 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_21 (next : Nodes.pack (P.drop 39) 23500 78 0 2 0 = vP02_39) : Nodes.pack (P.drop 21) 23500 78 0 2 0 = vP02_21 :=
  Nodes.suffix (start := 21) (count := 3) (qP02_24 next) pP02_21

private noncomputable def vP02_18 : Nat :=
  fastBlock! P 23500 78 0 2 18 3 vP02_21

private theorem pP02_18 :
    Nodes.pack ((P.drop 18).take 3) 23500 78 0 2 vP02_21 = vP02_18 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_18 (next : Nodes.pack (P.drop 39) 23500 78 0 2 0 = vP02_39) : Nodes.pack (P.drop 18) 23500 78 0 2 0 = vP02_18 :=
  Nodes.suffix (start := 18) (count := 3) (qP02_21 next) pP02_18

private noncomputable def vP02_15 : Nat :=
  fastBlock! P 23500 78 0 2 15 3 vP02_18

private theorem pP02_15 :
    Nodes.pack ((P.drop 15).take 3) 23500 78 0 2 vP02_18 = vP02_15 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_15 (next : Nodes.pack (P.drop 39) 23500 78 0 2 0 = vP02_39) : Nodes.pack (P.drop 15) 23500 78 0 2 0 = vP02_15 :=
  Nodes.suffix (start := 15) (count := 3) (qP02_18 next) pP02_15

private noncomputable def vP02_12 : Nat :=
  fastBlock! P 23500 78 0 2 12 3 vP02_15

private theorem pP02_12 :
    Nodes.pack ((P.drop 12).take 3) 23500 78 0 2 vP02_15 = vP02_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_12 (next : Nodes.pack (P.drop 39) 23500 78 0 2 0 = vP02_39) : Nodes.pack (P.drop 12) 23500 78 0 2 0 = vP02_12 :=
  Nodes.suffix (start := 12) (count := 3) (qP02_15 next) pP02_12

private noncomputable def vP02_9 : Nat :=
  fastBlock! P 23500 78 0 2 9 3 vP02_12

private theorem pP02_9 :
    Nodes.pack ((P.drop 9).take 3) 23500 78 0 2 vP02_12 = vP02_9 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_9 (next : Nodes.pack (P.drop 39) 23500 78 0 2 0 = vP02_39) : Nodes.pack (P.drop 9) 23500 78 0 2 0 = vP02_9 :=
  Nodes.suffix (start := 9) (count := 3) (qP02_12 next) pP02_9

private noncomputable def vP02_6 : Nat :=
  fastBlock! P 23500 78 0 2 6 3 vP02_9

private theorem pP02_6 :
    Nodes.pack ((P.drop 6).take 3) 23500 78 0 2 vP02_9 = vP02_6 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_6 (next : Nodes.pack (P.drop 39) 23500 78 0 2 0 = vP02_39) : Nodes.pack (P.drop 6) 23500 78 0 2 0 = vP02_6 :=
  Nodes.suffix (start := 6) (count := 3) (qP02_9 next) pP02_6

private noncomputable def vP02_3 : Nat :=
  fastBlock! P 23500 78 0 2 3 3 vP02_6

private theorem pP02_3 :
    Nodes.pack ((P.drop 3).take 3) 23500 78 0 2 vP02_6 = vP02_3 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_3 (next : Nodes.pack (P.drop 39) 23500 78 0 2 0 = vP02_39) : Nodes.pack (P.drop 3) 23500 78 0 2 0 = vP02_3 :=
  Nodes.suffix (start := 3) (count := 3) (qP02_6 next) pP02_3

private theorem pP02_0 :
    Nodes.pack (P.take 3) 23500 78 0 2 vP02_3 = vP02_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP02_0 (next : Nodes.pack (P.drop 39) 23500 78 0 2 0 = vP02_39) : Nodes.pack P 23500 78 0 2 0 = vP02_0 :=
  Nodes.first (count := 3) (qP02_3 next) pP02_0

end Erdos699.Peaks.Eight.Ord0143.P232
