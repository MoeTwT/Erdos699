module

public import Erdos699.EightOrd0143Poly232BR1T1QEdges

/-!
# Rows 0 through 38 for form B, table Q, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ11_36 : Nat :=
  fastBlock! Q 23500 76 1 1 36 3 vQ11_39

private theorem pQ11_36 :
    Nodes.pack ((Q.drop 36).take 3) 23500 76 1 1 vQ11_39 = vQ11_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_36 (next : Nodes.pack (Q.drop 39) 23500 76 1 1 0 = vQ11_39) : Nodes.pack (Q.drop 36) 23500 76 1 1 0 = vQ11_36 :=
  Nodes.suffix (start := 36) (count := 3) next pQ11_36

private noncomputable def vQ11_33 : Nat :=
  fastBlock! Q 23500 76 1 1 33 3 vQ11_36

private theorem pQ11_33 :
    Nodes.pack ((Q.drop 33).take 3) 23500 76 1 1 vQ11_36 = vQ11_33 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_33 (next : Nodes.pack (Q.drop 39) 23500 76 1 1 0 = vQ11_39) : Nodes.pack (Q.drop 33) 23500 76 1 1 0 = vQ11_33 :=
  Nodes.suffix (start := 33) (count := 3) (qQ11_36 next) pQ11_33

private noncomputable def vQ11_30 : Nat :=
  fastBlock! Q 23500 76 1 1 30 3 vQ11_33

private theorem pQ11_30 :
    Nodes.pack ((Q.drop 30).take 3) 23500 76 1 1 vQ11_33 = vQ11_30 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_30 (next : Nodes.pack (Q.drop 39) 23500 76 1 1 0 = vQ11_39) : Nodes.pack (Q.drop 30) 23500 76 1 1 0 = vQ11_30 :=
  Nodes.suffix (start := 30) (count := 3) (qQ11_33 next) pQ11_30

private noncomputable def vQ11_27 : Nat :=
  fastBlock! Q 23500 76 1 1 27 3 vQ11_30

private theorem pQ11_27 :
    Nodes.pack ((Q.drop 27).take 3) 23500 76 1 1 vQ11_30 = vQ11_27 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_27 (next : Nodes.pack (Q.drop 39) 23500 76 1 1 0 = vQ11_39) : Nodes.pack (Q.drop 27) 23500 76 1 1 0 = vQ11_27 :=
  Nodes.suffix (start := 27) (count := 3) (qQ11_30 next) pQ11_27

private noncomputable def vQ11_24 : Nat :=
  fastBlock! Q 23500 76 1 1 24 3 vQ11_27

private theorem pQ11_24 :
    Nodes.pack ((Q.drop 24).take 3) 23500 76 1 1 vQ11_27 = vQ11_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_24 (next : Nodes.pack (Q.drop 39) 23500 76 1 1 0 = vQ11_39) : Nodes.pack (Q.drop 24) 23500 76 1 1 0 = vQ11_24 :=
  Nodes.suffix (start := 24) (count := 3) (qQ11_27 next) pQ11_24

private noncomputable def vQ11_21 : Nat :=
  fastBlock! Q 23500 76 1 1 21 3 vQ11_24

private theorem pQ11_21 :
    Nodes.pack ((Q.drop 21).take 3) 23500 76 1 1 vQ11_24 = vQ11_21 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_21 (next : Nodes.pack (Q.drop 39) 23500 76 1 1 0 = vQ11_39) : Nodes.pack (Q.drop 21) 23500 76 1 1 0 = vQ11_21 :=
  Nodes.suffix (start := 21) (count := 3) (qQ11_24 next) pQ11_21

private noncomputable def vQ11_18 : Nat :=
  fastBlock! Q 23500 76 1 1 18 3 vQ11_21

private theorem pQ11_18 :
    Nodes.pack ((Q.drop 18).take 3) 23500 76 1 1 vQ11_21 = vQ11_18 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_18 (next : Nodes.pack (Q.drop 39) 23500 76 1 1 0 = vQ11_39) : Nodes.pack (Q.drop 18) 23500 76 1 1 0 = vQ11_18 :=
  Nodes.suffix (start := 18) (count := 3) (qQ11_21 next) pQ11_18

private noncomputable def vQ11_15 : Nat :=
  fastBlock! Q 23500 76 1 1 15 3 vQ11_18

private theorem pQ11_15 :
    Nodes.pack ((Q.drop 15).take 3) 23500 76 1 1 vQ11_18 = vQ11_15 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_15 (next : Nodes.pack (Q.drop 39) 23500 76 1 1 0 = vQ11_39) : Nodes.pack (Q.drop 15) 23500 76 1 1 0 = vQ11_15 :=
  Nodes.suffix (start := 15) (count := 3) (qQ11_18 next) pQ11_15

private noncomputable def vQ11_12 : Nat :=
  fastBlock! Q 23500 76 1 1 12 3 vQ11_15

private theorem pQ11_12 :
    Nodes.pack ((Q.drop 12).take 3) 23500 76 1 1 vQ11_15 = vQ11_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_12 (next : Nodes.pack (Q.drop 39) 23500 76 1 1 0 = vQ11_39) : Nodes.pack (Q.drop 12) 23500 76 1 1 0 = vQ11_12 :=
  Nodes.suffix (start := 12) (count := 3) (qQ11_15 next) pQ11_12

private noncomputable def vQ11_9 : Nat :=
  fastBlock! Q 23500 76 1 1 9 3 vQ11_12

private theorem pQ11_9 :
    Nodes.pack ((Q.drop 9).take 3) 23500 76 1 1 vQ11_12 = vQ11_9 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_9 (next : Nodes.pack (Q.drop 39) 23500 76 1 1 0 = vQ11_39) : Nodes.pack (Q.drop 9) 23500 76 1 1 0 = vQ11_9 :=
  Nodes.suffix (start := 9) (count := 3) (qQ11_12 next) pQ11_9

private noncomputable def vQ11_6 : Nat :=
  fastBlock! Q 23500 76 1 1 6 3 vQ11_9

private theorem pQ11_6 :
    Nodes.pack ((Q.drop 6).take 3) 23500 76 1 1 vQ11_9 = vQ11_6 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_6 (next : Nodes.pack (Q.drop 39) 23500 76 1 1 0 = vQ11_39) : Nodes.pack (Q.drop 6) 23500 76 1 1 0 = vQ11_6 :=
  Nodes.suffix (start := 6) (count := 3) (qQ11_9 next) pQ11_6

private noncomputable def vQ11_3 : Nat :=
  fastBlock! Q 23500 76 1 1 3 3 vQ11_6

private theorem pQ11_3 :
    Nodes.pack ((Q.drop 3).take 3) 23500 76 1 1 vQ11_6 = vQ11_3 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_3 (next : Nodes.pack (Q.drop 39) 23500 76 1 1 0 = vQ11_39) : Nodes.pack (Q.drop 3) 23500 76 1 1 0 = vQ11_3 :=
  Nodes.suffix (start := 3) (count := 3) (qQ11_6 next) pQ11_3

private theorem pQ11_0 :
    Nodes.pack (Q.take 3) 23500 76 1 1 vQ11_3 = vQ11_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ11_0 (next : Nodes.pack (Q.drop 39) 23500 76 1 1 0 = vQ11_39) : Nodes.pack Q 23500 76 1 1 0 = vQ11_0 :=
  Nodes.first (count := 3) (qQ11_3 next) pQ11_0

end Erdos699.Peaks.Eight.Ord0143.P232
