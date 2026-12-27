module

public import Erdos699.EightOrd0143Poly232BR0T2QEdges

/-!
# Rows 0 through 38 for form B, table Q, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ02_36 : Nat :=
  fastBlock! Q 23500 78 0 2 36 3 vQ02_39

private theorem pQ02_36 :
    Nodes.pack ((Q.drop 36).take 3) 23500 78 0 2 vQ02_39 = vQ02_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_36 (next : Nodes.pack (Q.drop 39) 23500 78 0 2 0 = vQ02_39) : Nodes.pack (Q.drop 36) 23500 78 0 2 0 = vQ02_36 :=
  Nodes.suffix (start := 36) (count := 3) next pQ02_36

private noncomputable def vQ02_33 : Nat :=
  fastBlock! Q 23500 78 0 2 33 3 vQ02_36

private theorem pQ02_33 :
    Nodes.pack ((Q.drop 33).take 3) 23500 78 0 2 vQ02_36 = vQ02_33 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_33 (next : Nodes.pack (Q.drop 39) 23500 78 0 2 0 = vQ02_39) : Nodes.pack (Q.drop 33) 23500 78 0 2 0 = vQ02_33 :=
  Nodes.suffix (start := 33) (count := 3) (qQ02_36 next) pQ02_33

private noncomputable def vQ02_30 : Nat :=
  fastBlock! Q 23500 78 0 2 30 3 vQ02_33

private theorem pQ02_30 :
    Nodes.pack ((Q.drop 30).take 3) 23500 78 0 2 vQ02_33 = vQ02_30 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_30 (next : Nodes.pack (Q.drop 39) 23500 78 0 2 0 = vQ02_39) : Nodes.pack (Q.drop 30) 23500 78 0 2 0 = vQ02_30 :=
  Nodes.suffix (start := 30) (count := 3) (qQ02_33 next) pQ02_30

private noncomputable def vQ02_27 : Nat :=
  fastBlock! Q 23500 78 0 2 27 3 vQ02_30

private theorem pQ02_27 :
    Nodes.pack ((Q.drop 27).take 3) 23500 78 0 2 vQ02_30 = vQ02_27 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_27 (next : Nodes.pack (Q.drop 39) 23500 78 0 2 0 = vQ02_39) : Nodes.pack (Q.drop 27) 23500 78 0 2 0 = vQ02_27 :=
  Nodes.suffix (start := 27) (count := 3) (qQ02_30 next) pQ02_27

private noncomputable def vQ02_24 : Nat :=
  fastBlock! Q 23500 78 0 2 24 3 vQ02_27

private theorem pQ02_24 :
    Nodes.pack ((Q.drop 24).take 3) 23500 78 0 2 vQ02_27 = vQ02_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_24 (next : Nodes.pack (Q.drop 39) 23500 78 0 2 0 = vQ02_39) : Nodes.pack (Q.drop 24) 23500 78 0 2 0 = vQ02_24 :=
  Nodes.suffix (start := 24) (count := 3) (qQ02_27 next) pQ02_24

private noncomputable def vQ02_21 : Nat :=
  fastBlock! Q 23500 78 0 2 21 3 vQ02_24

private theorem pQ02_21 :
    Nodes.pack ((Q.drop 21).take 3) 23500 78 0 2 vQ02_24 = vQ02_21 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_21 (next : Nodes.pack (Q.drop 39) 23500 78 0 2 0 = vQ02_39) : Nodes.pack (Q.drop 21) 23500 78 0 2 0 = vQ02_21 :=
  Nodes.suffix (start := 21) (count := 3) (qQ02_24 next) pQ02_21

private noncomputable def vQ02_18 : Nat :=
  fastBlock! Q 23500 78 0 2 18 3 vQ02_21

private theorem pQ02_18 :
    Nodes.pack ((Q.drop 18).take 3) 23500 78 0 2 vQ02_21 = vQ02_18 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_18 (next : Nodes.pack (Q.drop 39) 23500 78 0 2 0 = vQ02_39) : Nodes.pack (Q.drop 18) 23500 78 0 2 0 = vQ02_18 :=
  Nodes.suffix (start := 18) (count := 3) (qQ02_21 next) pQ02_18

private noncomputable def vQ02_15 : Nat :=
  fastBlock! Q 23500 78 0 2 15 3 vQ02_18

private theorem pQ02_15 :
    Nodes.pack ((Q.drop 15).take 3) 23500 78 0 2 vQ02_18 = vQ02_15 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_15 (next : Nodes.pack (Q.drop 39) 23500 78 0 2 0 = vQ02_39) : Nodes.pack (Q.drop 15) 23500 78 0 2 0 = vQ02_15 :=
  Nodes.suffix (start := 15) (count := 3) (qQ02_18 next) pQ02_15

private noncomputable def vQ02_12 : Nat :=
  fastBlock! Q 23500 78 0 2 12 3 vQ02_15

private theorem pQ02_12 :
    Nodes.pack ((Q.drop 12).take 3) 23500 78 0 2 vQ02_15 = vQ02_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_12 (next : Nodes.pack (Q.drop 39) 23500 78 0 2 0 = vQ02_39) : Nodes.pack (Q.drop 12) 23500 78 0 2 0 = vQ02_12 :=
  Nodes.suffix (start := 12) (count := 3) (qQ02_15 next) pQ02_12

private noncomputable def vQ02_9 : Nat :=
  fastBlock! Q 23500 78 0 2 9 3 vQ02_12

private theorem pQ02_9 :
    Nodes.pack ((Q.drop 9).take 3) 23500 78 0 2 vQ02_12 = vQ02_9 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_9 (next : Nodes.pack (Q.drop 39) 23500 78 0 2 0 = vQ02_39) : Nodes.pack (Q.drop 9) 23500 78 0 2 0 = vQ02_9 :=
  Nodes.suffix (start := 9) (count := 3) (qQ02_12 next) pQ02_9

private noncomputable def vQ02_6 : Nat :=
  fastBlock! Q 23500 78 0 2 6 3 vQ02_9

private theorem pQ02_6 :
    Nodes.pack ((Q.drop 6).take 3) 23500 78 0 2 vQ02_9 = vQ02_6 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_6 (next : Nodes.pack (Q.drop 39) 23500 78 0 2 0 = vQ02_39) : Nodes.pack (Q.drop 6) 23500 78 0 2 0 = vQ02_6 :=
  Nodes.suffix (start := 6) (count := 3) (qQ02_9 next) pQ02_6

private noncomputable def vQ02_3 : Nat :=
  fastBlock! Q 23500 78 0 2 3 3 vQ02_6

private theorem pQ02_3 :
    Nodes.pack ((Q.drop 3).take 3) 23500 78 0 2 vQ02_6 = vQ02_3 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_3 (next : Nodes.pack (Q.drop 39) 23500 78 0 2 0 = vQ02_39) : Nodes.pack (Q.drop 3) 23500 78 0 2 0 = vQ02_3 :=
  Nodes.suffix (start := 3) (count := 3) (qQ02_6 next) pQ02_3

private theorem pQ02_0 :
    Nodes.pack (Q.take 3) 23500 78 0 2 vQ02_3 = vQ02_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ02_0 (next : Nodes.pack (Q.drop 39) 23500 78 0 2 0 = vQ02_39) : Nodes.pack Q 23500 78 0 2 0 = vQ02_0 :=
  Nodes.first (count := 3) (qQ02_3 next) pQ02_0

end Erdos699.Peaks.Eight.Ord0143.P232
