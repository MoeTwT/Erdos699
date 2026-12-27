module

public import Erdos699.EightOrd0143Poly232BR3T3QEdges

/-!
# Rows 0 through 46 for form B, table Q, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ33_45 : Nat :=
  fastBlock! Q 23500 66 3 3 45 2 vQ33_47

private theorem pQ33_45 :
    Nodes.pack ((Q.drop 45).take 2) 23500 66 3 3 vQ33_47 = vQ33_45 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_45 (next : Nodes.pack (Q.drop 47) 23500 66 3 3 0 = vQ33_47) : Nodes.pack (Q.drop 45) 23500 66 3 3 0 = vQ33_45 :=
  Nodes.suffix (start := 45) (count := 2) next pQ33_45

private noncomputable def vQ33_42 : Nat :=
  fastBlock! Q 23500 66 3 3 42 3 vQ33_45

private theorem pQ33_42 :
    Nodes.pack ((Q.drop 42).take 3) 23500 66 3 3 vQ33_45 = vQ33_42 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_42 (next : Nodes.pack (Q.drop 47) 23500 66 3 3 0 = vQ33_47) : Nodes.pack (Q.drop 42) 23500 66 3 3 0 = vQ33_42 :=
  Nodes.suffix (start := 42) (count := 3) (qQ33_45 next) pQ33_42

private noncomputable def vQ33_39 : Nat :=
  fastBlock! Q 23500 66 3 3 39 3 vQ33_42

private theorem pQ33_39 :
    Nodes.pack ((Q.drop 39).take 3) 23500 66 3 3 vQ33_42 = vQ33_39 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_39 (next : Nodes.pack (Q.drop 47) 23500 66 3 3 0 = vQ33_47) : Nodes.pack (Q.drop 39) 23500 66 3 3 0 = vQ33_39 :=
  Nodes.suffix (start := 39) (count := 3) (qQ33_42 next) pQ33_39

private noncomputable def vQ33_36 : Nat :=
  fastBlock! Q 23500 66 3 3 36 3 vQ33_39

private theorem pQ33_36 :
    Nodes.pack ((Q.drop 36).take 3) 23500 66 3 3 vQ33_39 = vQ33_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_36 (next : Nodes.pack (Q.drop 47) 23500 66 3 3 0 = vQ33_47) : Nodes.pack (Q.drop 36) 23500 66 3 3 0 = vQ33_36 :=
  Nodes.suffix (start := 36) (count := 3) (qQ33_39 next) pQ33_36

private noncomputable def vQ33_33 : Nat :=
  fastBlock! Q 23500 66 3 3 33 3 vQ33_36

private theorem pQ33_33 :
    Nodes.pack ((Q.drop 33).take 3) 23500 66 3 3 vQ33_36 = vQ33_33 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_33 (next : Nodes.pack (Q.drop 47) 23500 66 3 3 0 = vQ33_47) : Nodes.pack (Q.drop 33) 23500 66 3 3 0 = vQ33_33 :=
  Nodes.suffix (start := 33) (count := 3) (qQ33_36 next) pQ33_33

private noncomputable def vQ33_30 : Nat :=
  fastBlock! Q 23500 66 3 3 30 3 vQ33_33

private theorem pQ33_30 :
    Nodes.pack ((Q.drop 30).take 3) 23500 66 3 3 vQ33_33 = vQ33_30 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_30 (next : Nodes.pack (Q.drop 47) 23500 66 3 3 0 = vQ33_47) : Nodes.pack (Q.drop 30) 23500 66 3 3 0 = vQ33_30 :=
  Nodes.suffix (start := 30) (count := 3) (qQ33_33 next) pQ33_30

private noncomputable def vQ33_27 : Nat :=
  fastBlock! Q 23500 66 3 3 27 3 vQ33_30

private theorem pQ33_27 :
    Nodes.pack ((Q.drop 27).take 3) 23500 66 3 3 vQ33_30 = vQ33_27 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_27 (next : Nodes.pack (Q.drop 47) 23500 66 3 3 0 = vQ33_47) : Nodes.pack (Q.drop 27) 23500 66 3 3 0 = vQ33_27 :=
  Nodes.suffix (start := 27) (count := 3) (qQ33_30 next) pQ33_27

private noncomputable def vQ33_24 : Nat :=
  fastBlock! Q 23500 66 3 3 24 3 vQ33_27

private theorem pQ33_24 :
    Nodes.pack ((Q.drop 24).take 3) 23500 66 3 3 vQ33_27 = vQ33_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_24 (next : Nodes.pack (Q.drop 47) 23500 66 3 3 0 = vQ33_47) : Nodes.pack (Q.drop 24) 23500 66 3 3 0 = vQ33_24 :=
  Nodes.suffix (start := 24) (count := 3) (qQ33_27 next) pQ33_24

private noncomputable def vQ33_21 : Nat :=
  fastBlock! Q 23500 66 3 3 21 3 vQ33_24

private theorem pQ33_21 :
    Nodes.pack ((Q.drop 21).take 3) 23500 66 3 3 vQ33_24 = vQ33_21 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_21 (next : Nodes.pack (Q.drop 47) 23500 66 3 3 0 = vQ33_47) : Nodes.pack (Q.drop 21) 23500 66 3 3 0 = vQ33_21 :=
  Nodes.suffix (start := 21) (count := 3) (qQ33_24 next) pQ33_21

private noncomputable def vQ33_18 : Nat :=
  fastBlock! Q 23500 66 3 3 18 3 vQ33_21

private theorem pQ33_18 :
    Nodes.pack ((Q.drop 18).take 3) 23500 66 3 3 vQ33_21 = vQ33_18 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_18 (next : Nodes.pack (Q.drop 47) 23500 66 3 3 0 = vQ33_47) : Nodes.pack (Q.drop 18) 23500 66 3 3 0 = vQ33_18 :=
  Nodes.suffix (start := 18) (count := 3) (qQ33_21 next) pQ33_18

private noncomputable def vQ33_15 : Nat :=
  fastBlock! Q 23500 66 3 3 15 3 vQ33_18

private theorem pQ33_15 :
    Nodes.pack ((Q.drop 15).take 3) 23500 66 3 3 vQ33_18 = vQ33_15 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_15 (next : Nodes.pack (Q.drop 47) 23500 66 3 3 0 = vQ33_47) : Nodes.pack (Q.drop 15) 23500 66 3 3 0 = vQ33_15 :=
  Nodes.suffix (start := 15) (count := 3) (qQ33_18 next) pQ33_15

private noncomputable def vQ33_12 : Nat :=
  fastBlock! Q 23500 66 3 3 12 3 vQ33_15

private theorem pQ33_12 :
    Nodes.pack ((Q.drop 12).take 3) 23500 66 3 3 vQ33_15 = vQ33_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_12 (next : Nodes.pack (Q.drop 47) 23500 66 3 3 0 = vQ33_47) : Nodes.pack (Q.drop 12) 23500 66 3 3 0 = vQ33_12 :=
  Nodes.suffix (start := 12) (count := 3) (qQ33_15 next) pQ33_12

private noncomputable def vQ33_9 : Nat :=
  fastBlock! Q 23500 66 3 3 9 3 vQ33_12

private theorem pQ33_9 :
    Nodes.pack ((Q.drop 9).take 3) 23500 66 3 3 vQ33_12 = vQ33_9 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_9 (next : Nodes.pack (Q.drop 47) 23500 66 3 3 0 = vQ33_47) : Nodes.pack (Q.drop 9) 23500 66 3 3 0 = vQ33_9 :=
  Nodes.suffix (start := 9) (count := 3) (qQ33_12 next) pQ33_9

private noncomputable def vQ33_6 : Nat :=
  fastBlock! Q 23500 66 3 3 6 3 vQ33_9

private theorem pQ33_6 :
    Nodes.pack ((Q.drop 6).take 3) 23500 66 3 3 vQ33_9 = vQ33_6 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_6 (next : Nodes.pack (Q.drop 47) 23500 66 3 3 0 = vQ33_47) : Nodes.pack (Q.drop 6) 23500 66 3 3 0 = vQ33_6 :=
  Nodes.suffix (start := 6) (count := 3) (qQ33_9 next) pQ33_6

private noncomputable def vQ33_3 : Nat :=
  fastBlock! Q 23500 66 3 3 3 3 vQ33_6

private theorem pQ33_3 :
    Nodes.pack ((Q.drop 3).take 3) 23500 66 3 3 vQ33_6 = vQ33_3 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_3 (next : Nodes.pack (Q.drop 47) 23500 66 3 3 0 = vQ33_47) : Nodes.pack (Q.drop 3) 23500 66 3 3 0 = vQ33_3 :=
  Nodes.suffix (start := 3) (count := 3) (qQ33_6 next) pQ33_3

private theorem pQ33_0 :
    Nodes.pack (Q.take 3) 23500 66 3 3 vQ33_3 = vQ33_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ33_0 (next : Nodes.pack (Q.drop 47) 23500 66 3 3 0 = vQ33_47) : Nodes.pack Q 23500 66 3 3 0 = vQ33_0 :=
  Nodes.first (count := 3) (qQ33_3 next) pQ33_0

end Erdos699.Peaks.Eight.Ord0143.P232
