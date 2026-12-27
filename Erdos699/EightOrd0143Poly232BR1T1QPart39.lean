module

public import Erdos699.EightOrd0143Poly232BR1T1QEdges

/-!
# Rows 39 through 76 for form B, table Q, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ11_75 : Nat :=
  fastBlock! Q 23500 76 1 1 75 2 vQ11_77

private theorem pQ11_75 :
    Nodes.pack ((Q.drop 75).take 2) 23500 76 1 1 vQ11_77 = vQ11_75 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_75 (next : Nodes.pack (Q.drop 77) 23500 76 1 1 0 = vQ11_77) : Nodes.pack (Q.drop 75) 23500 76 1 1 0 = vQ11_75 :=
  Nodes.suffix (start := 75) (count := 2) next pQ11_75

private noncomputable def vQ11_72 : Nat :=
  fastBlock! Q 23500 76 1 1 72 3 vQ11_75

private theorem pQ11_72 :
    Nodes.pack ((Q.drop 72).take 3) 23500 76 1 1 vQ11_75 = vQ11_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_72 (next : Nodes.pack (Q.drop 77) 23500 76 1 1 0 = vQ11_77) : Nodes.pack (Q.drop 72) 23500 76 1 1 0 = vQ11_72 :=
  Nodes.suffix (start := 72) (count := 3) (qQ11_75 next) pQ11_72

private noncomputable def vQ11_69 : Nat :=
  fastBlock! Q 23500 76 1 1 69 3 vQ11_72

private theorem pQ11_69 :
    Nodes.pack ((Q.drop 69).take 3) 23500 76 1 1 vQ11_72 = vQ11_69 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_69 (next : Nodes.pack (Q.drop 77) 23500 76 1 1 0 = vQ11_77) : Nodes.pack (Q.drop 69) 23500 76 1 1 0 = vQ11_69 :=
  Nodes.suffix (start := 69) (count := 3) (qQ11_72 next) pQ11_69

private noncomputable def vQ11_66 : Nat :=
  fastBlock! Q 23500 76 1 1 66 3 vQ11_69

private theorem pQ11_66 :
    Nodes.pack ((Q.drop 66).take 3) 23500 76 1 1 vQ11_69 = vQ11_66 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_66 (next : Nodes.pack (Q.drop 77) 23500 76 1 1 0 = vQ11_77) : Nodes.pack (Q.drop 66) 23500 76 1 1 0 = vQ11_66 :=
  Nodes.suffix (start := 66) (count := 3) (qQ11_69 next) pQ11_66

private noncomputable def vQ11_63 : Nat :=
  fastBlock! Q 23500 76 1 1 63 3 vQ11_66

private theorem pQ11_63 :
    Nodes.pack ((Q.drop 63).take 3) 23500 76 1 1 vQ11_66 = vQ11_63 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_63 (next : Nodes.pack (Q.drop 77) 23500 76 1 1 0 = vQ11_77) : Nodes.pack (Q.drop 63) 23500 76 1 1 0 = vQ11_63 :=
  Nodes.suffix (start := 63) (count := 3) (qQ11_66 next) pQ11_63

private noncomputable def vQ11_60 : Nat :=
  fastBlock! Q 23500 76 1 1 60 3 vQ11_63

private theorem pQ11_60 :
    Nodes.pack ((Q.drop 60).take 3) 23500 76 1 1 vQ11_63 = vQ11_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_60 (next : Nodes.pack (Q.drop 77) 23500 76 1 1 0 = vQ11_77) : Nodes.pack (Q.drop 60) 23500 76 1 1 0 = vQ11_60 :=
  Nodes.suffix (start := 60) (count := 3) (qQ11_63 next) pQ11_60

private noncomputable def vQ11_57 : Nat :=
  fastBlock! Q 23500 76 1 1 57 3 vQ11_60

private theorem pQ11_57 :
    Nodes.pack ((Q.drop 57).take 3) 23500 76 1 1 vQ11_60 = vQ11_57 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_57 (next : Nodes.pack (Q.drop 77) 23500 76 1 1 0 = vQ11_77) : Nodes.pack (Q.drop 57) 23500 76 1 1 0 = vQ11_57 :=
  Nodes.suffix (start := 57) (count := 3) (qQ11_60 next) pQ11_57

private noncomputable def vQ11_54 : Nat :=
  fastBlock! Q 23500 76 1 1 54 3 vQ11_57

private theorem pQ11_54 :
    Nodes.pack ((Q.drop 54).take 3) 23500 76 1 1 vQ11_57 = vQ11_54 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_54 (next : Nodes.pack (Q.drop 77) 23500 76 1 1 0 = vQ11_77) : Nodes.pack (Q.drop 54) 23500 76 1 1 0 = vQ11_54 :=
  Nodes.suffix (start := 54) (count := 3) (qQ11_57 next) pQ11_54

private noncomputable def vQ11_51 : Nat :=
  fastBlock! Q 23500 76 1 1 51 3 vQ11_54

private theorem pQ11_51 :
    Nodes.pack ((Q.drop 51).take 3) 23500 76 1 1 vQ11_54 = vQ11_51 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_51 (next : Nodes.pack (Q.drop 77) 23500 76 1 1 0 = vQ11_77) : Nodes.pack (Q.drop 51) 23500 76 1 1 0 = vQ11_51 :=
  Nodes.suffix (start := 51) (count := 3) (qQ11_54 next) pQ11_51

private noncomputable def vQ11_48 : Nat :=
  fastBlock! Q 23500 76 1 1 48 3 vQ11_51

private theorem pQ11_48 :
    Nodes.pack ((Q.drop 48).take 3) 23500 76 1 1 vQ11_51 = vQ11_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_48 (next : Nodes.pack (Q.drop 77) 23500 76 1 1 0 = vQ11_77) : Nodes.pack (Q.drop 48) 23500 76 1 1 0 = vQ11_48 :=
  Nodes.suffix (start := 48) (count := 3) (qQ11_51 next) pQ11_48

private noncomputable def vQ11_45 : Nat :=
  fastBlock! Q 23500 76 1 1 45 3 vQ11_48

private theorem pQ11_45 :
    Nodes.pack ((Q.drop 45).take 3) 23500 76 1 1 vQ11_48 = vQ11_45 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_45 (next : Nodes.pack (Q.drop 77) 23500 76 1 1 0 = vQ11_77) : Nodes.pack (Q.drop 45) 23500 76 1 1 0 = vQ11_45 :=
  Nodes.suffix (start := 45) (count := 3) (qQ11_48 next) pQ11_45

private noncomputable def vQ11_42 : Nat :=
  fastBlock! Q 23500 76 1 1 42 3 vQ11_45

private theorem pQ11_42 :
    Nodes.pack ((Q.drop 42).take 3) 23500 76 1 1 vQ11_45 = vQ11_42 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_42 (next : Nodes.pack (Q.drop 77) 23500 76 1 1 0 = vQ11_77) : Nodes.pack (Q.drop 42) 23500 76 1 1 0 = vQ11_42 :=
  Nodes.suffix (start := 42) (count := 3) (qQ11_45 next) pQ11_42

private theorem pQ11_39 :
    Nodes.pack ((Q.drop 39).take 3) 23500 76 1 1 vQ11_42 = vQ11_39 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ11_39 (next : Nodes.pack (Q.drop 77) 23500 76 1 1 0 = vQ11_77) : Nodes.pack (Q.drop 39) 23500 76 1 1 0 = vQ11_39 :=
  Nodes.suffix (start := 39) (count := 3) (qQ11_42 next) pQ11_39

end Erdos699.Peaks.Eight.Ord0143.P232
