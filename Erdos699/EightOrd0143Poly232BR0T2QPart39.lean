module

public import Erdos699.EightOrd0143Poly232BR0T2QEdges

/-!
# Rows 39 through 76 for form B, table Q, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ02_75 : Nat :=
  fastBlock! Q 23500 78 0 2 75 2 vQ02_77

private theorem pQ02_75 :
    Nodes.pack ((Q.drop 75).take 2) 23500 78 0 2 vQ02_77 = vQ02_75 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_75 (next : Nodes.pack (Q.drop 77) 23500 78 0 2 0 = vQ02_77) : Nodes.pack (Q.drop 75) 23500 78 0 2 0 = vQ02_75 :=
  Nodes.suffix (start := 75) (count := 2) next pQ02_75

private noncomputable def vQ02_72 : Nat :=
  fastBlock! Q 23500 78 0 2 72 3 vQ02_75

private theorem pQ02_72 :
    Nodes.pack ((Q.drop 72).take 3) 23500 78 0 2 vQ02_75 = vQ02_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_72 (next : Nodes.pack (Q.drop 77) 23500 78 0 2 0 = vQ02_77) : Nodes.pack (Q.drop 72) 23500 78 0 2 0 = vQ02_72 :=
  Nodes.suffix (start := 72) (count := 3) (qQ02_75 next) pQ02_72

private noncomputable def vQ02_69 : Nat :=
  fastBlock! Q 23500 78 0 2 69 3 vQ02_72

private theorem pQ02_69 :
    Nodes.pack ((Q.drop 69).take 3) 23500 78 0 2 vQ02_72 = vQ02_69 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_69 (next : Nodes.pack (Q.drop 77) 23500 78 0 2 0 = vQ02_77) : Nodes.pack (Q.drop 69) 23500 78 0 2 0 = vQ02_69 :=
  Nodes.suffix (start := 69) (count := 3) (qQ02_72 next) pQ02_69

private noncomputable def vQ02_66 : Nat :=
  fastBlock! Q 23500 78 0 2 66 3 vQ02_69

private theorem pQ02_66 :
    Nodes.pack ((Q.drop 66).take 3) 23500 78 0 2 vQ02_69 = vQ02_66 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_66 (next : Nodes.pack (Q.drop 77) 23500 78 0 2 0 = vQ02_77) : Nodes.pack (Q.drop 66) 23500 78 0 2 0 = vQ02_66 :=
  Nodes.suffix (start := 66) (count := 3) (qQ02_69 next) pQ02_66

private noncomputable def vQ02_63 : Nat :=
  fastBlock! Q 23500 78 0 2 63 3 vQ02_66

private theorem pQ02_63 :
    Nodes.pack ((Q.drop 63).take 3) 23500 78 0 2 vQ02_66 = vQ02_63 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_63 (next : Nodes.pack (Q.drop 77) 23500 78 0 2 0 = vQ02_77) : Nodes.pack (Q.drop 63) 23500 78 0 2 0 = vQ02_63 :=
  Nodes.suffix (start := 63) (count := 3) (qQ02_66 next) pQ02_63

private noncomputable def vQ02_60 : Nat :=
  fastBlock! Q 23500 78 0 2 60 3 vQ02_63

private theorem pQ02_60 :
    Nodes.pack ((Q.drop 60).take 3) 23500 78 0 2 vQ02_63 = vQ02_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_60 (next : Nodes.pack (Q.drop 77) 23500 78 0 2 0 = vQ02_77) : Nodes.pack (Q.drop 60) 23500 78 0 2 0 = vQ02_60 :=
  Nodes.suffix (start := 60) (count := 3) (qQ02_63 next) pQ02_60

private noncomputable def vQ02_57 : Nat :=
  fastBlock! Q 23500 78 0 2 57 3 vQ02_60

private theorem pQ02_57 :
    Nodes.pack ((Q.drop 57).take 3) 23500 78 0 2 vQ02_60 = vQ02_57 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_57 (next : Nodes.pack (Q.drop 77) 23500 78 0 2 0 = vQ02_77) : Nodes.pack (Q.drop 57) 23500 78 0 2 0 = vQ02_57 :=
  Nodes.suffix (start := 57) (count := 3) (qQ02_60 next) pQ02_57

private noncomputable def vQ02_54 : Nat :=
  fastBlock! Q 23500 78 0 2 54 3 vQ02_57

private theorem pQ02_54 :
    Nodes.pack ((Q.drop 54).take 3) 23500 78 0 2 vQ02_57 = vQ02_54 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_54 (next : Nodes.pack (Q.drop 77) 23500 78 0 2 0 = vQ02_77) : Nodes.pack (Q.drop 54) 23500 78 0 2 0 = vQ02_54 :=
  Nodes.suffix (start := 54) (count := 3) (qQ02_57 next) pQ02_54

private noncomputable def vQ02_51 : Nat :=
  fastBlock! Q 23500 78 0 2 51 3 vQ02_54

private theorem pQ02_51 :
    Nodes.pack ((Q.drop 51).take 3) 23500 78 0 2 vQ02_54 = vQ02_51 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_51 (next : Nodes.pack (Q.drop 77) 23500 78 0 2 0 = vQ02_77) : Nodes.pack (Q.drop 51) 23500 78 0 2 0 = vQ02_51 :=
  Nodes.suffix (start := 51) (count := 3) (qQ02_54 next) pQ02_51

private noncomputable def vQ02_48 : Nat :=
  fastBlock! Q 23500 78 0 2 48 3 vQ02_51

private theorem pQ02_48 :
    Nodes.pack ((Q.drop 48).take 3) 23500 78 0 2 vQ02_51 = vQ02_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_48 (next : Nodes.pack (Q.drop 77) 23500 78 0 2 0 = vQ02_77) : Nodes.pack (Q.drop 48) 23500 78 0 2 0 = vQ02_48 :=
  Nodes.suffix (start := 48) (count := 3) (qQ02_51 next) pQ02_48

private noncomputable def vQ02_45 : Nat :=
  fastBlock! Q 23500 78 0 2 45 3 vQ02_48

private theorem pQ02_45 :
    Nodes.pack ((Q.drop 45).take 3) 23500 78 0 2 vQ02_48 = vQ02_45 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_45 (next : Nodes.pack (Q.drop 77) 23500 78 0 2 0 = vQ02_77) : Nodes.pack (Q.drop 45) 23500 78 0 2 0 = vQ02_45 :=
  Nodes.suffix (start := 45) (count := 3) (qQ02_48 next) pQ02_45

private noncomputable def vQ02_42 : Nat :=
  fastBlock! Q 23500 78 0 2 42 3 vQ02_45

private theorem pQ02_42 :
    Nodes.pack ((Q.drop 42).take 3) 23500 78 0 2 vQ02_45 = vQ02_42 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_42 (next : Nodes.pack (Q.drop 77) 23500 78 0 2 0 = vQ02_77) : Nodes.pack (Q.drop 42) 23500 78 0 2 0 = vQ02_42 :=
  Nodes.suffix (start := 42) (count := 3) (qQ02_45 next) pQ02_42

private theorem pQ02_39 :
    Nodes.pack ((Q.drop 39).take 3) 23500 78 0 2 vQ02_42 = vQ02_39 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ02_39 (next : Nodes.pack (Q.drop 77) 23500 78 0 2 0 = vQ02_77) : Nodes.pack (Q.drop 39) 23500 78 0 2 0 = vQ02_39 :=
  Nodes.suffix (start := 39) (count := 3) (qQ02_42 next) pQ02_39

end Erdos699.Peaks.Eight.Ord0143.P232
