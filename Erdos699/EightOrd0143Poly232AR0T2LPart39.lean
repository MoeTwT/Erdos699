module

public import Erdos699.EightOrd0143Poly232AR0T2LEdges

/-!
# Rows 39 through 76 for form A, table L, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL02_75 : Nat :=
  fastBlock! L 23500 78 0 2 75 2 vL02_77

private theorem pL02_75 :
    Nodes.pack ((L.drop 75).take 2) 23500 78 0 2 vL02_77 = vL02_75 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_75 (next : Nodes.pack (L.drop 77) 23500 78 0 2 0 = vL02_77) : Nodes.pack (L.drop 75) 23500 78 0 2 0 = vL02_75 :=
  Nodes.suffix (start := 75) (count := 2) next pL02_75

private noncomputable def vL02_72 : Nat :=
  fastBlock! L 23500 78 0 2 72 3 vL02_75

private theorem pL02_72 :
    Nodes.pack ((L.drop 72).take 3) 23500 78 0 2 vL02_75 = vL02_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_72 (next : Nodes.pack (L.drop 77) 23500 78 0 2 0 = vL02_77) : Nodes.pack (L.drop 72) 23500 78 0 2 0 = vL02_72 :=
  Nodes.suffix (start := 72) (count := 3) (qL02_75 next) pL02_72

private noncomputable def vL02_69 : Nat :=
  fastBlock! L 23500 78 0 2 69 3 vL02_72

private theorem pL02_69 :
    Nodes.pack ((L.drop 69).take 3) 23500 78 0 2 vL02_72 = vL02_69 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_69 (next : Nodes.pack (L.drop 77) 23500 78 0 2 0 = vL02_77) : Nodes.pack (L.drop 69) 23500 78 0 2 0 = vL02_69 :=
  Nodes.suffix (start := 69) (count := 3) (qL02_72 next) pL02_69

private noncomputable def vL02_66 : Nat :=
  fastBlock! L 23500 78 0 2 66 3 vL02_69

private theorem pL02_66 :
    Nodes.pack ((L.drop 66).take 3) 23500 78 0 2 vL02_69 = vL02_66 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_66 (next : Nodes.pack (L.drop 77) 23500 78 0 2 0 = vL02_77) : Nodes.pack (L.drop 66) 23500 78 0 2 0 = vL02_66 :=
  Nodes.suffix (start := 66) (count := 3) (qL02_69 next) pL02_66

private noncomputable def vL02_63 : Nat :=
  fastBlock! L 23500 78 0 2 63 3 vL02_66

private theorem pL02_63 :
    Nodes.pack ((L.drop 63).take 3) 23500 78 0 2 vL02_66 = vL02_63 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_63 (next : Nodes.pack (L.drop 77) 23500 78 0 2 0 = vL02_77) : Nodes.pack (L.drop 63) 23500 78 0 2 0 = vL02_63 :=
  Nodes.suffix (start := 63) (count := 3) (qL02_66 next) pL02_63

private noncomputable def vL02_60 : Nat :=
  fastBlock! L 23500 78 0 2 60 3 vL02_63

private theorem pL02_60 :
    Nodes.pack ((L.drop 60).take 3) 23500 78 0 2 vL02_63 = vL02_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_60 (next : Nodes.pack (L.drop 77) 23500 78 0 2 0 = vL02_77) : Nodes.pack (L.drop 60) 23500 78 0 2 0 = vL02_60 :=
  Nodes.suffix (start := 60) (count := 3) (qL02_63 next) pL02_60

private noncomputable def vL02_57 : Nat :=
  fastBlock! L 23500 78 0 2 57 3 vL02_60

private theorem pL02_57 :
    Nodes.pack ((L.drop 57).take 3) 23500 78 0 2 vL02_60 = vL02_57 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_57 (next : Nodes.pack (L.drop 77) 23500 78 0 2 0 = vL02_77) : Nodes.pack (L.drop 57) 23500 78 0 2 0 = vL02_57 :=
  Nodes.suffix (start := 57) (count := 3) (qL02_60 next) pL02_57

private noncomputable def vL02_54 : Nat :=
  fastBlock! L 23500 78 0 2 54 3 vL02_57

private theorem pL02_54 :
    Nodes.pack ((L.drop 54).take 3) 23500 78 0 2 vL02_57 = vL02_54 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_54 (next : Nodes.pack (L.drop 77) 23500 78 0 2 0 = vL02_77) : Nodes.pack (L.drop 54) 23500 78 0 2 0 = vL02_54 :=
  Nodes.suffix (start := 54) (count := 3) (qL02_57 next) pL02_54

private noncomputable def vL02_51 : Nat :=
  fastBlock! L 23500 78 0 2 51 3 vL02_54

private theorem pL02_51 :
    Nodes.pack ((L.drop 51).take 3) 23500 78 0 2 vL02_54 = vL02_51 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_51 (next : Nodes.pack (L.drop 77) 23500 78 0 2 0 = vL02_77) : Nodes.pack (L.drop 51) 23500 78 0 2 0 = vL02_51 :=
  Nodes.suffix (start := 51) (count := 3) (qL02_54 next) pL02_51

private noncomputable def vL02_48 : Nat :=
  fastBlock! L 23500 78 0 2 48 3 vL02_51

private theorem pL02_48 :
    Nodes.pack ((L.drop 48).take 3) 23500 78 0 2 vL02_51 = vL02_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_48 (next : Nodes.pack (L.drop 77) 23500 78 0 2 0 = vL02_77) : Nodes.pack (L.drop 48) 23500 78 0 2 0 = vL02_48 :=
  Nodes.suffix (start := 48) (count := 3) (qL02_51 next) pL02_48

private noncomputable def vL02_45 : Nat :=
  fastBlock! L 23500 78 0 2 45 3 vL02_48

private theorem pL02_45 :
    Nodes.pack ((L.drop 45).take 3) 23500 78 0 2 vL02_48 = vL02_45 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_45 (next : Nodes.pack (L.drop 77) 23500 78 0 2 0 = vL02_77) : Nodes.pack (L.drop 45) 23500 78 0 2 0 = vL02_45 :=
  Nodes.suffix (start := 45) (count := 3) (qL02_48 next) pL02_45

private noncomputable def vL02_42 : Nat :=
  fastBlock! L 23500 78 0 2 42 3 vL02_45

private theorem pL02_42 :
    Nodes.pack ((L.drop 42).take 3) 23500 78 0 2 vL02_45 = vL02_42 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_42 (next : Nodes.pack (L.drop 77) 23500 78 0 2 0 = vL02_77) : Nodes.pack (L.drop 42) 23500 78 0 2 0 = vL02_42 :=
  Nodes.suffix (start := 42) (count := 3) (qL02_45 next) pL02_42

private theorem pL02_39 :
    Nodes.pack ((L.drop 39).take 3) 23500 78 0 2 vL02_42 = vL02_39 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL02_39 (next : Nodes.pack (L.drop 77) 23500 78 0 2 0 = vL02_77) : Nodes.pack (L.drop 39) 23500 78 0 2 0 = vL02_39 :=
  Nodes.suffix (start := 39) (count := 3) (qL02_42 next) pL02_39

end Erdos699.Peaks.Eight.Ord0143.P232
