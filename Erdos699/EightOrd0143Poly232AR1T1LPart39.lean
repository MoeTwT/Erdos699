module

public import Erdos699.EightOrd0143Poly232AR1T1LEdges

/-!
# Rows 39 through 76 for form A, table L, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL11_75 : Nat :=
  fastBlock! L 23500 76 1 1 75 2 vL11_77

private theorem pL11_75 :
    Nodes.pack ((L.drop 75).take 2) 23500 76 1 1 vL11_77 = vL11_75 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_75 (next : Nodes.pack (L.drop 77) 23500 76 1 1 0 = vL11_77) : Nodes.pack (L.drop 75) 23500 76 1 1 0 = vL11_75 :=
  Nodes.suffix (start := 75) (count := 2) next pL11_75

private noncomputable def vL11_72 : Nat :=
  fastBlock! L 23500 76 1 1 72 3 vL11_75

private theorem pL11_72 :
    Nodes.pack ((L.drop 72).take 3) 23500 76 1 1 vL11_75 = vL11_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_72 (next : Nodes.pack (L.drop 77) 23500 76 1 1 0 = vL11_77) : Nodes.pack (L.drop 72) 23500 76 1 1 0 = vL11_72 :=
  Nodes.suffix (start := 72) (count := 3) (qL11_75 next) pL11_72

private noncomputable def vL11_69 : Nat :=
  fastBlock! L 23500 76 1 1 69 3 vL11_72

private theorem pL11_69 :
    Nodes.pack ((L.drop 69).take 3) 23500 76 1 1 vL11_72 = vL11_69 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_69 (next : Nodes.pack (L.drop 77) 23500 76 1 1 0 = vL11_77) : Nodes.pack (L.drop 69) 23500 76 1 1 0 = vL11_69 :=
  Nodes.suffix (start := 69) (count := 3) (qL11_72 next) pL11_69

private noncomputable def vL11_66 : Nat :=
  fastBlock! L 23500 76 1 1 66 3 vL11_69

private theorem pL11_66 :
    Nodes.pack ((L.drop 66).take 3) 23500 76 1 1 vL11_69 = vL11_66 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_66 (next : Nodes.pack (L.drop 77) 23500 76 1 1 0 = vL11_77) : Nodes.pack (L.drop 66) 23500 76 1 1 0 = vL11_66 :=
  Nodes.suffix (start := 66) (count := 3) (qL11_69 next) pL11_66

private noncomputable def vL11_63 : Nat :=
  fastBlock! L 23500 76 1 1 63 3 vL11_66

private theorem pL11_63 :
    Nodes.pack ((L.drop 63).take 3) 23500 76 1 1 vL11_66 = vL11_63 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_63 (next : Nodes.pack (L.drop 77) 23500 76 1 1 0 = vL11_77) : Nodes.pack (L.drop 63) 23500 76 1 1 0 = vL11_63 :=
  Nodes.suffix (start := 63) (count := 3) (qL11_66 next) pL11_63

private noncomputable def vL11_60 : Nat :=
  fastBlock! L 23500 76 1 1 60 3 vL11_63

private theorem pL11_60 :
    Nodes.pack ((L.drop 60).take 3) 23500 76 1 1 vL11_63 = vL11_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_60 (next : Nodes.pack (L.drop 77) 23500 76 1 1 0 = vL11_77) : Nodes.pack (L.drop 60) 23500 76 1 1 0 = vL11_60 :=
  Nodes.suffix (start := 60) (count := 3) (qL11_63 next) pL11_60

private noncomputable def vL11_57 : Nat :=
  fastBlock! L 23500 76 1 1 57 3 vL11_60

private theorem pL11_57 :
    Nodes.pack ((L.drop 57).take 3) 23500 76 1 1 vL11_60 = vL11_57 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_57 (next : Nodes.pack (L.drop 77) 23500 76 1 1 0 = vL11_77) : Nodes.pack (L.drop 57) 23500 76 1 1 0 = vL11_57 :=
  Nodes.suffix (start := 57) (count := 3) (qL11_60 next) pL11_57

private noncomputable def vL11_54 : Nat :=
  fastBlock! L 23500 76 1 1 54 3 vL11_57

private theorem pL11_54 :
    Nodes.pack ((L.drop 54).take 3) 23500 76 1 1 vL11_57 = vL11_54 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_54 (next : Nodes.pack (L.drop 77) 23500 76 1 1 0 = vL11_77) : Nodes.pack (L.drop 54) 23500 76 1 1 0 = vL11_54 :=
  Nodes.suffix (start := 54) (count := 3) (qL11_57 next) pL11_54

private noncomputable def vL11_51 : Nat :=
  fastBlock! L 23500 76 1 1 51 3 vL11_54

private theorem pL11_51 :
    Nodes.pack ((L.drop 51).take 3) 23500 76 1 1 vL11_54 = vL11_51 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_51 (next : Nodes.pack (L.drop 77) 23500 76 1 1 0 = vL11_77) : Nodes.pack (L.drop 51) 23500 76 1 1 0 = vL11_51 :=
  Nodes.suffix (start := 51) (count := 3) (qL11_54 next) pL11_51

private noncomputable def vL11_48 : Nat :=
  fastBlock! L 23500 76 1 1 48 3 vL11_51

private theorem pL11_48 :
    Nodes.pack ((L.drop 48).take 3) 23500 76 1 1 vL11_51 = vL11_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_48 (next : Nodes.pack (L.drop 77) 23500 76 1 1 0 = vL11_77) : Nodes.pack (L.drop 48) 23500 76 1 1 0 = vL11_48 :=
  Nodes.suffix (start := 48) (count := 3) (qL11_51 next) pL11_48

private noncomputable def vL11_45 : Nat :=
  fastBlock! L 23500 76 1 1 45 3 vL11_48

private theorem pL11_45 :
    Nodes.pack ((L.drop 45).take 3) 23500 76 1 1 vL11_48 = vL11_45 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_45 (next : Nodes.pack (L.drop 77) 23500 76 1 1 0 = vL11_77) : Nodes.pack (L.drop 45) 23500 76 1 1 0 = vL11_45 :=
  Nodes.suffix (start := 45) (count := 3) (qL11_48 next) pL11_45

private noncomputable def vL11_42 : Nat :=
  fastBlock! L 23500 76 1 1 42 3 vL11_45

private theorem pL11_42 :
    Nodes.pack ((L.drop 42).take 3) 23500 76 1 1 vL11_45 = vL11_42 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_42 (next : Nodes.pack (L.drop 77) 23500 76 1 1 0 = vL11_77) : Nodes.pack (L.drop 42) 23500 76 1 1 0 = vL11_42 :=
  Nodes.suffix (start := 42) (count := 3) (qL11_45 next) pL11_42

private theorem pL11_39 :
    Nodes.pack ((L.drop 39).take 3) 23500 76 1 1 vL11_42 = vL11_39 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL11_39 (next : Nodes.pack (L.drop 77) 23500 76 1 1 0 = vL11_77) : Nodes.pack (L.drop 39) 23500 76 1 1 0 = vL11_39 :=
  Nodes.suffix (start := 39) (count := 3) (qL11_42 next) pL11_39

end Erdos699.Peaks.Eight.Ord0143.P232
