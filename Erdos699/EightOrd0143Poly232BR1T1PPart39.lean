module

public import Erdos699.EightOrd0143Poly232BR1T1PEdges

/-!
# Rows 39 through 76 for form B, table P, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP11_75 : Nat :=
  fastBlock! P 23500 76 1 1 75 2 vP11_77

private theorem pP11_75 :
    Nodes.pack ((P.drop 75).take 2) 23500 76 1 1 vP11_77 = vP11_75 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_75 (next : Nodes.pack (P.drop 77) 23500 76 1 1 0 = vP11_77) : Nodes.pack (P.drop 75) 23500 76 1 1 0 = vP11_75 :=
  Nodes.suffix (start := 75) (count := 2) next pP11_75

private noncomputable def vP11_72 : Nat :=
  fastBlock! P 23500 76 1 1 72 3 vP11_75

private theorem pP11_72 :
    Nodes.pack ((P.drop 72).take 3) 23500 76 1 1 vP11_75 = vP11_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_72 (next : Nodes.pack (P.drop 77) 23500 76 1 1 0 = vP11_77) : Nodes.pack (P.drop 72) 23500 76 1 1 0 = vP11_72 :=
  Nodes.suffix (start := 72) (count := 3) (qP11_75 next) pP11_72

private noncomputable def vP11_69 : Nat :=
  fastBlock! P 23500 76 1 1 69 3 vP11_72

private theorem pP11_69 :
    Nodes.pack ((P.drop 69).take 3) 23500 76 1 1 vP11_72 = vP11_69 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_69 (next : Nodes.pack (P.drop 77) 23500 76 1 1 0 = vP11_77) : Nodes.pack (P.drop 69) 23500 76 1 1 0 = vP11_69 :=
  Nodes.suffix (start := 69) (count := 3) (qP11_72 next) pP11_69

private noncomputable def vP11_66 : Nat :=
  fastBlock! P 23500 76 1 1 66 3 vP11_69

private theorem pP11_66 :
    Nodes.pack ((P.drop 66).take 3) 23500 76 1 1 vP11_69 = vP11_66 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_66 (next : Nodes.pack (P.drop 77) 23500 76 1 1 0 = vP11_77) : Nodes.pack (P.drop 66) 23500 76 1 1 0 = vP11_66 :=
  Nodes.suffix (start := 66) (count := 3) (qP11_69 next) pP11_66

private noncomputable def vP11_63 : Nat :=
  fastBlock! P 23500 76 1 1 63 3 vP11_66

private theorem pP11_63 :
    Nodes.pack ((P.drop 63).take 3) 23500 76 1 1 vP11_66 = vP11_63 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_63 (next : Nodes.pack (P.drop 77) 23500 76 1 1 0 = vP11_77) : Nodes.pack (P.drop 63) 23500 76 1 1 0 = vP11_63 :=
  Nodes.suffix (start := 63) (count := 3) (qP11_66 next) pP11_63

private noncomputable def vP11_60 : Nat :=
  fastBlock! P 23500 76 1 1 60 3 vP11_63

private theorem pP11_60 :
    Nodes.pack ((P.drop 60).take 3) 23500 76 1 1 vP11_63 = vP11_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_60 (next : Nodes.pack (P.drop 77) 23500 76 1 1 0 = vP11_77) : Nodes.pack (P.drop 60) 23500 76 1 1 0 = vP11_60 :=
  Nodes.suffix (start := 60) (count := 3) (qP11_63 next) pP11_60

private noncomputable def vP11_57 : Nat :=
  fastBlock! P 23500 76 1 1 57 3 vP11_60

private theorem pP11_57 :
    Nodes.pack ((P.drop 57).take 3) 23500 76 1 1 vP11_60 = vP11_57 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_57 (next : Nodes.pack (P.drop 77) 23500 76 1 1 0 = vP11_77) : Nodes.pack (P.drop 57) 23500 76 1 1 0 = vP11_57 :=
  Nodes.suffix (start := 57) (count := 3) (qP11_60 next) pP11_57

private noncomputable def vP11_54 : Nat :=
  fastBlock! P 23500 76 1 1 54 3 vP11_57

private theorem pP11_54 :
    Nodes.pack ((P.drop 54).take 3) 23500 76 1 1 vP11_57 = vP11_54 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_54 (next : Nodes.pack (P.drop 77) 23500 76 1 1 0 = vP11_77) : Nodes.pack (P.drop 54) 23500 76 1 1 0 = vP11_54 :=
  Nodes.suffix (start := 54) (count := 3) (qP11_57 next) pP11_54

private noncomputable def vP11_51 : Nat :=
  fastBlock! P 23500 76 1 1 51 3 vP11_54

private theorem pP11_51 :
    Nodes.pack ((P.drop 51).take 3) 23500 76 1 1 vP11_54 = vP11_51 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_51 (next : Nodes.pack (P.drop 77) 23500 76 1 1 0 = vP11_77) : Nodes.pack (P.drop 51) 23500 76 1 1 0 = vP11_51 :=
  Nodes.suffix (start := 51) (count := 3) (qP11_54 next) pP11_51

private noncomputable def vP11_48 : Nat :=
  fastBlock! P 23500 76 1 1 48 3 vP11_51

private theorem pP11_48 :
    Nodes.pack ((P.drop 48).take 3) 23500 76 1 1 vP11_51 = vP11_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_48 (next : Nodes.pack (P.drop 77) 23500 76 1 1 0 = vP11_77) : Nodes.pack (P.drop 48) 23500 76 1 1 0 = vP11_48 :=
  Nodes.suffix (start := 48) (count := 3) (qP11_51 next) pP11_48

private noncomputable def vP11_45 : Nat :=
  fastBlock! P 23500 76 1 1 45 3 vP11_48

private theorem pP11_45 :
    Nodes.pack ((P.drop 45).take 3) 23500 76 1 1 vP11_48 = vP11_45 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_45 (next : Nodes.pack (P.drop 77) 23500 76 1 1 0 = vP11_77) : Nodes.pack (P.drop 45) 23500 76 1 1 0 = vP11_45 :=
  Nodes.suffix (start := 45) (count := 3) (qP11_48 next) pP11_45

private noncomputable def vP11_42 : Nat :=
  fastBlock! P 23500 76 1 1 42 3 vP11_45

private theorem pP11_42 :
    Nodes.pack ((P.drop 42).take 3) 23500 76 1 1 vP11_45 = vP11_42 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_42 (next : Nodes.pack (P.drop 77) 23500 76 1 1 0 = vP11_77) : Nodes.pack (P.drop 42) 23500 76 1 1 0 = vP11_42 :=
  Nodes.suffix (start := 42) (count := 3) (qP11_45 next) pP11_42

private theorem pP11_39 :
    Nodes.pack ((P.drop 39).take 3) 23500 76 1 1 vP11_42 = vP11_39 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP11_39 (next : Nodes.pack (P.drop 77) 23500 76 1 1 0 = vP11_77) : Nodes.pack (P.drop 39) 23500 76 1 1 0 = vP11_39 :=
  Nodes.suffix (start := 39) (count := 3) (qP11_42 next) pP11_39

end Erdos699.Peaks.Eight.Ord0143.P232
