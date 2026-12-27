module

public import Erdos699.EightOrd0143Poly232BR0T2PEdges

/-!
# Rows 39 through 76 for form B, table P, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP02_75 : Nat :=
  fastBlock! P 23500 78 0 2 75 2 vP02_77

private theorem pP02_75 :
    Nodes.pack ((P.drop 75).take 2) 23500 78 0 2 vP02_77 = vP02_75 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_75 (next : Nodes.pack (P.drop 77) 23500 78 0 2 0 = vP02_77) : Nodes.pack (P.drop 75) 23500 78 0 2 0 = vP02_75 :=
  Nodes.suffix (start := 75) (count := 2) next pP02_75

private noncomputable def vP02_72 : Nat :=
  fastBlock! P 23500 78 0 2 72 3 vP02_75

private theorem pP02_72 :
    Nodes.pack ((P.drop 72).take 3) 23500 78 0 2 vP02_75 = vP02_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_72 (next : Nodes.pack (P.drop 77) 23500 78 0 2 0 = vP02_77) : Nodes.pack (P.drop 72) 23500 78 0 2 0 = vP02_72 :=
  Nodes.suffix (start := 72) (count := 3) (qP02_75 next) pP02_72

private noncomputable def vP02_69 : Nat :=
  fastBlock! P 23500 78 0 2 69 3 vP02_72

private theorem pP02_69 :
    Nodes.pack ((P.drop 69).take 3) 23500 78 0 2 vP02_72 = vP02_69 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_69 (next : Nodes.pack (P.drop 77) 23500 78 0 2 0 = vP02_77) : Nodes.pack (P.drop 69) 23500 78 0 2 0 = vP02_69 :=
  Nodes.suffix (start := 69) (count := 3) (qP02_72 next) pP02_69

private noncomputable def vP02_66 : Nat :=
  fastBlock! P 23500 78 0 2 66 3 vP02_69

private theorem pP02_66 :
    Nodes.pack ((P.drop 66).take 3) 23500 78 0 2 vP02_69 = vP02_66 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_66 (next : Nodes.pack (P.drop 77) 23500 78 0 2 0 = vP02_77) : Nodes.pack (P.drop 66) 23500 78 0 2 0 = vP02_66 :=
  Nodes.suffix (start := 66) (count := 3) (qP02_69 next) pP02_66

private noncomputable def vP02_63 : Nat :=
  fastBlock! P 23500 78 0 2 63 3 vP02_66

private theorem pP02_63 :
    Nodes.pack ((P.drop 63).take 3) 23500 78 0 2 vP02_66 = vP02_63 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_63 (next : Nodes.pack (P.drop 77) 23500 78 0 2 0 = vP02_77) : Nodes.pack (P.drop 63) 23500 78 0 2 0 = vP02_63 :=
  Nodes.suffix (start := 63) (count := 3) (qP02_66 next) pP02_63

private noncomputable def vP02_60 : Nat :=
  fastBlock! P 23500 78 0 2 60 3 vP02_63

private theorem pP02_60 :
    Nodes.pack ((P.drop 60).take 3) 23500 78 0 2 vP02_63 = vP02_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_60 (next : Nodes.pack (P.drop 77) 23500 78 0 2 0 = vP02_77) : Nodes.pack (P.drop 60) 23500 78 0 2 0 = vP02_60 :=
  Nodes.suffix (start := 60) (count := 3) (qP02_63 next) pP02_60

private noncomputable def vP02_57 : Nat :=
  fastBlock! P 23500 78 0 2 57 3 vP02_60

private theorem pP02_57 :
    Nodes.pack ((P.drop 57).take 3) 23500 78 0 2 vP02_60 = vP02_57 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_57 (next : Nodes.pack (P.drop 77) 23500 78 0 2 0 = vP02_77) : Nodes.pack (P.drop 57) 23500 78 0 2 0 = vP02_57 :=
  Nodes.suffix (start := 57) (count := 3) (qP02_60 next) pP02_57

private noncomputable def vP02_54 : Nat :=
  fastBlock! P 23500 78 0 2 54 3 vP02_57

private theorem pP02_54 :
    Nodes.pack ((P.drop 54).take 3) 23500 78 0 2 vP02_57 = vP02_54 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_54 (next : Nodes.pack (P.drop 77) 23500 78 0 2 0 = vP02_77) : Nodes.pack (P.drop 54) 23500 78 0 2 0 = vP02_54 :=
  Nodes.suffix (start := 54) (count := 3) (qP02_57 next) pP02_54

private noncomputable def vP02_51 : Nat :=
  fastBlock! P 23500 78 0 2 51 3 vP02_54

private theorem pP02_51 :
    Nodes.pack ((P.drop 51).take 3) 23500 78 0 2 vP02_54 = vP02_51 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_51 (next : Nodes.pack (P.drop 77) 23500 78 0 2 0 = vP02_77) : Nodes.pack (P.drop 51) 23500 78 0 2 0 = vP02_51 :=
  Nodes.suffix (start := 51) (count := 3) (qP02_54 next) pP02_51

private noncomputable def vP02_48 : Nat :=
  fastBlock! P 23500 78 0 2 48 3 vP02_51

private theorem pP02_48 :
    Nodes.pack ((P.drop 48).take 3) 23500 78 0 2 vP02_51 = vP02_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_48 (next : Nodes.pack (P.drop 77) 23500 78 0 2 0 = vP02_77) : Nodes.pack (P.drop 48) 23500 78 0 2 0 = vP02_48 :=
  Nodes.suffix (start := 48) (count := 3) (qP02_51 next) pP02_48

private noncomputable def vP02_45 : Nat :=
  fastBlock! P 23500 78 0 2 45 3 vP02_48

private theorem pP02_45 :
    Nodes.pack ((P.drop 45).take 3) 23500 78 0 2 vP02_48 = vP02_45 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_45 (next : Nodes.pack (P.drop 77) 23500 78 0 2 0 = vP02_77) : Nodes.pack (P.drop 45) 23500 78 0 2 0 = vP02_45 :=
  Nodes.suffix (start := 45) (count := 3) (qP02_48 next) pP02_45

private noncomputable def vP02_42 : Nat :=
  fastBlock! P 23500 78 0 2 42 3 vP02_45

private theorem pP02_42 :
    Nodes.pack ((P.drop 42).take 3) 23500 78 0 2 vP02_45 = vP02_42 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_42 (next : Nodes.pack (P.drop 77) 23500 78 0 2 0 = vP02_77) : Nodes.pack (P.drop 42) 23500 78 0 2 0 = vP02_42 :=
  Nodes.suffix (start := 42) (count := 3) (qP02_45 next) pP02_42

private theorem pP02_39 :
    Nodes.pack ((P.drop 39).take 3) 23500 78 0 2 vP02_42 = vP02_39 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP02_39 (next : Nodes.pack (P.drop 77) 23500 78 0 2 0 = vP02_77) : Nodes.pack (P.drop 39) 23500 78 0 2 0 = vP02_39 :=
  Nodes.suffix (start := 39) (count := 3) (qP02_42 next) pP02_39

end Erdos699.Peaks.Eight.Ord0143.P232
