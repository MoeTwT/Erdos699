module

public import Erdos699.EightOrd0143Poly232AR0T2REdges

/-!
# Rows 39 through 76 for form A, table R, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR02_75 : Nat :=
  fastBlock! R 23500 78 0 2 75 2 vR02_77

private theorem pR02_75 :
    Nodes.pack ((R.drop 75).take 2) 23500 78 0 2 vR02_77 = vR02_75 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_75 (next : Nodes.pack (R.drop 77) 23500 78 0 2 0 = vR02_77) : Nodes.pack (R.drop 75) 23500 78 0 2 0 = vR02_75 :=
  Nodes.suffix (start := 75) (count := 2) next pR02_75

private noncomputable def vR02_72 : Nat :=
  fastBlock! R 23500 78 0 2 72 3 vR02_75

private theorem pR02_72 :
    Nodes.pack ((R.drop 72).take 3) 23500 78 0 2 vR02_75 = vR02_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_72 (next : Nodes.pack (R.drop 77) 23500 78 0 2 0 = vR02_77) : Nodes.pack (R.drop 72) 23500 78 0 2 0 = vR02_72 :=
  Nodes.suffix (start := 72) (count := 3) (qR02_75 next) pR02_72

private noncomputable def vR02_69 : Nat :=
  fastBlock! R 23500 78 0 2 69 3 vR02_72

private theorem pR02_69 :
    Nodes.pack ((R.drop 69).take 3) 23500 78 0 2 vR02_72 = vR02_69 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_69 (next : Nodes.pack (R.drop 77) 23500 78 0 2 0 = vR02_77) : Nodes.pack (R.drop 69) 23500 78 0 2 0 = vR02_69 :=
  Nodes.suffix (start := 69) (count := 3) (qR02_72 next) pR02_69

private noncomputable def vR02_66 : Nat :=
  fastBlock! R 23500 78 0 2 66 3 vR02_69

private theorem pR02_66 :
    Nodes.pack ((R.drop 66).take 3) 23500 78 0 2 vR02_69 = vR02_66 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_66 (next : Nodes.pack (R.drop 77) 23500 78 0 2 0 = vR02_77) : Nodes.pack (R.drop 66) 23500 78 0 2 0 = vR02_66 :=
  Nodes.suffix (start := 66) (count := 3) (qR02_69 next) pR02_66

private noncomputable def vR02_63 : Nat :=
  fastBlock! R 23500 78 0 2 63 3 vR02_66

private theorem pR02_63 :
    Nodes.pack ((R.drop 63).take 3) 23500 78 0 2 vR02_66 = vR02_63 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_63 (next : Nodes.pack (R.drop 77) 23500 78 0 2 0 = vR02_77) : Nodes.pack (R.drop 63) 23500 78 0 2 0 = vR02_63 :=
  Nodes.suffix (start := 63) (count := 3) (qR02_66 next) pR02_63

private noncomputable def vR02_60 : Nat :=
  fastBlock! R 23500 78 0 2 60 3 vR02_63

private theorem pR02_60 :
    Nodes.pack ((R.drop 60).take 3) 23500 78 0 2 vR02_63 = vR02_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_60 (next : Nodes.pack (R.drop 77) 23500 78 0 2 0 = vR02_77) : Nodes.pack (R.drop 60) 23500 78 0 2 0 = vR02_60 :=
  Nodes.suffix (start := 60) (count := 3) (qR02_63 next) pR02_60

private noncomputable def vR02_57 : Nat :=
  fastBlock! R 23500 78 0 2 57 3 vR02_60

private theorem pR02_57 :
    Nodes.pack ((R.drop 57).take 3) 23500 78 0 2 vR02_60 = vR02_57 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_57 (next : Nodes.pack (R.drop 77) 23500 78 0 2 0 = vR02_77) : Nodes.pack (R.drop 57) 23500 78 0 2 0 = vR02_57 :=
  Nodes.suffix (start := 57) (count := 3) (qR02_60 next) pR02_57

private noncomputable def vR02_54 : Nat :=
  fastBlock! R 23500 78 0 2 54 3 vR02_57

private theorem pR02_54 :
    Nodes.pack ((R.drop 54).take 3) 23500 78 0 2 vR02_57 = vR02_54 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_54 (next : Nodes.pack (R.drop 77) 23500 78 0 2 0 = vR02_77) : Nodes.pack (R.drop 54) 23500 78 0 2 0 = vR02_54 :=
  Nodes.suffix (start := 54) (count := 3) (qR02_57 next) pR02_54

private noncomputable def vR02_51 : Nat :=
  fastBlock! R 23500 78 0 2 51 3 vR02_54

private theorem pR02_51 :
    Nodes.pack ((R.drop 51).take 3) 23500 78 0 2 vR02_54 = vR02_51 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_51 (next : Nodes.pack (R.drop 77) 23500 78 0 2 0 = vR02_77) : Nodes.pack (R.drop 51) 23500 78 0 2 0 = vR02_51 :=
  Nodes.suffix (start := 51) (count := 3) (qR02_54 next) pR02_51

private noncomputable def vR02_48 : Nat :=
  fastBlock! R 23500 78 0 2 48 3 vR02_51

private theorem pR02_48 :
    Nodes.pack ((R.drop 48).take 3) 23500 78 0 2 vR02_51 = vR02_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_48 (next : Nodes.pack (R.drop 77) 23500 78 0 2 0 = vR02_77) : Nodes.pack (R.drop 48) 23500 78 0 2 0 = vR02_48 :=
  Nodes.suffix (start := 48) (count := 3) (qR02_51 next) pR02_48

private noncomputable def vR02_45 : Nat :=
  fastBlock! R 23500 78 0 2 45 3 vR02_48

private theorem pR02_45 :
    Nodes.pack ((R.drop 45).take 3) 23500 78 0 2 vR02_48 = vR02_45 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_45 (next : Nodes.pack (R.drop 77) 23500 78 0 2 0 = vR02_77) : Nodes.pack (R.drop 45) 23500 78 0 2 0 = vR02_45 :=
  Nodes.suffix (start := 45) (count := 3) (qR02_48 next) pR02_45

private noncomputable def vR02_42 : Nat :=
  fastBlock! R 23500 78 0 2 42 3 vR02_45

private theorem pR02_42 :
    Nodes.pack ((R.drop 42).take 3) 23500 78 0 2 vR02_45 = vR02_42 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_42 (next : Nodes.pack (R.drop 77) 23500 78 0 2 0 = vR02_77) : Nodes.pack (R.drop 42) 23500 78 0 2 0 = vR02_42 :=
  Nodes.suffix (start := 42) (count := 3) (qR02_45 next) pR02_42

private theorem pR02_39 :
    Nodes.pack ((R.drop 39).take 3) 23500 78 0 2 vR02_42 = vR02_39 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR02_39 (next : Nodes.pack (R.drop 77) 23500 78 0 2 0 = vR02_77) : Nodes.pack (R.drop 39) 23500 78 0 2 0 = vR02_39 :=
  Nodes.suffix (start := 39) (count := 3) (qR02_42 next) pR02_39

end Erdos699.Peaks.Eight.Ord0143.P232
