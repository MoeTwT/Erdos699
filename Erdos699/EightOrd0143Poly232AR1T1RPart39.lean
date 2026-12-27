module

public import Erdos699.EightOrd0143Poly232AR1T1REdges

/-!
# Rows 39 through 76 for form A, table R, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR11_75 : Nat :=
  fastBlock! R 23500 76 1 1 75 2 vR11_77

private theorem pR11_75 :
    Nodes.pack ((R.drop 75).take 2) 23500 76 1 1 vR11_77 = vR11_75 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_75 (next : Nodes.pack (R.drop 77) 23500 76 1 1 0 = vR11_77) : Nodes.pack (R.drop 75) 23500 76 1 1 0 = vR11_75 :=
  Nodes.suffix (start := 75) (count := 2) next pR11_75

private noncomputable def vR11_72 : Nat :=
  fastBlock! R 23500 76 1 1 72 3 vR11_75

private theorem pR11_72 :
    Nodes.pack ((R.drop 72).take 3) 23500 76 1 1 vR11_75 = vR11_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_72 (next : Nodes.pack (R.drop 77) 23500 76 1 1 0 = vR11_77) : Nodes.pack (R.drop 72) 23500 76 1 1 0 = vR11_72 :=
  Nodes.suffix (start := 72) (count := 3) (qR11_75 next) pR11_72

private noncomputable def vR11_69 : Nat :=
  fastBlock! R 23500 76 1 1 69 3 vR11_72

private theorem pR11_69 :
    Nodes.pack ((R.drop 69).take 3) 23500 76 1 1 vR11_72 = vR11_69 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_69 (next : Nodes.pack (R.drop 77) 23500 76 1 1 0 = vR11_77) : Nodes.pack (R.drop 69) 23500 76 1 1 0 = vR11_69 :=
  Nodes.suffix (start := 69) (count := 3) (qR11_72 next) pR11_69

private noncomputable def vR11_66 : Nat :=
  fastBlock! R 23500 76 1 1 66 3 vR11_69

private theorem pR11_66 :
    Nodes.pack ((R.drop 66).take 3) 23500 76 1 1 vR11_69 = vR11_66 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_66 (next : Nodes.pack (R.drop 77) 23500 76 1 1 0 = vR11_77) : Nodes.pack (R.drop 66) 23500 76 1 1 0 = vR11_66 :=
  Nodes.suffix (start := 66) (count := 3) (qR11_69 next) pR11_66

private noncomputable def vR11_63 : Nat :=
  fastBlock! R 23500 76 1 1 63 3 vR11_66

private theorem pR11_63 :
    Nodes.pack ((R.drop 63).take 3) 23500 76 1 1 vR11_66 = vR11_63 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_63 (next : Nodes.pack (R.drop 77) 23500 76 1 1 0 = vR11_77) : Nodes.pack (R.drop 63) 23500 76 1 1 0 = vR11_63 :=
  Nodes.suffix (start := 63) (count := 3) (qR11_66 next) pR11_63

private noncomputable def vR11_60 : Nat :=
  fastBlock! R 23500 76 1 1 60 3 vR11_63

private theorem pR11_60 :
    Nodes.pack ((R.drop 60).take 3) 23500 76 1 1 vR11_63 = vR11_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_60 (next : Nodes.pack (R.drop 77) 23500 76 1 1 0 = vR11_77) : Nodes.pack (R.drop 60) 23500 76 1 1 0 = vR11_60 :=
  Nodes.suffix (start := 60) (count := 3) (qR11_63 next) pR11_60

private noncomputable def vR11_57 : Nat :=
  fastBlock! R 23500 76 1 1 57 3 vR11_60

private theorem pR11_57 :
    Nodes.pack ((R.drop 57).take 3) 23500 76 1 1 vR11_60 = vR11_57 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_57 (next : Nodes.pack (R.drop 77) 23500 76 1 1 0 = vR11_77) : Nodes.pack (R.drop 57) 23500 76 1 1 0 = vR11_57 :=
  Nodes.suffix (start := 57) (count := 3) (qR11_60 next) pR11_57

private noncomputable def vR11_54 : Nat :=
  fastBlock! R 23500 76 1 1 54 3 vR11_57

private theorem pR11_54 :
    Nodes.pack ((R.drop 54).take 3) 23500 76 1 1 vR11_57 = vR11_54 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_54 (next : Nodes.pack (R.drop 77) 23500 76 1 1 0 = vR11_77) : Nodes.pack (R.drop 54) 23500 76 1 1 0 = vR11_54 :=
  Nodes.suffix (start := 54) (count := 3) (qR11_57 next) pR11_54

private noncomputable def vR11_51 : Nat :=
  fastBlock! R 23500 76 1 1 51 3 vR11_54

private theorem pR11_51 :
    Nodes.pack ((R.drop 51).take 3) 23500 76 1 1 vR11_54 = vR11_51 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_51 (next : Nodes.pack (R.drop 77) 23500 76 1 1 0 = vR11_77) : Nodes.pack (R.drop 51) 23500 76 1 1 0 = vR11_51 :=
  Nodes.suffix (start := 51) (count := 3) (qR11_54 next) pR11_51

private noncomputable def vR11_48 : Nat :=
  fastBlock! R 23500 76 1 1 48 3 vR11_51

private theorem pR11_48 :
    Nodes.pack ((R.drop 48).take 3) 23500 76 1 1 vR11_51 = vR11_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_48 (next : Nodes.pack (R.drop 77) 23500 76 1 1 0 = vR11_77) : Nodes.pack (R.drop 48) 23500 76 1 1 0 = vR11_48 :=
  Nodes.suffix (start := 48) (count := 3) (qR11_51 next) pR11_48

private noncomputable def vR11_45 : Nat :=
  fastBlock! R 23500 76 1 1 45 3 vR11_48

private theorem pR11_45 :
    Nodes.pack ((R.drop 45).take 3) 23500 76 1 1 vR11_48 = vR11_45 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_45 (next : Nodes.pack (R.drop 77) 23500 76 1 1 0 = vR11_77) : Nodes.pack (R.drop 45) 23500 76 1 1 0 = vR11_45 :=
  Nodes.suffix (start := 45) (count := 3) (qR11_48 next) pR11_45

private noncomputable def vR11_42 : Nat :=
  fastBlock! R 23500 76 1 1 42 3 vR11_45

private theorem pR11_42 :
    Nodes.pack ((R.drop 42).take 3) 23500 76 1 1 vR11_45 = vR11_42 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_42 (next : Nodes.pack (R.drop 77) 23500 76 1 1 0 = vR11_77) : Nodes.pack (R.drop 42) 23500 76 1 1 0 = vR11_42 :=
  Nodes.suffix (start := 42) (count := 3) (qR11_45 next) pR11_42

private theorem pR11_39 :
    Nodes.pack ((R.drop 39).take 3) 23500 76 1 1 vR11_42 = vR11_39 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR11_39 (next : Nodes.pack (R.drop 77) 23500 76 1 1 0 = vR11_77) : Nodes.pack (R.drop 39) 23500 76 1 1 0 = vR11_39 :=
  Nodes.suffix (start := 39) (count := 3) (qR11_42 next) pR11_39

end Erdos699.Peaks.Eight.Ord0143.P232
