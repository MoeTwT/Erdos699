module

public import Erdos699.EightOrd0143Poly232AR3T3LEdges

/-!
# Rows 47 through 92 for form A, table L, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL33_92 : Nat :=
  fastBlock! L 23500 66 3 3 92 1 vL33_93

private theorem pL33_92 :
    Nodes.pack ((L.drop 92).take 1) 23500 66 3 3 vL33_93 = vL33_92 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_92 (next : Nodes.pack (L.drop 93) 23500 66 3 3 0 = vL33_93) : Nodes.pack (L.drop 92) 23500 66 3 3 0 = vL33_92 :=
  Nodes.suffix (start := 92) (count := 1) next pL33_92

private noncomputable def vL33_89 : Nat :=
  fastBlock! L 23500 66 3 3 89 3 vL33_92

private theorem pL33_89 :
    Nodes.pack ((L.drop 89).take 3) 23500 66 3 3 vL33_92 = vL33_89 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_89 (next : Nodes.pack (L.drop 93) 23500 66 3 3 0 = vL33_93) : Nodes.pack (L.drop 89) 23500 66 3 3 0 = vL33_89 :=
  Nodes.suffix (start := 89) (count := 3) (qL33_92 next) pL33_89

private noncomputable def vL33_86 : Nat :=
  fastBlock! L 23500 66 3 3 86 3 vL33_89

private theorem pL33_86 :
    Nodes.pack ((L.drop 86).take 3) 23500 66 3 3 vL33_89 = vL33_86 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_86 (next : Nodes.pack (L.drop 93) 23500 66 3 3 0 = vL33_93) : Nodes.pack (L.drop 86) 23500 66 3 3 0 = vL33_86 :=
  Nodes.suffix (start := 86) (count := 3) (qL33_89 next) pL33_86

private noncomputable def vL33_83 : Nat :=
  fastBlock! L 23500 66 3 3 83 3 vL33_86

private theorem pL33_83 :
    Nodes.pack ((L.drop 83).take 3) 23500 66 3 3 vL33_86 = vL33_83 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_83 (next : Nodes.pack (L.drop 93) 23500 66 3 3 0 = vL33_93) : Nodes.pack (L.drop 83) 23500 66 3 3 0 = vL33_83 :=
  Nodes.suffix (start := 83) (count := 3) (qL33_86 next) pL33_83

private noncomputable def vL33_80 : Nat :=
  fastBlock! L 23500 66 3 3 80 3 vL33_83

private theorem pL33_80 :
    Nodes.pack ((L.drop 80).take 3) 23500 66 3 3 vL33_83 = vL33_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_80 (next : Nodes.pack (L.drop 93) 23500 66 3 3 0 = vL33_93) : Nodes.pack (L.drop 80) 23500 66 3 3 0 = vL33_80 :=
  Nodes.suffix (start := 80) (count := 3) (qL33_83 next) pL33_80

private noncomputable def vL33_77 : Nat :=
  fastBlock! L 23500 66 3 3 77 3 vL33_80

private theorem pL33_77 :
    Nodes.pack ((L.drop 77).take 3) 23500 66 3 3 vL33_80 = vL33_77 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_77 (next : Nodes.pack (L.drop 93) 23500 66 3 3 0 = vL33_93) : Nodes.pack (L.drop 77) 23500 66 3 3 0 = vL33_77 :=
  Nodes.suffix (start := 77) (count := 3) (qL33_80 next) pL33_77

private noncomputable def vL33_74 : Nat :=
  fastBlock! L 23500 66 3 3 74 3 vL33_77

private theorem pL33_74 :
    Nodes.pack ((L.drop 74).take 3) 23500 66 3 3 vL33_77 = vL33_74 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_74 (next : Nodes.pack (L.drop 93) 23500 66 3 3 0 = vL33_93) : Nodes.pack (L.drop 74) 23500 66 3 3 0 = vL33_74 :=
  Nodes.suffix (start := 74) (count := 3) (qL33_77 next) pL33_74

private noncomputable def vL33_71 : Nat :=
  fastBlock! L 23500 66 3 3 71 3 vL33_74

private theorem pL33_71 :
    Nodes.pack ((L.drop 71).take 3) 23500 66 3 3 vL33_74 = vL33_71 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_71 (next : Nodes.pack (L.drop 93) 23500 66 3 3 0 = vL33_93) : Nodes.pack (L.drop 71) 23500 66 3 3 0 = vL33_71 :=
  Nodes.suffix (start := 71) (count := 3) (qL33_74 next) pL33_71

private noncomputable def vL33_68 : Nat :=
  fastBlock! L 23500 66 3 3 68 3 vL33_71

private theorem pL33_68 :
    Nodes.pack ((L.drop 68).take 3) 23500 66 3 3 vL33_71 = vL33_68 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_68 (next : Nodes.pack (L.drop 93) 23500 66 3 3 0 = vL33_93) : Nodes.pack (L.drop 68) 23500 66 3 3 0 = vL33_68 :=
  Nodes.suffix (start := 68) (count := 3) (qL33_71 next) pL33_68

private noncomputable def vL33_65 : Nat :=
  fastBlock! L 23500 66 3 3 65 3 vL33_68

private theorem pL33_65 :
    Nodes.pack ((L.drop 65).take 3) 23500 66 3 3 vL33_68 = vL33_65 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_65 (next : Nodes.pack (L.drop 93) 23500 66 3 3 0 = vL33_93) : Nodes.pack (L.drop 65) 23500 66 3 3 0 = vL33_65 :=
  Nodes.suffix (start := 65) (count := 3) (qL33_68 next) pL33_65

private noncomputable def vL33_62 : Nat :=
  fastBlock! L 23500 66 3 3 62 3 vL33_65

private theorem pL33_62 :
    Nodes.pack ((L.drop 62).take 3) 23500 66 3 3 vL33_65 = vL33_62 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_62 (next : Nodes.pack (L.drop 93) 23500 66 3 3 0 = vL33_93) : Nodes.pack (L.drop 62) 23500 66 3 3 0 = vL33_62 :=
  Nodes.suffix (start := 62) (count := 3) (qL33_65 next) pL33_62

private noncomputable def vL33_59 : Nat :=
  fastBlock! L 23500 66 3 3 59 3 vL33_62

private theorem pL33_59 :
    Nodes.pack ((L.drop 59).take 3) 23500 66 3 3 vL33_62 = vL33_59 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_59 (next : Nodes.pack (L.drop 93) 23500 66 3 3 0 = vL33_93) : Nodes.pack (L.drop 59) 23500 66 3 3 0 = vL33_59 :=
  Nodes.suffix (start := 59) (count := 3) (qL33_62 next) pL33_59

private noncomputable def vL33_56 : Nat :=
  fastBlock! L 23500 66 3 3 56 3 vL33_59

private theorem pL33_56 :
    Nodes.pack ((L.drop 56).take 3) 23500 66 3 3 vL33_59 = vL33_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_56 (next : Nodes.pack (L.drop 93) 23500 66 3 3 0 = vL33_93) : Nodes.pack (L.drop 56) 23500 66 3 3 0 = vL33_56 :=
  Nodes.suffix (start := 56) (count := 3) (qL33_59 next) pL33_56

private noncomputable def vL33_53 : Nat :=
  fastBlock! L 23500 66 3 3 53 3 vL33_56

private theorem pL33_53 :
    Nodes.pack ((L.drop 53).take 3) 23500 66 3 3 vL33_56 = vL33_53 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_53 (next : Nodes.pack (L.drop 93) 23500 66 3 3 0 = vL33_93) : Nodes.pack (L.drop 53) 23500 66 3 3 0 = vL33_53 :=
  Nodes.suffix (start := 53) (count := 3) (qL33_56 next) pL33_53

private noncomputable def vL33_50 : Nat :=
  fastBlock! L 23500 66 3 3 50 3 vL33_53

private theorem pL33_50 :
    Nodes.pack ((L.drop 50).take 3) 23500 66 3 3 vL33_53 = vL33_50 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_50 (next : Nodes.pack (L.drop 93) 23500 66 3 3 0 = vL33_93) : Nodes.pack (L.drop 50) 23500 66 3 3 0 = vL33_50 :=
  Nodes.suffix (start := 50) (count := 3) (qL33_53 next) pL33_50

private theorem pL33_47 :
    Nodes.pack ((L.drop 47).take 3) 23500 66 3 3 vL33_50 = vL33_47 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL33_47 (next : Nodes.pack (L.drop 93) 23500 66 3 3 0 = vL33_93) : Nodes.pack (L.drop 47) 23500 66 3 3 0 = vL33_47 :=
  Nodes.suffix (start := 47) (count := 3) (qL33_50 next) pL33_47

end Erdos699.Peaks.Eight.Ord0143.P232
