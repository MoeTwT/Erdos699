module

public import Erdos699.EightOrd0143Poly232AR3T3REdges

/-!
# Rows 47 through 92 for form A, table R, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR33_92 : Nat :=
  fastBlock! R 23500 66 3 3 92 1 vR33_93

private theorem pR33_92 :
    Nodes.pack ((R.drop 92).take 1) 23500 66 3 3 vR33_93 = vR33_92 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_92 (next : Nodes.pack (R.drop 93) 23500 66 3 3 0 = vR33_93) : Nodes.pack (R.drop 92) 23500 66 3 3 0 = vR33_92 :=
  Nodes.suffix (start := 92) (count := 1) next pR33_92

private noncomputable def vR33_89 : Nat :=
  fastBlock! R 23500 66 3 3 89 3 vR33_92

private theorem pR33_89 :
    Nodes.pack ((R.drop 89).take 3) 23500 66 3 3 vR33_92 = vR33_89 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_89 (next : Nodes.pack (R.drop 93) 23500 66 3 3 0 = vR33_93) : Nodes.pack (R.drop 89) 23500 66 3 3 0 = vR33_89 :=
  Nodes.suffix (start := 89) (count := 3) (qR33_92 next) pR33_89

private noncomputable def vR33_86 : Nat :=
  fastBlock! R 23500 66 3 3 86 3 vR33_89

private theorem pR33_86 :
    Nodes.pack ((R.drop 86).take 3) 23500 66 3 3 vR33_89 = vR33_86 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_86 (next : Nodes.pack (R.drop 93) 23500 66 3 3 0 = vR33_93) : Nodes.pack (R.drop 86) 23500 66 3 3 0 = vR33_86 :=
  Nodes.suffix (start := 86) (count := 3) (qR33_89 next) pR33_86

private noncomputable def vR33_83 : Nat :=
  fastBlock! R 23500 66 3 3 83 3 vR33_86

private theorem pR33_83 :
    Nodes.pack ((R.drop 83).take 3) 23500 66 3 3 vR33_86 = vR33_83 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_83 (next : Nodes.pack (R.drop 93) 23500 66 3 3 0 = vR33_93) : Nodes.pack (R.drop 83) 23500 66 3 3 0 = vR33_83 :=
  Nodes.suffix (start := 83) (count := 3) (qR33_86 next) pR33_83

private noncomputable def vR33_80 : Nat :=
  fastBlock! R 23500 66 3 3 80 3 vR33_83

private theorem pR33_80 :
    Nodes.pack ((R.drop 80).take 3) 23500 66 3 3 vR33_83 = vR33_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_80 (next : Nodes.pack (R.drop 93) 23500 66 3 3 0 = vR33_93) : Nodes.pack (R.drop 80) 23500 66 3 3 0 = vR33_80 :=
  Nodes.suffix (start := 80) (count := 3) (qR33_83 next) pR33_80

private noncomputable def vR33_77 : Nat :=
  fastBlock! R 23500 66 3 3 77 3 vR33_80

private theorem pR33_77 :
    Nodes.pack ((R.drop 77).take 3) 23500 66 3 3 vR33_80 = vR33_77 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_77 (next : Nodes.pack (R.drop 93) 23500 66 3 3 0 = vR33_93) : Nodes.pack (R.drop 77) 23500 66 3 3 0 = vR33_77 :=
  Nodes.suffix (start := 77) (count := 3) (qR33_80 next) pR33_77

private noncomputable def vR33_74 : Nat :=
  fastBlock! R 23500 66 3 3 74 3 vR33_77

private theorem pR33_74 :
    Nodes.pack ((R.drop 74).take 3) 23500 66 3 3 vR33_77 = vR33_74 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_74 (next : Nodes.pack (R.drop 93) 23500 66 3 3 0 = vR33_93) : Nodes.pack (R.drop 74) 23500 66 3 3 0 = vR33_74 :=
  Nodes.suffix (start := 74) (count := 3) (qR33_77 next) pR33_74

private noncomputable def vR33_71 : Nat :=
  fastBlock! R 23500 66 3 3 71 3 vR33_74

private theorem pR33_71 :
    Nodes.pack ((R.drop 71).take 3) 23500 66 3 3 vR33_74 = vR33_71 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_71 (next : Nodes.pack (R.drop 93) 23500 66 3 3 0 = vR33_93) : Nodes.pack (R.drop 71) 23500 66 3 3 0 = vR33_71 :=
  Nodes.suffix (start := 71) (count := 3) (qR33_74 next) pR33_71

private noncomputable def vR33_68 : Nat :=
  fastBlock! R 23500 66 3 3 68 3 vR33_71

private theorem pR33_68 :
    Nodes.pack ((R.drop 68).take 3) 23500 66 3 3 vR33_71 = vR33_68 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_68 (next : Nodes.pack (R.drop 93) 23500 66 3 3 0 = vR33_93) : Nodes.pack (R.drop 68) 23500 66 3 3 0 = vR33_68 :=
  Nodes.suffix (start := 68) (count := 3) (qR33_71 next) pR33_68

private noncomputable def vR33_65 : Nat :=
  fastBlock! R 23500 66 3 3 65 3 vR33_68

private theorem pR33_65 :
    Nodes.pack ((R.drop 65).take 3) 23500 66 3 3 vR33_68 = vR33_65 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_65 (next : Nodes.pack (R.drop 93) 23500 66 3 3 0 = vR33_93) : Nodes.pack (R.drop 65) 23500 66 3 3 0 = vR33_65 :=
  Nodes.suffix (start := 65) (count := 3) (qR33_68 next) pR33_65

private noncomputable def vR33_62 : Nat :=
  fastBlock! R 23500 66 3 3 62 3 vR33_65

private theorem pR33_62 :
    Nodes.pack ((R.drop 62).take 3) 23500 66 3 3 vR33_65 = vR33_62 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_62 (next : Nodes.pack (R.drop 93) 23500 66 3 3 0 = vR33_93) : Nodes.pack (R.drop 62) 23500 66 3 3 0 = vR33_62 :=
  Nodes.suffix (start := 62) (count := 3) (qR33_65 next) pR33_62

private noncomputable def vR33_59 : Nat :=
  fastBlock! R 23500 66 3 3 59 3 vR33_62

private theorem pR33_59 :
    Nodes.pack ((R.drop 59).take 3) 23500 66 3 3 vR33_62 = vR33_59 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_59 (next : Nodes.pack (R.drop 93) 23500 66 3 3 0 = vR33_93) : Nodes.pack (R.drop 59) 23500 66 3 3 0 = vR33_59 :=
  Nodes.suffix (start := 59) (count := 3) (qR33_62 next) pR33_59

private noncomputable def vR33_56 : Nat :=
  fastBlock! R 23500 66 3 3 56 3 vR33_59

private theorem pR33_56 :
    Nodes.pack ((R.drop 56).take 3) 23500 66 3 3 vR33_59 = vR33_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_56 (next : Nodes.pack (R.drop 93) 23500 66 3 3 0 = vR33_93) : Nodes.pack (R.drop 56) 23500 66 3 3 0 = vR33_56 :=
  Nodes.suffix (start := 56) (count := 3) (qR33_59 next) pR33_56

private noncomputable def vR33_53 : Nat :=
  fastBlock! R 23500 66 3 3 53 3 vR33_56

private theorem pR33_53 :
    Nodes.pack ((R.drop 53).take 3) 23500 66 3 3 vR33_56 = vR33_53 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_53 (next : Nodes.pack (R.drop 93) 23500 66 3 3 0 = vR33_93) : Nodes.pack (R.drop 53) 23500 66 3 3 0 = vR33_53 :=
  Nodes.suffix (start := 53) (count := 3) (qR33_56 next) pR33_53

private noncomputable def vR33_50 : Nat :=
  fastBlock! R 23500 66 3 3 50 3 vR33_53

private theorem pR33_50 :
    Nodes.pack ((R.drop 50).take 3) 23500 66 3 3 vR33_53 = vR33_50 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_50 (next : Nodes.pack (R.drop 93) 23500 66 3 3 0 = vR33_93) : Nodes.pack (R.drop 50) 23500 66 3 3 0 = vR33_50 :=
  Nodes.suffix (start := 50) (count := 3) (qR33_53 next) pR33_50

private theorem pR33_47 :
    Nodes.pack ((R.drop 47).take 3) 23500 66 3 3 vR33_50 = vR33_47 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR33_47 (next : Nodes.pack (R.drop 93) 23500 66 3 3 0 = vR33_93) : Nodes.pack (R.drop 47) 23500 66 3 3 0 = vR33_47 :=
  Nodes.suffix (start := 47) (count := 3) (qR33_50 next) pR33_47

end Erdos699.Peaks.Eight.Ord0143.P232
