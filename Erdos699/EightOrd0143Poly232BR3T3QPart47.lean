module

public import Erdos699.EightOrd0143Poly232BR3T3QEdges

/-!
# Rows 47 through 92 for form B, table Q, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ33_92 : Nat :=
  fastBlock! Q 23500 66 3 3 92 1 vQ33_93

private theorem pQ33_92 :
    Nodes.pack ((Q.drop 92).take 1) 23500 66 3 3 vQ33_93 = vQ33_92 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_92 (next : Nodes.pack (Q.drop 93) 23500 66 3 3 0 = vQ33_93) : Nodes.pack (Q.drop 92) 23500 66 3 3 0 = vQ33_92 :=
  Nodes.suffix (start := 92) (count := 1) next pQ33_92

private noncomputable def vQ33_89 : Nat :=
  fastBlock! Q 23500 66 3 3 89 3 vQ33_92

private theorem pQ33_89 :
    Nodes.pack ((Q.drop 89).take 3) 23500 66 3 3 vQ33_92 = vQ33_89 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_89 (next : Nodes.pack (Q.drop 93) 23500 66 3 3 0 = vQ33_93) : Nodes.pack (Q.drop 89) 23500 66 3 3 0 = vQ33_89 :=
  Nodes.suffix (start := 89) (count := 3) (qQ33_92 next) pQ33_89

private noncomputable def vQ33_86 : Nat :=
  fastBlock! Q 23500 66 3 3 86 3 vQ33_89

private theorem pQ33_86 :
    Nodes.pack ((Q.drop 86).take 3) 23500 66 3 3 vQ33_89 = vQ33_86 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_86 (next : Nodes.pack (Q.drop 93) 23500 66 3 3 0 = vQ33_93) : Nodes.pack (Q.drop 86) 23500 66 3 3 0 = vQ33_86 :=
  Nodes.suffix (start := 86) (count := 3) (qQ33_89 next) pQ33_86

private noncomputable def vQ33_83 : Nat :=
  fastBlock! Q 23500 66 3 3 83 3 vQ33_86

private theorem pQ33_83 :
    Nodes.pack ((Q.drop 83).take 3) 23500 66 3 3 vQ33_86 = vQ33_83 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_83 (next : Nodes.pack (Q.drop 93) 23500 66 3 3 0 = vQ33_93) : Nodes.pack (Q.drop 83) 23500 66 3 3 0 = vQ33_83 :=
  Nodes.suffix (start := 83) (count := 3) (qQ33_86 next) pQ33_83

private noncomputable def vQ33_80 : Nat :=
  fastBlock! Q 23500 66 3 3 80 3 vQ33_83

private theorem pQ33_80 :
    Nodes.pack ((Q.drop 80).take 3) 23500 66 3 3 vQ33_83 = vQ33_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_80 (next : Nodes.pack (Q.drop 93) 23500 66 3 3 0 = vQ33_93) : Nodes.pack (Q.drop 80) 23500 66 3 3 0 = vQ33_80 :=
  Nodes.suffix (start := 80) (count := 3) (qQ33_83 next) pQ33_80

private noncomputable def vQ33_77 : Nat :=
  fastBlock! Q 23500 66 3 3 77 3 vQ33_80

private theorem pQ33_77 :
    Nodes.pack ((Q.drop 77).take 3) 23500 66 3 3 vQ33_80 = vQ33_77 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_77 (next : Nodes.pack (Q.drop 93) 23500 66 3 3 0 = vQ33_93) : Nodes.pack (Q.drop 77) 23500 66 3 3 0 = vQ33_77 :=
  Nodes.suffix (start := 77) (count := 3) (qQ33_80 next) pQ33_77

private noncomputable def vQ33_74 : Nat :=
  fastBlock! Q 23500 66 3 3 74 3 vQ33_77

private theorem pQ33_74 :
    Nodes.pack ((Q.drop 74).take 3) 23500 66 3 3 vQ33_77 = vQ33_74 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_74 (next : Nodes.pack (Q.drop 93) 23500 66 3 3 0 = vQ33_93) : Nodes.pack (Q.drop 74) 23500 66 3 3 0 = vQ33_74 :=
  Nodes.suffix (start := 74) (count := 3) (qQ33_77 next) pQ33_74

private noncomputable def vQ33_71 : Nat :=
  fastBlock! Q 23500 66 3 3 71 3 vQ33_74

private theorem pQ33_71 :
    Nodes.pack ((Q.drop 71).take 3) 23500 66 3 3 vQ33_74 = vQ33_71 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_71 (next : Nodes.pack (Q.drop 93) 23500 66 3 3 0 = vQ33_93) : Nodes.pack (Q.drop 71) 23500 66 3 3 0 = vQ33_71 :=
  Nodes.suffix (start := 71) (count := 3) (qQ33_74 next) pQ33_71

private noncomputable def vQ33_68 : Nat :=
  fastBlock! Q 23500 66 3 3 68 3 vQ33_71

private theorem pQ33_68 :
    Nodes.pack ((Q.drop 68).take 3) 23500 66 3 3 vQ33_71 = vQ33_68 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_68 (next : Nodes.pack (Q.drop 93) 23500 66 3 3 0 = vQ33_93) : Nodes.pack (Q.drop 68) 23500 66 3 3 0 = vQ33_68 :=
  Nodes.suffix (start := 68) (count := 3) (qQ33_71 next) pQ33_68

private noncomputable def vQ33_65 : Nat :=
  fastBlock! Q 23500 66 3 3 65 3 vQ33_68

private theorem pQ33_65 :
    Nodes.pack ((Q.drop 65).take 3) 23500 66 3 3 vQ33_68 = vQ33_65 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_65 (next : Nodes.pack (Q.drop 93) 23500 66 3 3 0 = vQ33_93) : Nodes.pack (Q.drop 65) 23500 66 3 3 0 = vQ33_65 :=
  Nodes.suffix (start := 65) (count := 3) (qQ33_68 next) pQ33_65

private noncomputable def vQ33_62 : Nat :=
  fastBlock! Q 23500 66 3 3 62 3 vQ33_65

private theorem pQ33_62 :
    Nodes.pack ((Q.drop 62).take 3) 23500 66 3 3 vQ33_65 = vQ33_62 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_62 (next : Nodes.pack (Q.drop 93) 23500 66 3 3 0 = vQ33_93) : Nodes.pack (Q.drop 62) 23500 66 3 3 0 = vQ33_62 :=
  Nodes.suffix (start := 62) (count := 3) (qQ33_65 next) pQ33_62

private noncomputable def vQ33_59 : Nat :=
  fastBlock! Q 23500 66 3 3 59 3 vQ33_62

private theorem pQ33_59 :
    Nodes.pack ((Q.drop 59).take 3) 23500 66 3 3 vQ33_62 = vQ33_59 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_59 (next : Nodes.pack (Q.drop 93) 23500 66 3 3 0 = vQ33_93) : Nodes.pack (Q.drop 59) 23500 66 3 3 0 = vQ33_59 :=
  Nodes.suffix (start := 59) (count := 3) (qQ33_62 next) pQ33_59

private noncomputable def vQ33_56 : Nat :=
  fastBlock! Q 23500 66 3 3 56 3 vQ33_59

private theorem pQ33_56 :
    Nodes.pack ((Q.drop 56).take 3) 23500 66 3 3 vQ33_59 = vQ33_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_56 (next : Nodes.pack (Q.drop 93) 23500 66 3 3 0 = vQ33_93) : Nodes.pack (Q.drop 56) 23500 66 3 3 0 = vQ33_56 :=
  Nodes.suffix (start := 56) (count := 3) (qQ33_59 next) pQ33_56

private noncomputable def vQ33_53 : Nat :=
  fastBlock! Q 23500 66 3 3 53 3 vQ33_56

private theorem pQ33_53 :
    Nodes.pack ((Q.drop 53).take 3) 23500 66 3 3 vQ33_56 = vQ33_53 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_53 (next : Nodes.pack (Q.drop 93) 23500 66 3 3 0 = vQ33_93) : Nodes.pack (Q.drop 53) 23500 66 3 3 0 = vQ33_53 :=
  Nodes.suffix (start := 53) (count := 3) (qQ33_56 next) pQ33_53

private noncomputable def vQ33_50 : Nat :=
  fastBlock! Q 23500 66 3 3 50 3 vQ33_53

private theorem pQ33_50 :
    Nodes.pack ((Q.drop 50).take 3) 23500 66 3 3 vQ33_53 = vQ33_50 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_50 (next : Nodes.pack (Q.drop 93) 23500 66 3 3 0 = vQ33_93) : Nodes.pack (Q.drop 50) 23500 66 3 3 0 = vQ33_50 :=
  Nodes.suffix (start := 50) (count := 3) (qQ33_53 next) pQ33_50

private theorem pQ33_47 :
    Nodes.pack ((Q.drop 47).take 3) 23500 66 3 3 vQ33_50 = vQ33_47 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ33_47 (next : Nodes.pack (Q.drop 93) 23500 66 3 3 0 = vQ33_93) : Nodes.pack (Q.drop 47) 23500 66 3 3 0 = vQ33_47 :=
  Nodes.suffix (start := 47) (count := 3) (qQ33_50 next) pQ33_47

end Erdos699.Peaks.Eight.Ord0143.P232
