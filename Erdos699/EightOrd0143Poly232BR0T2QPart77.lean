module

public import Erdos699.EightOrd0143Poly232BR0T2QEdges

/-!
# Rows 77 through 115 for form B, table Q, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ02_113 : Nat :=
  fastBlock! Q 23500 78 0 2 113 3 vQ02_116

private theorem pQ02_113 :
    Nodes.pack ((Q.drop 113).take 3) 23500 78 0 2 vQ02_116 = vQ02_113 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_113 (next : Nodes.pack (Q.drop 116) 23500 78 0 2 0 = vQ02_116) : Nodes.pack (Q.drop 113) 23500 78 0 2 0 = vQ02_113 :=
  Nodes.suffix (start := 113) (count := 3) next pQ02_113

private noncomputable def vQ02_110 : Nat :=
  fastBlock! Q 23500 78 0 2 110 3 vQ02_113

private theorem pQ02_110 :
    Nodes.pack ((Q.drop 110).take 3) 23500 78 0 2 vQ02_113 = vQ02_110 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_110 (next : Nodes.pack (Q.drop 116) 23500 78 0 2 0 = vQ02_116) : Nodes.pack (Q.drop 110) 23500 78 0 2 0 = vQ02_110 :=
  Nodes.suffix (start := 110) (count := 3) (qQ02_113 next) pQ02_110

private noncomputable def vQ02_107 : Nat :=
  fastBlock! Q 23500 78 0 2 107 3 vQ02_110

private theorem pQ02_107 :
    Nodes.pack ((Q.drop 107).take 3) 23500 78 0 2 vQ02_110 = vQ02_107 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_107 (next : Nodes.pack (Q.drop 116) 23500 78 0 2 0 = vQ02_116) : Nodes.pack (Q.drop 107) 23500 78 0 2 0 = vQ02_107 :=
  Nodes.suffix (start := 107) (count := 3) (qQ02_110 next) pQ02_107

private noncomputable def vQ02_104 : Nat :=
  fastBlock! Q 23500 78 0 2 104 3 vQ02_107

private theorem pQ02_104 :
    Nodes.pack ((Q.drop 104).take 3) 23500 78 0 2 vQ02_107 = vQ02_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_104 (next : Nodes.pack (Q.drop 116) 23500 78 0 2 0 = vQ02_116) : Nodes.pack (Q.drop 104) 23500 78 0 2 0 = vQ02_104 :=
  Nodes.suffix (start := 104) (count := 3) (qQ02_107 next) pQ02_104

private noncomputable def vQ02_101 : Nat :=
  fastBlock! Q 23500 78 0 2 101 3 vQ02_104

private theorem pQ02_101 :
    Nodes.pack ((Q.drop 101).take 3) 23500 78 0 2 vQ02_104 = vQ02_101 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_101 (next : Nodes.pack (Q.drop 116) 23500 78 0 2 0 = vQ02_116) : Nodes.pack (Q.drop 101) 23500 78 0 2 0 = vQ02_101 :=
  Nodes.suffix (start := 101) (count := 3) (qQ02_104 next) pQ02_101

private noncomputable def vQ02_98 : Nat :=
  fastBlock! Q 23500 78 0 2 98 3 vQ02_101

private theorem pQ02_98 :
    Nodes.pack ((Q.drop 98).take 3) 23500 78 0 2 vQ02_101 = vQ02_98 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_98 (next : Nodes.pack (Q.drop 116) 23500 78 0 2 0 = vQ02_116) : Nodes.pack (Q.drop 98) 23500 78 0 2 0 = vQ02_98 :=
  Nodes.suffix (start := 98) (count := 3) (qQ02_101 next) pQ02_98

private noncomputable def vQ02_95 : Nat :=
  fastBlock! Q 23500 78 0 2 95 3 vQ02_98

private theorem pQ02_95 :
    Nodes.pack ((Q.drop 95).take 3) 23500 78 0 2 vQ02_98 = vQ02_95 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_95 (next : Nodes.pack (Q.drop 116) 23500 78 0 2 0 = vQ02_116) : Nodes.pack (Q.drop 95) 23500 78 0 2 0 = vQ02_95 :=
  Nodes.suffix (start := 95) (count := 3) (qQ02_98 next) pQ02_95

private noncomputable def vQ02_92 : Nat :=
  fastBlock! Q 23500 78 0 2 92 3 vQ02_95

private theorem pQ02_92 :
    Nodes.pack ((Q.drop 92).take 3) 23500 78 0 2 vQ02_95 = vQ02_92 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_92 (next : Nodes.pack (Q.drop 116) 23500 78 0 2 0 = vQ02_116) : Nodes.pack (Q.drop 92) 23500 78 0 2 0 = vQ02_92 :=
  Nodes.suffix (start := 92) (count := 3) (qQ02_95 next) pQ02_92

private noncomputable def vQ02_89 : Nat :=
  fastBlock! Q 23500 78 0 2 89 3 vQ02_92

private theorem pQ02_89 :
    Nodes.pack ((Q.drop 89).take 3) 23500 78 0 2 vQ02_92 = vQ02_89 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_89 (next : Nodes.pack (Q.drop 116) 23500 78 0 2 0 = vQ02_116) : Nodes.pack (Q.drop 89) 23500 78 0 2 0 = vQ02_89 :=
  Nodes.suffix (start := 89) (count := 3) (qQ02_92 next) pQ02_89

private noncomputable def vQ02_86 : Nat :=
  fastBlock! Q 23500 78 0 2 86 3 vQ02_89

private theorem pQ02_86 :
    Nodes.pack ((Q.drop 86).take 3) 23500 78 0 2 vQ02_89 = vQ02_86 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_86 (next : Nodes.pack (Q.drop 116) 23500 78 0 2 0 = vQ02_116) : Nodes.pack (Q.drop 86) 23500 78 0 2 0 = vQ02_86 :=
  Nodes.suffix (start := 86) (count := 3) (qQ02_89 next) pQ02_86

private noncomputable def vQ02_83 : Nat :=
  fastBlock! Q 23500 78 0 2 83 3 vQ02_86

private theorem pQ02_83 :
    Nodes.pack ((Q.drop 83).take 3) 23500 78 0 2 vQ02_86 = vQ02_83 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_83 (next : Nodes.pack (Q.drop 116) 23500 78 0 2 0 = vQ02_116) : Nodes.pack (Q.drop 83) 23500 78 0 2 0 = vQ02_83 :=
  Nodes.suffix (start := 83) (count := 3) (qQ02_86 next) pQ02_83

private noncomputable def vQ02_80 : Nat :=
  fastBlock! Q 23500 78 0 2 80 3 vQ02_83

private theorem pQ02_80 :
    Nodes.pack ((Q.drop 80).take 3) 23500 78 0 2 vQ02_83 = vQ02_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_80 (next : Nodes.pack (Q.drop 116) 23500 78 0 2 0 = vQ02_116) : Nodes.pack (Q.drop 80) 23500 78 0 2 0 = vQ02_80 :=
  Nodes.suffix (start := 80) (count := 3) (qQ02_83 next) pQ02_80

private theorem pQ02_77 :
    Nodes.pack ((Q.drop 77).take 3) 23500 78 0 2 vQ02_80 = vQ02_77 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ02_77 (next : Nodes.pack (Q.drop 116) 23500 78 0 2 0 = vQ02_116) : Nodes.pack (Q.drop 77) 23500 78 0 2 0 = vQ02_77 :=
  Nodes.suffix (start := 77) (count := 3) (qQ02_80 next) pQ02_77

end Erdos699.Peaks.Eight.Ord0143.P232
