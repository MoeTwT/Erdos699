module

public import Erdos699.EightOrd0143Poly232BR1T1QEdges

/-!
# Rows 77 through 115 for form B, table Q, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ11_113 : Nat :=
  fastBlock! Q 23500 76 1 1 113 3 vQ11_116

private theorem pQ11_113 :
    Nodes.pack ((Q.drop 113).take 3) 23500 76 1 1 vQ11_116 = vQ11_113 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_113 (next : Nodes.pack (Q.drop 116) 23500 76 1 1 0 = vQ11_116) : Nodes.pack (Q.drop 113) 23500 76 1 1 0 = vQ11_113 :=
  Nodes.suffix (start := 113) (count := 3) next pQ11_113

private noncomputable def vQ11_110 : Nat :=
  fastBlock! Q 23500 76 1 1 110 3 vQ11_113

private theorem pQ11_110 :
    Nodes.pack ((Q.drop 110).take 3) 23500 76 1 1 vQ11_113 = vQ11_110 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_110 (next : Nodes.pack (Q.drop 116) 23500 76 1 1 0 = vQ11_116) : Nodes.pack (Q.drop 110) 23500 76 1 1 0 = vQ11_110 :=
  Nodes.suffix (start := 110) (count := 3) (qQ11_113 next) pQ11_110

private noncomputable def vQ11_107 : Nat :=
  fastBlock! Q 23500 76 1 1 107 3 vQ11_110

private theorem pQ11_107 :
    Nodes.pack ((Q.drop 107).take 3) 23500 76 1 1 vQ11_110 = vQ11_107 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_107 (next : Nodes.pack (Q.drop 116) 23500 76 1 1 0 = vQ11_116) : Nodes.pack (Q.drop 107) 23500 76 1 1 0 = vQ11_107 :=
  Nodes.suffix (start := 107) (count := 3) (qQ11_110 next) pQ11_107

private noncomputable def vQ11_104 : Nat :=
  fastBlock! Q 23500 76 1 1 104 3 vQ11_107

private theorem pQ11_104 :
    Nodes.pack ((Q.drop 104).take 3) 23500 76 1 1 vQ11_107 = vQ11_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_104 (next : Nodes.pack (Q.drop 116) 23500 76 1 1 0 = vQ11_116) : Nodes.pack (Q.drop 104) 23500 76 1 1 0 = vQ11_104 :=
  Nodes.suffix (start := 104) (count := 3) (qQ11_107 next) pQ11_104

private noncomputable def vQ11_101 : Nat :=
  fastBlock! Q 23500 76 1 1 101 3 vQ11_104

private theorem pQ11_101 :
    Nodes.pack ((Q.drop 101).take 3) 23500 76 1 1 vQ11_104 = vQ11_101 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_101 (next : Nodes.pack (Q.drop 116) 23500 76 1 1 0 = vQ11_116) : Nodes.pack (Q.drop 101) 23500 76 1 1 0 = vQ11_101 :=
  Nodes.suffix (start := 101) (count := 3) (qQ11_104 next) pQ11_101

private noncomputable def vQ11_98 : Nat :=
  fastBlock! Q 23500 76 1 1 98 3 vQ11_101

private theorem pQ11_98 :
    Nodes.pack ((Q.drop 98).take 3) 23500 76 1 1 vQ11_101 = vQ11_98 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_98 (next : Nodes.pack (Q.drop 116) 23500 76 1 1 0 = vQ11_116) : Nodes.pack (Q.drop 98) 23500 76 1 1 0 = vQ11_98 :=
  Nodes.suffix (start := 98) (count := 3) (qQ11_101 next) pQ11_98

private noncomputable def vQ11_95 : Nat :=
  fastBlock! Q 23500 76 1 1 95 3 vQ11_98

private theorem pQ11_95 :
    Nodes.pack ((Q.drop 95).take 3) 23500 76 1 1 vQ11_98 = vQ11_95 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_95 (next : Nodes.pack (Q.drop 116) 23500 76 1 1 0 = vQ11_116) : Nodes.pack (Q.drop 95) 23500 76 1 1 0 = vQ11_95 :=
  Nodes.suffix (start := 95) (count := 3) (qQ11_98 next) pQ11_95

private noncomputable def vQ11_92 : Nat :=
  fastBlock! Q 23500 76 1 1 92 3 vQ11_95

private theorem pQ11_92 :
    Nodes.pack ((Q.drop 92).take 3) 23500 76 1 1 vQ11_95 = vQ11_92 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_92 (next : Nodes.pack (Q.drop 116) 23500 76 1 1 0 = vQ11_116) : Nodes.pack (Q.drop 92) 23500 76 1 1 0 = vQ11_92 :=
  Nodes.suffix (start := 92) (count := 3) (qQ11_95 next) pQ11_92

private noncomputable def vQ11_89 : Nat :=
  fastBlock! Q 23500 76 1 1 89 3 vQ11_92

private theorem pQ11_89 :
    Nodes.pack ((Q.drop 89).take 3) 23500 76 1 1 vQ11_92 = vQ11_89 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_89 (next : Nodes.pack (Q.drop 116) 23500 76 1 1 0 = vQ11_116) : Nodes.pack (Q.drop 89) 23500 76 1 1 0 = vQ11_89 :=
  Nodes.suffix (start := 89) (count := 3) (qQ11_92 next) pQ11_89

private noncomputable def vQ11_86 : Nat :=
  fastBlock! Q 23500 76 1 1 86 3 vQ11_89

private theorem pQ11_86 :
    Nodes.pack ((Q.drop 86).take 3) 23500 76 1 1 vQ11_89 = vQ11_86 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_86 (next : Nodes.pack (Q.drop 116) 23500 76 1 1 0 = vQ11_116) : Nodes.pack (Q.drop 86) 23500 76 1 1 0 = vQ11_86 :=
  Nodes.suffix (start := 86) (count := 3) (qQ11_89 next) pQ11_86

private noncomputable def vQ11_83 : Nat :=
  fastBlock! Q 23500 76 1 1 83 3 vQ11_86

private theorem pQ11_83 :
    Nodes.pack ((Q.drop 83).take 3) 23500 76 1 1 vQ11_86 = vQ11_83 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_83 (next : Nodes.pack (Q.drop 116) 23500 76 1 1 0 = vQ11_116) : Nodes.pack (Q.drop 83) 23500 76 1 1 0 = vQ11_83 :=
  Nodes.suffix (start := 83) (count := 3) (qQ11_86 next) pQ11_83

private noncomputable def vQ11_80 : Nat :=
  fastBlock! Q 23500 76 1 1 80 3 vQ11_83

private theorem pQ11_80 :
    Nodes.pack ((Q.drop 80).take 3) 23500 76 1 1 vQ11_83 = vQ11_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_80 (next : Nodes.pack (Q.drop 116) 23500 76 1 1 0 = vQ11_116) : Nodes.pack (Q.drop 80) 23500 76 1 1 0 = vQ11_80 :=
  Nodes.suffix (start := 80) (count := 3) (qQ11_83 next) pQ11_80

private theorem pQ11_77 :
    Nodes.pack ((Q.drop 77).take 3) 23500 76 1 1 vQ11_80 = vQ11_77 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ11_77 (next : Nodes.pack (Q.drop 116) 23500 76 1 1 0 = vQ11_116) : Nodes.pack (Q.drop 77) 23500 76 1 1 0 = vQ11_77 :=
  Nodes.suffix (start := 77) (count := 3) (qQ11_80 next) pQ11_77

end Erdos699.Peaks.Eight.Ord0143.P232
