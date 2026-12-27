module

public import Erdos699.EightOrd0143Poly232BR0T2PEdges

/-!
# Rows 77 through 115 for form B, table P, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP02_113 : Nat :=
  fastBlock! P 23500 78 0 2 113 3 vP02_116

private theorem pP02_113 :
    Nodes.pack ((P.drop 113).take 3) 23500 78 0 2 vP02_116 = vP02_113 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_113 (next : Nodes.pack (P.drop 116) 23500 78 0 2 0 = vP02_116) : Nodes.pack (P.drop 113) 23500 78 0 2 0 = vP02_113 :=
  Nodes.suffix (start := 113) (count := 3) next pP02_113

private noncomputable def vP02_110 : Nat :=
  fastBlock! P 23500 78 0 2 110 3 vP02_113

private theorem pP02_110 :
    Nodes.pack ((P.drop 110).take 3) 23500 78 0 2 vP02_113 = vP02_110 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_110 (next : Nodes.pack (P.drop 116) 23500 78 0 2 0 = vP02_116) : Nodes.pack (P.drop 110) 23500 78 0 2 0 = vP02_110 :=
  Nodes.suffix (start := 110) (count := 3) (qP02_113 next) pP02_110

private noncomputable def vP02_107 : Nat :=
  fastBlock! P 23500 78 0 2 107 3 vP02_110

private theorem pP02_107 :
    Nodes.pack ((P.drop 107).take 3) 23500 78 0 2 vP02_110 = vP02_107 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_107 (next : Nodes.pack (P.drop 116) 23500 78 0 2 0 = vP02_116) : Nodes.pack (P.drop 107) 23500 78 0 2 0 = vP02_107 :=
  Nodes.suffix (start := 107) (count := 3) (qP02_110 next) pP02_107

private noncomputable def vP02_104 : Nat :=
  fastBlock! P 23500 78 0 2 104 3 vP02_107

private theorem pP02_104 :
    Nodes.pack ((P.drop 104).take 3) 23500 78 0 2 vP02_107 = vP02_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_104 (next : Nodes.pack (P.drop 116) 23500 78 0 2 0 = vP02_116) : Nodes.pack (P.drop 104) 23500 78 0 2 0 = vP02_104 :=
  Nodes.suffix (start := 104) (count := 3) (qP02_107 next) pP02_104

private noncomputable def vP02_101 : Nat :=
  fastBlock! P 23500 78 0 2 101 3 vP02_104

private theorem pP02_101 :
    Nodes.pack ((P.drop 101).take 3) 23500 78 0 2 vP02_104 = vP02_101 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_101 (next : Nodes.pack (P.drop 116) 23500 78 0 2 0 = vP02_116) : Nodes.pack (P.drop 101) 23500 78 0 2 0 = vP02_101 :=
  Nodes.suffix (start := 101) (count := 3) (qP02_104 next) pP02_101

private noncomputable def vP02_98 : Nat :=
  fastBlock! P 23500 78 0 2 98 3 vP02_101

private theorem pP02_98 :
    Nodes.pack ((P.drop 98).take 3) 23500 78 0 2 vP02_101 = vP02_98 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_98 (next : Nodes.pack (P.drop 116) 23500 78 0 2 0 = vP02_116) : Nodes.pack (P.drop 98) 23500 78 0 2 0 = vP02_98 :=
  Nodes.suffix (start := 98) (count := 3) (qP02_101 next) pP02_98

private noncomputable def vP02_95 : Nat :=
  fastBlock! P 23500 78 0 2 95 3 vP02_98

private theorem pP02_95 :
    Nodes.pack ((P.drop 95).take 3) 23500 78 0 2 vP02_98 = vP02_95 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_95 (next : Nodes.pack (P.drop 116) 23500 78 0 2 0 = vP02_116) : Nodes.pack (P.drop 95) 23500 78 0 2 0 = vP02_95 :=
  Nodes.suffix (start := 95) (count := 3) (qP02_98 next) pP02_95

private noncomputable def vP02_92 : Nat :=
  fastBlock! P 23500 78 0 2 92 3 vP02_95

private theorem pP02_92 :
    Nodes.pack ((P.drop 92).take 3) 23500 78 0 2 vP02_95 = vP02_92 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_92 (next : Nodes.pack (P.drop 116) 23500 78 0 2 0 = vP02_116) : Nodes.pack (P.drop 92) 23500 78 0 2 0 = vP02_92 :=
  Nodes.suffix (start := 92) (count := 3) (qP02_95 next) pP02_92

private noncomputable def vP02_89 : Nat :=
  fastBlock! P 23500 78 0 2 89 3 vP02_92

private theorem pP02_89 :
    Nodes.pack ((P.drop 89).take 3) 23500 78 0 2 vP02_92 = vP02_89 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_89 (next : Nodes.pack (P.drop 116) 23500 78 0 2 0 = vP02_116) : Nodes.pack (P.drop 89) 23500 78 0 2 0 = vP02_89 :=
  Nodes.suffix (start := 89) (count := 3) (qP02_92 next) pP02_89

private noncomputable def vP02_86 : Nat :=
  fastBlock! P 23500 78 0 2 86 3 vP02_89

private theorem pP02_86 :
    Nodes.pack ((P.drop 86).take 3) 23500 78 0 2 vP02_89 = vP02_86 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_86 (next : Nodes.pack (P.drop 116) 23500 78 0 2 0 = vP02_116) : Nodes.pack (P.drop 86) 23500 78 0 2 0 = vP02_86 :=
  Nodes.suffix (start := 86) (count := 3) (qP02_89 next) pP02_86

private noncomputable def vP02_83 : Nat :=
  fastBlock! P 23500 78 0 2 83 3 vP02_86

private theorem pP02_83 :
    Nodes.pack ((P.drop 83).take 3) 23500 78 0 2 vP02_86 = vP02_83 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_83 (next : Nodes.pack (P.drop 116) 23500 78 0 2 0 = vP02_116) : Nodes.pack (P.drop 83) 23500 78 0 2 0 = vP02_83 :=
  Nodes.suffix (start := 83) (count := 3) (qP02_86 next) pP02_83

private noncomputable def vP02_80 : Nat :=
  fastBlock! P 23500 78 0 2 80 3 vP02_83

private theorem pP02_80 :
    Nodes.pack ((P.drop 80).take 3) 23500 78 0 2 vP02_83 = vP02_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_80 (next : Nodes.pack (P.drop 116) 23500 78 0 2 0 = vP02_116) : Nodes.pack (P.drop 80) 23500 78 0 2 0 = vP02_80 :=
  Nodes.suffix (start := 80) (count := 3) (qP02_83 next) pP02_80

private theorem pP02_77 :
    Nodes.pack ((P.drop 77).take 3) 23500 78 0 2 vP02_80 = vP02_77 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP02_77 (next : Nodes.pack (P.drop 116) 23500 78 0 2 0 = vP02_116) : Nodes.pack (P.drop 77) 23500 78 0 2 0 = vP02_77 :=
  Nodes.suffix (start := 77) (count := 3) (qP02_80 next) pP02_77

end Erdos699.Peaks.Eight.Ord0143.P232
