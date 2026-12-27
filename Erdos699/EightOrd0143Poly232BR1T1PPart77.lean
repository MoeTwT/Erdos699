module

public import Erdos699.EightOrd0143Poly232BR1T1PEdges

/-!
# Rows 77 through 115 for form B, table P, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP11_113 : Nat :=
  fastBlock! P 23500 76 1 1 113 3 vP11_116

private theorem pP11_113 :
    Nodes.pack ((P.drop 113).take 3) 23500 76 1 1 vP11_116 = vP11_113 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_113 (next : Nodes.pack (P.drop 116) 23500 76 1 1 0 = vP11_116) : Nodes.pack (P.drop 113) 23500 76 1 1 0 = vP11_113 :=
  Nodes.suffix (start := 113) (count := 3) next pP11_113

private noncomputable def vP11_110 : Nat :=
  fastBlock! P 23500 76 1 1 110 3 vP11_113

private theorem pP11_110 :
    Nodes.pack ((P.drop 110).take 3) 23500 76 1 1 vP11_113 = vP11_110 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_110 (next : Nodes.pack (P.drop 116) 23500 76 1 1 0 = vP11_116) : Nodes.pack (P.drop 110) 23500 76 1 1 0 = vP11_110 :=
  Nodes.suffix (start := 110) (count := 3) (qP11_113 next) pP11_110

private noncomputable def vP11_107 : Nat :=
  fastBlock! P 23500 76 1 1 107 3 vP11_110

private theorem pP11_107 :
    Nodes.pack ((P.drop 107).take 3) 23500 76 1 1 vP11_110 = vP11_107 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_107 (next : Nodes.pack (P.drop 116) 23500 76 1 1 0 = vP11_116) : Nodes.pack (P.drop 107) 23500 76 1 1 0 = vP11_107 :=
  Nodes.suffix (start := 107) (count := 3) (qP11_110 next) pP11_107

private noncomputable def vP11_104 : Nat :=
  fastBlock! P 23500 76 1 1 104 3 vP11_107

private theorem pP11_104 :
    Nodes.pack ((P.drop 104).take 3) 23500 76 1 1 vP11_107 = vP11_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_104 (next : Nodes.pack (P.drop 116) 23500 76 1 1 0 = vP11_116) : Nodes.pack (P.drop 104) 23500 76 1 1 0 = vP11_104 :=
  Nodes.suffix (start := 104) (count := 3) (qP11_107 next) pP11_104

private noncomputable def vP11_101 : Nat :=
  fastBlock! P 23500 76 1 1 101 3 vP11_104

private theorem pP11_101 :
    Nodes.pack ((P.drop 101).take 3) 23500 76 1 1 vP11_104 = vP11_101 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_101 (next : Nodes.pack (P.drop 116) 23500 76 1 1 0 = vP11_116) : Nodes.pack (P.drop 101) 23500 76 1 1 0 = vP11_101 :=
  Nodes.suffix (start := 101) (count := 3) (qP11_104 next) pP11_101

private noncomputable def vP11_98 : Nat :=
  fastBlock! P 23500 76 1 1 98 3 vP11_101

private theorem pP11_98 :
    Nodes.pack ((P.drop 98).take 3) 23500 76 1 1 vP11_101 = vP11_98 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_98 (next : Nodes.pack (P.drop 116) 23500 76 1 1 0 = vP11_116) : Nodes.pack (P.drop 98) 23500 76 1 1 0 = vP11_98 :=
  Nodes.suffix (start := 98) (count := 3) (qP11_101 next) pP11_98

private noncomputable def vP11_95 : Nat :=
  fastBlock! P 23500 76 1 1 95 3 vP11_98

private theorem pP11_95 :
    Nodes.pack ((P.drop 95).take 3) 23500 76 1 1 vP11_98 = vP11_95 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_95 (next : Nodes.pack (P.drop 116) 23500 76 1 1 0 = vP11_116) : Nodes.pack (P.drop 95) 23500 76 1 1 0 = vP11_95 :=
  Nodes.suffix (start := 95) (count := 3) (qP11_98 next) pP11_95

private noncomputable def vP11_92 : Nat :=
  fastBlock! P 23500 76 1 1 92 3 vP11_95

private theorem pP11_92 :
    Nodes.pack ((P.drop 92).take 3) 23500 76 1 1 vP11_95 = vP11_92 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_92 (next : Nodes.pack (P.drop 116) 23500 76 1 1 0 = vP11_116) : Nodes.pack (P.drop 92) 23500 76 1 1 0 = vP11_92 :=
  Nodes.suffix (start := 92) (count := 3) (qP11_95 next) pP11_92

private noncomputable def vP11_89 : Nat :=
  fastBlock! P 23500 76 1 1 89 3 vP11_92

private theorem pP11_89 :
    Nodes.pack ((P.drop 89).take 3) 23500 76 1 1 vP11_92 = vP11_89 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_89 (next : Nodes.pack (P.drop 116) 23500 76 1 1 0 = vP11_116) : Nodes.pack (P.drop 89) 23500 76 1 1 0 = vP11_89 :=
  Nodes.suffix (start := 89) (count := 3) (qP11_92 next) pP11_89

private noncomputable def vP11_86 : Nat :=
  fastBlock! P 23500 76 1 1 86 3 vP11_89

private theorem pP11_86 :
    Nodes.pack ((P.drop 86).take 3) 23500 76 1 1 vP11_89 = vP11_86 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_86 (next : Nodes.pack (P.drop 116) 23500 76 1 1 0 = vP11_116) : Nodes.pack (P.drop 86) 23500 76 1 1 0 = vP11_86 :=
  Nodes.suffix (start := 86) (count := 3) (qP11_89 next) pP11_86

private noncomputable def vP11_83 : Nat :=
  fastBlock! P 23500 76 1 1 83 3 vP11_86

private theorem pP11_83 :
    Nodes.pack ((P.drop 83).take 3) 23500 76 1 1 vP11_86 = vP11_83 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_83 (next : Nodes.pack (P.drop 116) 23500 76 1 1 0 = vP11_116) : Nodes.pack (P.drop 83) 23500 76 1 1 0 = vP11_83 :=
  Nodes.suffix (start := 83) (count := 3) (qP11_86 next) pP11_83

private noncomputable def vP11_80 : Nat :=
  fastBlock! P 23500 76 1 1 80 3 vP11_83

private theorem pP11_80 :
    Nodes.pack ((P.drop 80).take 3) 23500 76 1 1 vP11_83 = vP11_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_80 (next : Nodes.pack (P.drop 116) 23500 76 1 1 0 = vP11_116) : Nodes.pack (P.drop 80) 23500 76 1 1 0 = vP11_80 :=
  Nodes.suffix (start := 80) (count := 3) (qP11_83 next) pP11_80

private theorem pP11_77 :
    Nodes.pack ((P.drop 77).take 3) 23500 76 1 1 vP11_80 = vP11_77 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP11_77 (next : Nodes.pack (P.drop 116) 23500 76 1 1 0 = vP11_116) : Nodes.pack (P.drop 77) 23500 76 1 1 0 = vP11_77 :=
  Nodes.suffix (start := 77) (count := 3) (qP11_80 next) pP11_77

end Erdos699.Peaks.Eight.Ord0143.P232
