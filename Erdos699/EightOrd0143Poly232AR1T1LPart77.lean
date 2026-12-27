module

public import Erdos699.EightOrd0143Poly232AR1T1LEdges

/-!
# Rows 77 through 115 for form A, table L, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL11_113 : Nat :=
  fastBlock! L 23500 76 1 1 113 3 vL11_116

private theorem pL11_113 :
    Nodes.pack ((L.drop 113).take 3) 23500 76 1 1 vL11_116 = vL11_113 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_113 (next : Nodes.pack (L.drop 116) 23500 76 1 1 0 = vL11_116) : Nodes.pack (L.drop 113) 23500 76 1 1 0 = vL11_113 :=
  Nodes.suffix (start := 113) (count := 3) next pL11_113

private noncomputable def vL11_110 : Nat :=
  fastBlock! L 23500 76 1 1 110 3 vL11_113

private theorem pL11_110 :
    Nodes.pack ((L.drop 110).take 3) 23500 76 1 1 vL11_113 = vL11_110 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_110 (next : Nodes.pack (L.drop 116) 23500 76 1 1 0 = vL11_116) : Nodes.pack (L.drop 110) 23500 76 1 1 0 = vL11_110 :=
  Nodes.suffix (start := 110) (count := 3) (qL11_113 next) pL11_110

private noncomputable def vL11_107 : Nat :=
  fastBlock! L 23500 76 1 1 107 3 vL11_110

private theorem pL11_107 :
    Nodes.pack ((L.drop 107).take 3) 23500 76 1 1 vL11_110 = vL11_107 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_107 (next : Nodes.pack (L.drop 116) 23500 76 1 1 0 = vL11_116) : Nodes.pack (L.drop 107) 23500 76 1 1 0 = vL11_107 :=
  Nodes.suffix (start := 107) (count := 3) (qL11_110 next) pL11_107

private noncomputable def vL11_104 : Nat :=
  fastBlock! L 23500 76 1 1 104 3 vL11_107

private theorem pL11_104 :
    Nodes.pack ((L.drop 104).take 3) 23500 76 1 1 vL11_107 = vL11_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_104 (next : Nodes.pack (L.drop 116) 23500 76 1 1 0 = vL11_116) : Nodes.pack (L.drop 104) 23500 76 1 1 0 = vL11_104 :=
  Nodes.suffix (start := 104) (count := 3) (qL11_107 next) pL11_104

private noncomputable def vL11_101 : Nat :=
  fastBlock! L 23500 76 1 1 101 3 vL11_104

private theorem pL11_101 :
    Nodes.pack ((L.drop 101).take 3) 23500 76 1 1 vL11_104 = vL11_101 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_101 (next : Nodes.pack (L.drop 116) 23500 76 1 1 0 = vL11_116) : Nodes.pack (L.drop 101) 23500 76 1 1 0 = vL11_101 :=
  Nodes.suffix (start := 101) (count := 3) (qL11_104 next) pL11_101

private noncomputable def vL11_98 : Nat :=
  fastBlock! L 23500 76 1 1 98 3 vL11_101

private theorem pL11_98 :
    Nodes.pack ((L.drop 98).take 3) 23500 76 1 1 vL11_101 = vL11_98 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_98 (next : Nodes.pack (L.drop 116) 23500 76 1 1 0 = vL11_116) : Nodes.pack (L.drop 98) 23500 76 1 1 0 = vL11_98 :=
  Nodes.suffix (start := 98) (count := 3) (qL11_101 next) pL11_98

private noncomputable def vL11_95 : Nat :=
  fastBlock! L 23500 76 1 1 95 3 vL11_98

private theorem pL11_95 :
    Nodes.pack ((L.drop 95).take 3) 23500 76 1 1 vL11_98 = vL11_95 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_95 (next : Nodes.pack (L.drop 116) 23500 76 1 1 0 = vL11_116) : Nodes.pack (L.drop 95) 23500 76 1 1 0 = vL11_95 :=
  Nodes.suffix (start := 95) (count := 3) (qL11_98 next) pL11_95

private noncomputable def vL11_92 : Nat :=
  fastBlock! L 23500 76 1 1 92 3 vL11_95

private theorem pL11_92 :
    Nodes.pack ((L.drop 92).take 3) 23500 76 1 1 vL11_95 = vL11_92 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_92 (next : Nodes.pack (L.drop 116) 23500 76 1 1 0 = vL11_116) : Nodes.pack (L.drop 92) 23500 76 1 1 0 = vL11_92 :=
  Nodes.suffix (start := 92) (count := 3) (qL11_95 next) pL11_92

private noncomputable def vL11_89 : Nat :=
  fastBlock! L 23500 76 1 1 89 3 vL11_92

private theorem pL11_89 :
    Nodes.pack ((L.drop 89).take 3) 23500 76 1 1 vL11_92 = vL11_89 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_89 (next : Nodes.pack (L.drop 116) 23500 76 1 1 0 = vL11_116) : Nodes.pack (L.drop 89) 23500 76 1 1 0 = vL11_89 :=
  Nodes.suffix (start := 89) (count := 3) (qL11_92 next) pL11_89

private noncomputable def vL11_86 : Nat :=
  fastBlock! L 23500 76 1 1 86 3 vL11_89

private theorem pL11_86 :
    Nodes.pack ((L.drop 86).take 3) 23500 76 1 1 vL11_89 = vL11_86 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_86 (next : Nodes.pack (L.drop 116) 23500 76 1 1 0 = vL11_116) : Nodes.pack (L.drop 86) 23500 76 1 1 0 = vL11_86 :=
  Nodes.suffix (start := 86) (count := 3) (qL11_89 next) pL11_86

private noncomputable def vL11_83 : Nat :=
  fastBlock! L 23500 76 1 1 83 3 vL11_86

private theorem pL11_83 :
    Nodes.pack ((L.drop 83).take 3) 23500 76 1 1 vL11_86 = vL11_83 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_83 (next : Nodes.pack (L.drop 116) 23500 76 1 1 0 = vL11_116) : Nodes.pack (L.drop 83) 23500 76 1 1 0 = vL11_83 :=
  Nodes.suffix (start := 83) (count := 3) (qL11_86 next) pL11_83

private noncomputable def vL11_80 : Nat :=
  fastBlock! L 23500 76 1 1 80 3 vL11_83

private theorem pL11_80 :
    Nodes.pack ((L.drop 80).take 3) 23500 76 1 1 vL11_83 = vL11_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_80 (next : Nodes.pack (L.drop 116) 23500 76 1 1 0 = vL11_116) : Nodes.pack (L.drop 80) 23500 76 1 1 0 = vL11_80 :=
  Nodes.suffix (start := 80) (count := 3) (qL11_83 next) pL11_80

private theorem pL11_77 :
    Nodes.pack ((L.drop 77).take 3) 23500 76 1 1 vL11_80 = vL11_77 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL11_77 (next : Nodes.pack (L.drop 116) 23500 76 1 1 0 = vL11_116) : Nodes.pack (L.drop 77) 23500 76 1 1 0 = vL11_77 :=
  Nodes.suffix (start := 77) (count := 3) (qL11_80 next) pL11_77

end Erdos699.Peaks.Eight.Ord0143.P232
