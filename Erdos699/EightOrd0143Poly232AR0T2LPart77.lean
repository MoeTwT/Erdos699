module

public import Erdos699.EightOrd0143Poly232AR0T2LEdges

/-!
# Rows 77 through 115 for form A, table L, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL02_113 : Nat :=
  fastBlock! L 23500 78 0 2 113 3 vL02_116

private theorem pL02_113 :
    Nodes.pack ((L.drop 113).take 3) 23500 78 0 2 vL02_116 = vL02_113 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_113 (next : Nodes.pack (L.drop 116) 23500 78 0 2 0 = vL02_116) : Nodes.pack (L.drop 113) 23500 78 0 2 0 = vL02_113 :=
  Nodes.suffix (start := 113) (count := 3) next pL02_113

private noncomputable def vL02_110 : Nat :=
  fastBlock! L 23500 78 0 2 110 3 vL02_113

private theorem pL02_110 :
    Nodes.pack ((L.drop 110).take 3) 23500 78 0 2 vL02_113 = vL02_110 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_110 (next : Nodes.pack (L.drop 116) 23500 78 0 2 0 = vL02_116) : Nodes.pack (L.drop 110) 23500 78 0 2 0 = vL02_110 :=
  Nodes.suffix (start := 110) (count := 3) (qL02_113 next) pL02_110

private noncomputable def vL02_107 : Nat :=
  fastBlock! L 23500 78 0 2 107 3 vL02_110

private theorem pL02_107 :
    Nodes.pack ((L.drop 107).take 3) 23500 78 0 2 vL02_110 = vL02_107 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_107 (next : Nodes.pack (L.drop 116) 23500 78 0 2 0 = vL02_116) : Nodes.pack (L.drop 107) 23500 78 0 2 0 = vL02_107 :=
  Nodes.suffix (start := 107) (count := 3) (qL02_110 next) pL02_107

private noncomputable def vL02_104 : Nat :=
  fastBlock! L 23500 78 0 2 104 3 vL02_107

private theorem pL02_104 :
    Nodes.pack ((L.drop 104).take 3) 23500 78 0 2 vL02_107 = vL02_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_104 (next : Nodes.pack (L.drop 116) 23500 78 0 2 0 = vL02_116) : Nodes.pack (L.drop 104) 23500 78 0 2 0 = vL02_104 :=
  Nodes.suffix (start := 104) (count := 3) (qL02_107 next) pL02_104

private noncomputable def vL02_101 : Nat :=
  fastBlock! L 23500 78 0 2 101 3 vL02_104

private theorem pL02_101 :
    Nodes.pack ((L.drop 101).take 3) 23500 78 0 2 vL02_104 = vL02_101 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_101 (next : Nodes.pack (L.drop 116) 23500 78 0 2 0 = vL02_116) : Nodes.pack (L.drop 101) 23500 78 0 2 0 = vL02_101 :=
  Nodes.suffix (start := 101) (count := 3) (qL02_104 next) pL02_101

private noncomputable def vL02_98 : Nat :=
  fastBlock! L 23500 78 0 2 98 3 vL02_101

private theorem pL02_98 :
    Nodes.pack ((L.drop 98).take 3) 23500 78 0 2 vL02_101 = vL02_98 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_98 (next : Nodes.pack (L.drop 116) 23500 78 0 2 0 = vL02_116) : Nodes.pack (L.drop 98) 23500 78 0 2 0 = vL02_98 :=
  Nodes.suffix (start := 98) (count := 3) (qL02_101 next) pL02_98

private noncomputable def vL02_95 : Nat :=
  fastBlock! L 23500 78 0 2 95 3 vL02_98

private theorem pL02_95 :
    Nodes.pack ((L.drop 95).take 3) 23500 78 0 2 vL02_98 = vL02_95 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_95 (next : Nodes.pack (L.drop 116) 23500 78 0 2 0 = vL02_116) : Nodes.pack (L.drop 95) 23500 78 0 2 0 = vL02_95 :=
  Nodes.suffix (start := 95) (count := 3) (qL02_98 next) pL02_95

private noncomputable def vL02_92 : Nat :=
  fastBlock! L 23500 78 0 2 92 3 vL02_95

private theorem pL02_92 :
    Nodes.pack ((L.drop 92).take 3) 23500 78 0 2 vL02_95 = vL02_92 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_92 (next : Nodes.pack (L.drop 116) 23500 78 0 2 0 = vL02_116) : Nodes.pack (L.drop 92) 23500 78 0 2 0 = vL02_92 :=
  Nodes.suffix (start := 92) (count := 3) (qL02_95 next) pL02_92

private noncomputable def vL02_89 : Nat :=
  fastBlock! L 23500 78 0 2 89 3 vL02_92

private theorem pL02_89 :
    Nodes.pack ((L.drop 89).take 3) 23500 78 0 2 vL02_92 = vL02_89 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_89 (next : Nodes.pack (L.drop 116) 23500 78 0 2 0 = vL02_116) : Nodes.pack (L.drop 89) 23500 78 0 2 0 = vL02_89 :=
  Nodes.suffix (start := 89) (count := 3) (qL02_92 next) pL02_89

private noncomputable def vL02_86 : Nat :=
  fastBlock! L 23500 78 0 2 86 3 vL02_89

private theorem pL02_86 :
    Nodes.pack ((L.drop 86).take 3) 23500 78 0 2 vL02_89 = vL02_86 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_86 (next : Nodes.pack (L.drop 116) 23500 78 0 2 0 = vL02_116) : Nodes.pack (L.drop 86) 23500 78 0 2 0 = vL02_86 :=
  Nodes.suffix (start := 86) (count := 3) (qL02_89 next) pL02_86

private noncomputable def vL02_83 : Nat :=
  fastBlock! L 23500 78 0 2 83 3 vL02_86

private theorem pL02_83 :
    Nodes.pack ((L.drop 83).take 3) 23500 78 0 2 vL02_86 = vL02_83 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_83 (next : Nodes.pack (L.drop 116) 23500 78 0 2 0 = vL02_116) : Nodes.pack (L.drop 83) 23500 78 0 2 0 = vL02_83 :=
  Nodes.suffix (start := 83) (count := 3) (qL02_86 next) pL02_83

private noncomputable def vL02_80 : Nat :=
  fastBlock! L 23500 78 0 2 80 3 vL02_83

private theorem pL02_80 :
    Nodes.pack ((L.drop 80).take 3) 23500 78 0 2 vL02_83 = vL02_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_80 (next : Nodes.pack (L.drop 116) 23500 78 0 2 0 = vL02_116) : Nodes.pack (L.drop 80) 23500 78 0 2 0 = vL02_80 :=
  Nodes.suffix (start := 80) (count := 3) (qL02_83 next) pL02_80

private theorem pL02_77 :
    Nodes.pack ((L.drop 77).take 3) 23500 78 0 2 vL02_80 = vL02_77 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL02_77 (next : Nodes.pack (L.drop 116) 23500 78 0 2 0 = vL02_116) : Nodes.pack (L.drop 77) 23500 78 0 2 0 = vL02_77 :=
  Nodes.suffix (start := 77) (count := 3) (qL02_80 next) pL02_77

end Erdos699.Peaks.Eight.Ord0143.P232
