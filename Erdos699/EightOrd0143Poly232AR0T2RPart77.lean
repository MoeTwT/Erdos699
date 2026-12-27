module

public import Erdos699.EightOrd0143Poly232AR0T2REdges

/-!
# Rows 77 through 115 for form A, table R, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR02_113 : Nat :=
  fastBlock! R 23500 78 0 2 113 3 vR02_116

private theorem pR02_113 :
    Nodes.pack ((R.drop 113).take 3) 23500 78 0 2 vR02_116 = vR02_113 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_113 (next : Nodes.pack (R.drop 116) 23500 78 0 2 0 = vR02_116) : Nodes.pack (R.drop 113) 23500 78 0 2 0 = vR02_113 :=
  Nodes.suffix (start := 113) (count := 3) next pR02_113

private noncomputable def vR02_110 : Nat :=
  fastBlock! R 23500 78 0 2 110 3 vR02_113

private theorem pR02_110 :
    Nodes.pack ((R.drop 110).take 3) 23500 78 0 2 vR02_113 = vR02_110 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_110 (next : Nodes.pack (R.drop 116) 23500 78 0 2 0 = vR02_116) : Nodes.pack (R.drop 110) 23500 78 0 2 0 = vR02_110 :=
  Nodes.suffix (start := 110) (count := 3) (qR02_113 next) pR02_110

private noncomputable def vR02_107 : Nat :=
  fastBlock! R 23500 78 0 2 107 3 vR02_110

private theorem pR02_107 :
    Nodes.pack ((R.drop 107).take 3) 23500 78 0 2 vR02_110 = vR02_107 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_107 (next : Nodes.pack (R.drop 116) 23500 78 0 2 0 = vR02_116) : Nodes.pack (R.drop 107) 23500 78 0 2 0 = vR02_107 :=
  Nodes.suffix (start := 107) (count := 3) (qR02_110 next) pR02_107

private noncomputable def vR02_104 : Nat :=
  fastBlock! R 23500 78 0 2 104 3 vR02_107

private theorem pR02_104 :
    Nodes.pack ((R.drop 104).take 3) 23500 78 0 2 vR02_107 = vR02_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_104 (next : Nodes.pack (R.drop 116) 23500 78 0 2 0 = vR02_116) : Nodes.pack (R.drop 104) 23500 78 0 2 0 = vR02_104 :=
  Nodes.suffix (start := 104) (count := 3) (qR02_107 next) pR02_104

private noncomputable def vR02_101 : Nat :=
  fastBlock! R 23500 78 0 2 101 3 vR02_104

private theorem pR02_101 :
    Nodes.pack ((R.drop 101).take 3) 23500 78 0 2 vR02_104 = vR02_101 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_101 (next : Nodes.pack (R.drop 116) 23500 78 0 2 0 = vR02_116) : Nodes.pack (R.drop 101) 23500 78 0 2 0 = vR02_101 :=
  Nodes.suffix (start := 101) (count := 3) (qR02_104 next) pR02_101

private noncomputable def vR02_98 : Nat :=
  fastBlock! R 23500 78 0 2 98 3 vR02_101

private theorem pR02_98 :
    Nodes.pack ((R.drop 98).take 3) 23500 78 0 2 vR02_101 = vR02_98 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_98 (next : Nodes.pack (R.drop 116) 23500 78 0 2 0 = vR02_116) : Nodes.pack (R.drop 98) 23500 78 0 2 0 = vR02_98 :=
  Nodes.suffix (start := 98) (count := 3) (qR02_101 next) pR02_98

private noncomputable def vR02_95 : Nat :=
  fastBlock! R 23500 78 0 2 95 3 vR02_98

private theorem pR02_95 :
    Nodes.pack ((R.drop 95).take 3) 23500 78 0 2 vR02_98 = vR02_95 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_95 (next : Nodes.pack (R.drop 116) 23500 78 0 2 0 = vR02_116) : Nodes.pack (R.drop 95) 23500 78 0 2 0 = vR02_95 :=
  Nodes.suffix (start := 95) (count := 3) (qR02_98 next) pR02_95

private noncomputable def vR02_92 : Nat :=
  fastBlock! R 23500 78 0 2 92 3 vR02_95

private theorem pR02_92 :
    Nodes.pack ((R.drop 92).take 3) 23500 78 0 2 vR02_95 = vR02_92 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_92 (next : Nodes.pack (R.drop 116) 23500 78 0 2 0 = vR02_116) : Nodes.pack (R.drop 92) 23500 78 0 2 0 = vR02_92 :=
  Nodes.suffix (start := 92) (count := 3) (qR02_95 next) pR02_92

private noncomputable def vR02_89 : Nat :=
  fastBlock! R 23500 78 0 2 89 3 vR02_92

private theorem pR02_89 :
    Nodes.pack ((R.drop 89).take 3) 23500 78 0 2 vR02_92 = vR02_89 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_89 (next : Nodes.pack (R.drop 116) 23500 78 0 2 0 = vR02_116) : Nodes.pack (R.drop 89) 23500 78 0 2 0 = vR02_89 :=
  Nodes.suffix (start := 89) (count := 3) (qR02_92 next) pR02_89

private noncomputable def vR02_86 : Nat :=
  fastBlock! R 23500 78 0 2 86 3 vR02_89

private theorem pR02_86 :
    Nodes.pack ((R.drop 86).take 3) 23500 78 0 2 vR02_89 = vR02_86 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_86 (next : Nodes.pack (R.drop 116) 23500 78 0 2 0 = vR02_116) : Nodes.pack (R.drop 86) 23500 78 0 2 0 = vR02_86 :=
  Nodes.suffix (start := 86) (count := 3) (qR02_89 next) pR02_86

private noncomputable def vR02_83 : Nat :=
  fastBlock! R 23500 78 0 2 83 3 vR02_86

private theorem pR02_83 :
    Nodes.pack ((R.drop 83).take 3) 23500 78 0 2 vR02_86 = vR02_83 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_83 (next : Nodes.pack (R.drop 116) 23500 78 0 2 0 = vR02_116) : Nodes.pack (R.drop 83) 23500 78 0 2 0 = vR02_83 :=
  Nodes.suffix (start := 83) (count := 3) (qR02_86 next) pR02_83

private noncomputable def vR02_80 : Nat :=
  fastBlock! R 23500 78 0 2 80 3 vR02_83

private theorem pR02_80 :
    Nodes.pack ((R.drop 80).take 3) 23500 78 0 2 vR02_83 = vR02_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_80 (next : Nodes.pack (R.drop 116) 23500 78 0 2 0 = vR02_116) : Nodes.pack (R.drop 80) 23500 78 0 2 0 = vR02_80 :=
  Nodes.suffix (start := 80) (count := 3) (qR02_83 next) pR02_80

private theorem pR02_77 :
    Nodes.pack ((R.drop 77).take 3) 23500 78 0 2 vR02_80 = vR02_77 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR02_77 (next : Nodes.pack (R.drop 116) 23500 78 0 2 0 = vR02_116) : Nodes.pack (R.drop 77) 23500 78 0 2 0 = vR02_77 :=
  Nodes.suffix (start := 77) (count := 3) (qR02_80 next) pR02_77

end Erdos699.Peaks.Eight.Ord0143.P232
