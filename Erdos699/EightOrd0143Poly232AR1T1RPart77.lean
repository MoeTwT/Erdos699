module

public import Erdos699.EightOrd0143Poly232AR1T1REdges

/-!
# Rows 77 through 115 for form A, table R, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR11_113 : Nat :=
  fastBlock! R 23500 76 1 1 113 3 vR11_116

private theorem pR11_113 :
    Nodes.pack ((R.drop 113).take 3) 23500 76 1 1 vR11_116 = vR11_113 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_113 (next : Nodes.pack (R.drop 116) 23500 76 1 1 0 = vR11_116) : Nodes.pack (R.drop 113) 23500 76 1 1 0 = vR11_113 :=
  Nodes.suffix (start := 113) (count := 3) next pR11_113

private noncomputable def vR11_110 : Nat :=
  fastBlock! R 23500 76 1 1 110 3 vR11_113

private theorem pR11_110 :
    Nodes.pack ((R.drop 110).take 3) 23500 76 1 1 vR11_113 = vR11_110 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_110 (next : Nodes.pack (R.drop 116) 23500 76 1 1 0 = vR11_116) : Nodes.pack (R.drop 110) 23500 76 1 1 0 = vR11_110 :=
  Nodes.suffix (start := 110) (count := 3) (qR11_113 next) pR11_110

private noncomputable def vR11_107 : Nat :=
  fastBlock! R 23500 76 1 1 107 3 vR11_110

private theorem pR11_107 :
    Nodes.pack ((R.drop 107).take 3) 23500 76 1 1 vR11_110 = vR11_107 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_107 (next : Nodes.pack (R.drop 116) 23500 76 1 1 0 = vR11_116) : Nodes.pack (R.drop 107) 23500 76 1 1 0 = vR11_107 :=
  Nodes.suffix (start := 107) (count := 3) (qR11_110 next) pR11_107

private noncomputable def vR11_104 : Nat :=
  fastBlock! R 23500 76 1 1 104 3 vR11_107

private theorem pR11_104 :
    Nodes.pack ((R.drop 104).take 3) 23500 76 1 1 vR11_107 = vR11_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_104 (next : Nodes.pack (R.drop 116) 23500 76 1 1 0 = vR11_116) : Nodes.pack (R.drop 104) 23500 76 1 1 0 = vR11_104 :=
  Nodes.suffix (start := 104) (count := 3) (qR11_107 next) pR11_104

private noncomputable def vR11_101 : Nat :=
  fastBlock! R 23500 76 1 1 101 3 vR11_104

private theorem pR11_101 :
    Nodes.pack ((R.drop 101).take 3) 23500 76 1 1 vR11_104 = vR11_101 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_101 (next : Nodes.pack (R.drop 116) 23500 76 1 1 0 = vR11_116) : Nodes.pack (R.drop 101) 23500 76 1 1 0 = vR11_101 :=
  Nodes.suffix (start := 101) (count := 3) (qR11_104 next) pR11_101

private noncomputable def vR11_98 : Nat :=
  fastBlock! R 23500 76 1 1 98 3 vR11_101

private theorem pR11_98 :
    Nodes.pack ((R.drop 98).take 3) 23500 76 1 1 vR11_101 = vR11_98 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_98 (next : Nodes.pack (R.drop 116) 23500 76 1 1 0 = vR11_116) : Nodes.pack (R.drop 98) 23500 76 1 1 0 = vR11_98 :=
  Nodes.suffix (start := 98) (count := 3) (qR11_101 next) pR11_98

private noncomputable def vR11_95 : Nat :=
  fastBlock! R 23500 76 1 1 95 3 vR11_98

private theorem pR11_95 :
    Nodes.pack ((R.drop 95).take 3) 23500 76 1 1 vR11_98 = vR11_95 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_95 (next : Nodes.pack (R.drop 116) 23500 76 1 1 0 = vR11_116) : Nodes.pack (R.drop 95) 23500 76 1 1 0 = vR11_95 :=
  Nodes.suffix (start := 95) (count := 3) (qR11_98 next) pR11_95

private noncomputable def vR11_92 : Nat :=
  fastBlock! R 23500 76 1 1 92 3 vR11_95

private theorem pR11_92 :
    Nodes.pack ((R.drop 92).take 3) 23500 76 1 1 vR11_95 = vR11_92 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_92 (next : Nodes.pack (R.drop 116) 23500 76 1 1 0 = vR11_116) : Nodes.pack (R.drop 92) 23500 76 1 1 0 = vR11_92 :=
  Nodes.suffix (start := 92) (count := 3) (qR11_95 next) pR11_92

private noncomputable def vR11_89 : Nat :=
  fastBlock! R 23500 76 1 1 89 3 vR11_92

private theorem pR11_89 :
    Nodes.pack ((R.drop 89).take 3) 23500 76 1 1 vR11_92 = vR11_89 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_89 (next : Nodes.pack (R.drop 116) 23500 76 1 1 0 = vR11_116) : Nodes.pack (R.drop 89) 23500 76 1 1 0 = vR11_89 :=
  Nodes.suffix (start := 89) (count := 3) (qR11_92 next) pR11_89

private noncomputable def vR11_86 : Nat :=
  fastBlock! R 23500 76 1 1 86 3 vR11_89

private theorem pR11_86 :
    Nodes.pack ((R.drop 86).take 3) 23500 76 1 1 vR11_89 = vR11_86 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_86 (next : Nodes.pack (R.drop 116) 23500 76 1 1 0 = vR11_116) : Nodes.pack (R.drop 86) 23500 76 1 1 0 = vR11_86 :=
  Nodes.suffix (start := 86) (count := 3) (qR11_89 next) pR11_86

private noncomputable def vR11_83 : Nat :=
  fastBlock! R 23500 76 1 1 83 3 vR11_86

private theorem pR11_83 :
    Nodes.pack ((R.drop 83).take 3) 23500 76 1 1 vR11_86 = vR11_83 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_83 (next : Nodes.pack (R.drop 116) 23500 76 1 1 0 = vR11_116) : Nodes.pack (R.drop 83) 23500 76 1 1 0 = vR11_83 :=
  Nodes.suffix (start := 83) (count := 3) (qR11_86 next) pR11_83

private noncomputable def vR11_80 : Nat :=
  fastBlock! R 23500 76 1 1 80 3 vR11_83

private theorem pR11_80 :
    Nodes.pack ((R.drop 80).take 3) 23500 76 1 1 vR11_83 = vR11_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_80 (next : Nodes.pack (R.drop 116) 23500 76 1 1 0 = vR11_116) : Nodes.pack (R.drop 80) 23500 76 1 1 0 = vR11_80 :=
  Nodes.suffix (start := 80) (count := 3) (qR11_83 next) pR11_80

private theorem pR11_77 :
    Nodes.pack ((R.drop 77).take 3) 23500 76 1 1 vR11_80 = vR11_77 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR11_77 (next : Nodes.pack (R.drop 116) 23500 76 1 1 0 = vR11_116) : Nodes.pack (R.drop 77) 23500 76 1 1 0 = vR11_77 :=
  Nodes.suffix (start := 77) (count := 3) (qR11_80 next) pR11_77

end Erdos699.Peaks.Eight.Ord0143.P232
