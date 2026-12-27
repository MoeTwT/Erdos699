module

public import Erdos699.EightOrd0143Poly232AR2T3REdges

/-!
# Rows 58 through 115 for form A, table R, point (2, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR23_114 : Nat :=
  fastBlock! R 23500 52 2 3 114 2 vR23_116

private theorem pR23_114 :
    Nodes.pack ((R.drop 114).take 2) 23500 52 2 3 vR23_116 = vR23_114 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_114 (next : Nodes.pack (R.drop 116) 23500 52 2 3 0 = vR23_116) : Nodes.pack (R.drop 114) 23500 52 2 3 0 = vR23_114 :=
  Nodes.suffix (start := 114) (count := 2) next pR23_114

private noncomputable def vR23_110 : Nat :=
  fastBlock! R 23500 52 2 3 110 4 vR23_114

private theorem pR23_110 :
    Nodes.pack ((R.drop 110).take 4) 23500 52 2 3 vR23_114 = vR23_110 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_110 (next : Nodes.pack (R.drop 116) 23500 52 2 3 0 = vR23_116) : Nodes.pack (R.drop 110) 23500 52 2 3 0 = vR23_110 :=
  Nodes.suffix (start := 110) (count := 4) (qR23_114 next) pR23_110

private noncomputable def vR23_106 : Nat :=
  fastBlock! R 23500 52 2 3 106 4 vR23_110

private theorem pR23_106 :
    Nodes.pack ((R.drop 106).take 4) 23500 52 2 3 vR23_110 = vR23_106 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_106 (next : Nodes.pack (R.drop 116) 23500 52 2 3 0 = vR23_116) : Nodes.pack (R.drop 106) 23500 52 2 3 0 = vR23_106 :=
  Nodes.suffix (start := 106) (count := 4) (qR23_110 next) pR23_106

private noncomputable def vR23_102 : Nat :=
  fastBlock! R 23500 52 2 3 102 4 vR23_106

private theorem pR23_102 :
    Nodes.pack ((R.drop 102).take 4) 23500 52 2 3 vR23_106 = vR23_102 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_102 (next : Nodes.pack (R.drop 116) 23500 52 2 3 0 = vR23_116) : Nodes.pack (R.drop 102) 23500 52 2 3 0 = vR23_102 :=
  Nodes.suffix (start := 102) (count := 4) (qR23_106 next) pR23_102

private noncomputable def vR23_98 : Nat :=
  fastBlock! R 23500 52 2 3 98 4 vR23_102

private theorem pR23_98 :
    Nodes.pack ((R.drop 98).take 4) 23500 52 2 3 vR23_102 = vR23_98 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_98 (next : Nodes.pack (R.drop 116) 23500 52 2 3 0 = vR23_116) : Nodes.pack (R.drop 98) 23500 52 2 3 0 = vR23_98 :=
  Nodes.suffix (start := 98) (count := 4) (qR23_102 next) pR23_98

private noncomputable def vR23_94 : Nat :=
  fastBlock! R 23500 52 2 3 94 4 vR23_98

private theorem pR23_94 :
    Nodes.pack ((R.drop 94).take 4) 23500 52 2 3 vR23_98 = vR23_94 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_94 (next : Nodes.pack (R.drop 116) 23500 52 2 3 0 = vR23_116) : Nodes.pack (R.drop 94) 23500 52 2 3 0 = vR23_94 :=
  Nodes.suffix (start := 94) (count := 4) (qR23_98 next) pR23_94

private noncomputable def vR23_90 : Nat :=
  fastBlock! R 23500 52 2 3 90 4 vR23_94

private theorem pR23_90 :
    Nodes.pack ((R.drop 90).take 4) 23500 52 2 3 vR23_94 = vR23_90 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_90 (next : Nodes.pack (R.drop 116) 23500 52 2 3 0 = vR23_116) : Nodes.pack (R.drop 90) 23500 52 2 3 0 = vR23_90 :=
  Nodes.suffix (start := 90) (count := 4) (qR23_94 next) pR23_90

private noncomputable def vR23_86 : Nat :=
  fastBlock! R 23500 52 2 3 86 4 vR23_90

private theorem pR23_86 :
    Nodes.pack ((R.drop 86).take 4) 23500 52 2 3 vR23_90 = vR23_86 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_86 (next : Nodes.pack (R.drop 116) 23500 52 2 3 0 = vR23_116) : Nodes.pack (R.drop 86) 23500 52 2 3 0 = vR23_86 :=
  Nodes.suffix (start := 86) (count := 4) (qR23_90 next) pR23_86

private noncomputable def vR23_82 : Nat :=
  fastBlock! R 23500 52 2 3 82 4 vR23_86

private theorem pR23_82 :
    Nodes.pack ((R.drop 82).take 4) 23500 52 2 3 vR23_86 = vR23_82 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_82 (next : Nodes.pack (R.drop 116) 23500 52 2 3 0 = vR23_116) : Nodes.pack (R.drop 82) 23500 52 2 3 0 = vR23_82 :=
  Nodes.suffix (start := 82) (count := 4) (qR23_86 next) pR23_82

private noncomputable def vR23_78 : Nat :=
  fastBlock! R 23500 52 2 3 78 4 vR23_82

private theorem pR23_78 :
    Nodes.pack ((R.drop 78).take 4) 23500 52 2 3 vR23_82 = vR23_78 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_78 (next : Nodes.pack (R.drop 116) 23500 52 2 3 0 = vR23_116) : Nodes.pack (R.drop 78) 23500 52 2 3 0 = vR23_78 :=
  Nodes.suffix (start := 78) (count := 4) (qR23_82 next) pR23_78

private noncomputable def vR23_74 : Nat :=
  fastBlock! R 23500 52 2 3 74 4 vR23_78

private theorem pR23_74 :
    Nodes.pack ((R.drop 74).take 4) 23500 52 2 3 vR23_78 = vR23_74 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_74 (next : Nodes.pack (R.drop 116) 23500 52 2 3 0 = vR23_116) : Nodes.pack (R.drop 74) 23500 52 2 3 0 = vR23_74 :=
  Nodes.suffix (start := 74) (count := 4) (qR23_78 next) pR23_74

private noncomputable def vR23_70 : Nat :=
  fastBlock! R 23500 52 2 3 70 4 vR23_74

private theorem pR23_70 :
    Nodes.pack ((R.drop 70).take 4) 23500 52 2 3 vR23_74 = vR23_70 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_70 (next : Nodes.pack (R.drop 116) 23500 52 2 3 0 = vR23_116) : Nodes.pack (R.drop 70) 23500 52 2 3 0 = vR23_70 :=
  Nodes.suffix (start := 70) (count := 4) (qR23_74 next) pR23_70

private noncomputable def vR23_66 : Nat :=
  fastBlock! R 23500 52 2 3 66 4 vR23_70

private theorem pR23_66 :
    Nodes.pack ((R.drop 66).take 4) 23500 52 2 3 vR23_70 = vR23_66 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_66 (next : Nodes.pack (R.drop 116) 23500 52 2 3 0 = vR23_116) : Nodes.pack (R.drop 66) 23500 52 2 3 0 = vR23_66 :=
  Nodes.suffix (start := 66) (count := 4) (qR23_70 next) pR23_66

private noncomputable def vR23_62 : Nat :=
  fastBlock! R 23500 52 2 3 62 4 vR23_66

private theorem pR23_62 :
    Nodes.pack ((R.drop 62).take 4) 23500 52 2 3 vR23_66 = vR23_62 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_62 (next : Nodes.pack (R.drop 116) 23500 52 2 3 0 = vR23_116) : Nodes.pack (R.drop 62) 23500 52 2 3 0 = vR23_62 :=
  Nodes.suffix (start := 62) (count := 4) (qR23_66 next) pR23_62

private theorem pR23_58 :
    Nodes.pack ((R.drop 58).take 4) 23500 52 2 3 vR23_62 = vR23_58 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR23_58 (next : Nodes.pack (R.drop 116) 23500 52 2 3 0 = vR23_116) : Nodes.pack (R.drop 58) 23500 52 2 3 0 = vR23_58 :=
  Nodes.suffix (start := 58) (count := 4) (qR23_62 next) pR23_58

end Erdos699.Peaks.Eight.Ord0143.P232
