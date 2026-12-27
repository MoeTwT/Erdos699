module

public import Erdos699.EightOrd0143Poly232AR3T4REdges

/-!
# Rows 58 through 115 for form A, table R, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR34_114 : Nat :=
  fastBlock! R 23500 58 3 4 114 2 vR34_116

private theorem pR34_114 :
    Nodes.pack ((R.drop 114).take 2) 23500 58 3 4 vR34_116 = vR34_114 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_114 (next : Nodes.pack (R.drop 116) 23500 58 3 4 0 = vR34_116) : Nodes.pack (R.drop 114) 23500 58 3 4 0 = vR34_114 :=
  Nodes.suffix (start := 114) (count := 2) next pR34_114

private noncomputable def vR34_110 : Nat :=
  fastBlock! R 23500 58 3 4 110 4 vR34_114

private theorem pR34_110 :
    Nodes.pack ((R.drop 110).take 4) 23500 58 3 4 vR34_114 = vR34_110 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_110 (next : Nodes.pack (R.drop 116) 23500 58 3 4 0 = vR34_116) : Nodes.pack (R.drop 110) 23500 58 3 4 0 = vR34_110 :=
  Nodes.suffix (start := 110) (count := 4) (qR34_114 next) pR34_110

private noncomputable def vR34_106 : Nat :=
  fastBlock! R 23500 58 3 4 106 4 vR34_110

private theorem pR34_106 :
    Nodes.pack ((R.drop 106).take 4) 23500 58 3 4 vR34_110 = vR34_106 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_106 (next : Nodes.pack (R.drop 116) 23500 58 3 4 0 = vR34_116) : Nodes.pack (R.drop 106) 23500 58 3 4 0 = vR34_106 :=
  Nodes.suffix (start := 106) (count := 4) (qR34_110 next) pR34_106

private noncomputable def vR34_102 : Nat :=
  fastBlock! R 23500 58 3 4 102 4 vR34_106

private theorem pR34_102 :
    Nodes.pack ((R.drop 102).take 4) 23500 58 3 4 vR34_106 = vR34_102 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_102 (next : Nodes.pack (R.drop 116) 23500 58 3 4 0 = vR34_116) : Nodes.pack (R.drop 102) 23500 58 3 4 0 = vR34_102 :=
  Nodes.suffix (start := 102) (count := 4) (qR34_106 next) pR34_102

private noncomputable def vR34_98 : Nat :=
  fastBlock! R 23500 58 3 4 98 4 vR34_102

private theorem pR34_98 :
    Nodes.pack ((R.drop 98).take 4) 23500 58 3 4 vR34_102 = vR34_98 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_98 (next : Nodes.pack (R.drop 116) 23500 58 3 4 0 = vR34_116) : Nodes.pack (R.drop 98) 23500 58 3 4 0 = vR34_98 :=
  Nodes.suffix (start := 98) (count := 4) (qR34_102 next) pR34_98

private noncomputable def vR34_94 : Nat :=
  fastBlock! R 23500 58 3 4 94 4 vR34_98

private theorem pR34_94 :
    Nodes.pack ((R.drop 94).take 4) 23500 58 3 4 vR34_98 = vR34_94 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_94 (next : Nodes.pack (R.drop 116) 23500 58 3 4 0 = vR34_116) : Nodes.pack (R.drop 94) 23500 58 3 4 0 = vR34_94 :=
  Nodes.suffix (start := 94) (count := 4) (qR34_98 next) pR34_94

private noncomputable def vR34_90 : Nat :=
  fastBlock! R 23500 58 3 4 90 4 vR34_94

private theorem pR34_90 :
    Nodes.pack ((R.drop 90).take 4) 23500 58 3 4 vR34_94 = vR34_90 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_90 (next : Nodes.pack (R.drop 116) 23500 58 3 4 0 = vR34_116) : Nodes.pack (R.drop 90) 23500 58 3 4 0 = vR34_90 :=
  Nodes.suffix (start := 90) (count := 4) (qR34_94 next) pR34_90

private noncomputable def vR34_86 : Nat :=
  fastBlock! R 23500 58 3 4 86 4 vR34_90

private theorem pR34_86 :
    Nodes.pack ((R.drop 86).take 4) 23500 58 3 4 vR34_90 = vR34_86 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_86 (next : Nodes.pack (R.drop 116) 23500 58 3 4 0 = vR34_116) : Nodes.pack (R.drop 86) 23500 58 3 4 0 = vR34_86 :=
  Nodes.suffix (start := 86) (count := 4) (qR34_90 next) pR34_86

private noncomputable def vR34_82 : Nat :=
  fastBlock! R 23500 58 3 4 82 4 vR34_86

private theorem pR34_82 :
    Nodes.pack ((R.drop 82).take 4) 23500 58 3 4 vR34_86 = vR34_82 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_82 (next : Nodes.pack (R.drop 116) 23500 58 3 4 0 = vR34_116) : Nodes.pack (R.drop 82) 23500 58 3 4 0 = vR34_82 :=
  Nodes.suffix (start := 82) (count := 4) (qR34_86 next) pR34_82

private noncomputable def vR34_78 : Nat :=
  fastBlock! R 23500 58 3 4 78 4 vR34_82

private theorem pR34_78 :
    Nodes.pack ((R.drop 78).take 4) 23500 58 3 4 vR34_82 = vR34_78 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_78 (next : Nodes.pack (R.drop 116) 23500 58 3 4 0 = vR34_116) : Nodes.pack (R.drop 78) 23500 58 3 4 0 = vR34_78 :=
  Nodes.suffix (start := 78) (count := 4) (qR34_82 next) pR34_78

private noncomputable def vR34_74 : Nat :=
  fastBlock! R 23500 58 3 4 74 4 vR34_78

private theorem pR34_74 :
    Nodes.pack ((R.drop 74).take 4) 23500 58 3 4 vR34_78 = vR34_74 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_74 (next : Nodes.pack (R.drop 116) 23500 58 3 4 0 = vR34_116) : Nodes.pack (R.drop 74) 23500 58 3 4 0 = vR34_74 :=
  Nodes.suffix (start := 74) (count := 4) (qR34_78 next) pR34_74

private noncomputable def vR34_70 : Nat :=
  fastBlock! R 23500 58 3 4 70 4 vR34_74

private theorem pR34_70 :
    Nodes.pack ((R.drop 70).take 4) 23500 58 3 4 vR34_74 = vR34_70 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_70 (next : Nodes.pack (R.drop 116) 23500 58 3 4 0 = vR34_116) : Nodes.pack (R.drop 70) 23500 58 3 4 0 = vR34_70 :=
  Nodes.suffix (start := 70) (count := 4) (qR34_74 next) pR34_70

private noncomputable def vR34_66 : Nat :=
  fastBlock! R 23500 58 3 4 66 4 vR34_70

private theorem pR34_66 :
    Nodes.pack ((R.drop 66).take 4) 23500 58 3 4 vR34_70 = vR34_66 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_66 (next : Nodes.pack (R.drop 116) 23500 58 3 4 0 = vR34_116) : Nodes.pack (R.drop 66) 23500 58 3 4 0 = vR34_66 :=
  Nodes.suffix (start := 66) (count := 4) (qR34_70 next) pR34_66

private noncomputable def vR34_62 : Nat :=
  fastBlock! R 23500 58 3 4 62 4 vR34_66

private theorem pR34_62 :
    Nodes.pack ((R.drop 62).take 4) 23500 58 3 4 vR34_66 = vR34_62 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_62 (next : Nodes.pack (R.drop 116) 23500 58 3 4 0 = vR34_116) : Nodes.pack (R.drop 62) 23500 58 3 4 0 = vR34_62 :=
  Nodes.suffix (start := 62) (count := 4) (qR34_66 next) pR34_62

private theorem pR34_58 :
    Nodes.pack ((R.drop 58).take 4) 23500 58 3 4 vR34_62 = vR34_58 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR34_58 (next : Nodes.pack (R.drop 116) 23500 58 3 4 0 = vR34_116) : Nodes.pack (R.drop 58) 23500 58 3 4 0 = vR34_58 :=
  Nodes.suffix (start := 58) (count := 4) (qR34_62 next) pR34_58

end Erdos699.Peaks.Eight.Ord0143.P232
