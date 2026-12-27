module

public import Erdos699.EightOrd0143Poly232AR3T4LEdges

/-!
# Rows 58 through 115 for form A, table L, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL34_114 : Nat :=
  fastBlock! L 23500 58 3 4 114 2 vL34_116

private theorem pL34_114 :
    Nodes.pack ((L.drop 114).take 2) 23500 58 3 4 vL34_116 = vL34_114 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_114 (next : Nodes.pack (L.drop 116) 23500 58 3 4 0 = vL34_116) : Nodes.pack (L.drop 114) 23500 58 3 4 0 = vL34_114 :=
  Nodes.suffix (start := 114) (count := 2) next pL34_114

private noncomputable def vL34_110 : Nat :=
  fastBlock! L 23500 58 3 4 110 4 vL34_114

private theorem pL34_110 :
    Nodes.pack ((L.drop 110).take 4) 23500 58 3 4 vL34_114 = vL34_110 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_110 (next : Nodes.pack (L.drop 116) 23500 58 3 4 0 = vL34_116) : Nodes.pack (L.drop 110) 23500 58 3 4 0 = vL34_110 :=
  Nodes.suffix (start := 110) (count := 4) (qL34_114 next) pL34_110

private noncomputable def vL34_106 : Nat :=
  fastBlock! L 23500 58 3 4 106 4 vL34_110

private theorem pL34_106 :
    Nodes.pack ((L.drop 106).take 4) 23500 58 3 4 vL34_110 = vL34_106 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_106 (next : Nodes.pack (L.drop 116) 23500 58 3 4 0 = vL34_116) : Nodes.pack (L.drop 106) 23500 58 3 4 0 = vL34_106 :=
  Nodes.suffix (start := 106) (count := 4) (qL34_110 next) pL34_106

private noncomputable def vL34_102 : Nat :=
  fastBlock! L 23500 58 3 4 102 4 vL34_106

private theorem pL34_102 :
    Nodes.pack ((L.drop 102).take 4) 23500 58 3 4 vL34_106 = vL34_102 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_102 (next : Nodes.pack (L.drop 116) 23500 58 3 4 0 = vL34_116) : Nodes.pack (L.drop 102) 23500 58 3 4 0 = vL34_102 :=
  Nodes.suffix (start := 102) (count := 4) (qL34_106 next) pL34_102

private noncomputable def vL34_98 : Nat :=
  fastBlock! L 23500 58 3 4 98 4 vL34_102

private theorem pL34_98 :
    Nodes.pack ((L.drop 98).take 4) 23500 58 3 4 vL34_102 = vL34_98 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_98 (next : Nodes.pack (L.drop 116) 23500 58 3 4 0 = vL34_116) : Nodes.pack (L.drop 98) 23500 58 3 4 0 = vL34_98 :=
  Nodes.suffix (start := 98) (count := 4) (qL34_102 next) pL34_98

private noncomputable def vL34_94 : Nat :=
  fastBlock! L 23500 58 3 4 94 4 vL34_98

private theorem pL34_94 :
    Nodes.pack ((L.drop 94).take 4) 23500 58 3 4 vL34_98 = vL34_94 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_94 (next : Nodes.pack (L.drop 116) 23500 58 3 4 0 = vL34_116) : Nodes.pack (L.drop 94) 23500 58 3 4 0 = vL34_94 :=
  Nodes.suffix (start := 94) (count := 4) (qL34_98 next) pL34_94

private noncomputable def vL34_90 : Nat :=
  fastBlock! L 23500 58 3 4 90 4 vL34_94

private theorem pL34_90 :
    Nodes.pack ((L.drop 90).take 4) 23500 58 3 4 vL34_94 = vL34_90 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_90 (next : Nodes.pack (L.drop 116) 23500 58 3 4 0 = vL34_116) : Nodes.pack (L.drop 90) 23500 58 3 4 0 = vL34_90 :=
  Nodes.suffix (start := 90) (count := 4) (qL34_94 next) pL34_90

private noncomputable def vL34_86 : Nat :=
  fastBlock! L 23500 58 3 4 86 4 vL34_90

private theorem pL34_86 :
    Nodes.pack ((L.drop 86).take 4) 23500 58 3 4 vL34_90 = vL34_86 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_86 (next : Nodes.pack (L.drop 116) 23500 58 3 4 0 = vL34_116) : Nodes.pack (L.drop 86) 23500 58 3 4 0 = vL34_86 :=
  Nodes.suffix (start := 86) (count := 4) (qL34_90 next) pL34_86

private noncomputable def vL34_82 : Nat :=
  fastBlock! L 23500 58 3 4 82 4 vL34_86

private theorem pL34_82 :
    Nodes.pack ((L.drop 82).take 4) 23500 58 3 4 vL34_86 = vL34_82 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_82 (next : Nodes.pack (L.drop 116) 23500 58 3 4 0 = vL34_116) : Nodes.pack (L.drop 82) 23500 58 3 4 0 = vL34_82 :=
  Nodes.suffix (start := 82) (count := 4) (qL34_86 next) pL34_82

private noncomputable def vL34_78 : Nat :=
  fastBlock! L 23500 58 3 4 78 4 vL34_82

private theorem pL34_78 :
    Nodes.pack ((L.drop 78).take 4) 23500 58 3 4 vL34_82 = vL34_78 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_78 (next : Nodes.pack (L.drop 116) 23500 58 3 4 0 = vL34_116) : Nodes.pack (L.drop 78) 23500 58 3 4 0 = vL34_78 :=
  Nodes.suffix (start := 78) (count := 4) (qL34_82 next) pL34_78

private noncomputable def vL34_74 : Nat :=
  fastBlock! L 23500 58 3 4 74 4 vL34_78

private theorem pL34_74 :
    Nodes.pack ((L.drop 74).take 4) 23500 58 3 4 vL34_78 = vL34_74 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_74 (next : Nodes.pack (L.drop 116) 23500 58 3 4 0 = vL34_116) : Nodes.pack (L.drop 74) 23500 58 3 4 0 = vL34_74 :=
  Nodes.suffix (start := 74) (count := 4) (qL34_78 next) pL34_74

private noncomputable def vL34_70 : Nat :=
  fastBlock! L 23500 58 3 4 70 4 vL34_74

private theorem pL34_70 :
    Nodes.pack ((L.drop 70).take 4) 23500 58 3 4 vL34_74 = vL34_70 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_70 (next : Nodes.pack (L.drop 116) 23500 58 3 4 0 = vL34_116) : Nodes.pack (L.drop 70) 23500 58 3 4 0 = vL34_70 :=
  Nodes.suffix (start := 70) (count := 4) (qL34_74 next) pL34_70

private noncomputable def vL34_66 : Nat :=
  fastBlock! L 23500 58 3 4 66 4 vL34_70

private theorem pL34_66 :
    Nodes.pack ((L.drop 66).take 4) 23500 58 3 4 vL34_70 = vL34_66 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_66 (next : Nodes.pack (L.drop 116) 23500 58 3 4 0 = vL34_116) : Nodes.pack (L.drop 66) 23500 58 3 4 0 = vL34_66 :=
  Nodes.suffix (start := 66) (count := 4) (qL34_70 next) pL34_66

private noncomputable def vL34_62 : Nat :=
  fastBlock! L 23500 58 3 4 62 4 vL34_66

private theorem pL34_62 :
    Nodes.pack ((L.drop 62).take 4) 23500 58 3 4 vL34_66 = vL34_62 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_62 (next : Nodes.pack (L.drop 116) 23500 58 3 4 0 = vL34_116) : Nodes.pack (L.drop 62) 23500 58 3 4 0 = vL34_62 :=
  Nodes.suffix (start := 62) (count := 4) (qL34_66 next) pL34_62

private theorem pL34_58 :
    Nodes.pack ((L.drop 58).take 4) 23500 58 3 4 vL34_62 = vL34_58 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL34_58 (next : Nodes.pack (L.drop 116) 23500 58 3 4 0 = vL34_116) : Nodes.pack (L.drop 58) 23500 58 3 4 0 = vL34_58 :=
  Nodes.suffix (start := 58) (count := 4) (qL34_62 next) pL34_58

end Erdos699.Peaks.Eight.Ord0143.P232
