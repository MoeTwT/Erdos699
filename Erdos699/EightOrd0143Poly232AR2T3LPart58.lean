module

public import Erdos699.EightOrd0143Poly232AR2T3LEdges

/-!
# Rows 58 through 115 for form A, table L, point (2, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL23_114 : Nat :=
  fastBlock! L 23500 52 2 3 114 2 vL23_116

private theorem pL23_114 :
    Nodes.pack ((L.drop 114).take 2) 23500 52 2 3 vL23_116 = vL23_114 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_114 (next : Nodes.pack (L.drop 116) 23500 52 2 3 0 = vL23_116) : Nodes.pack (L.drop 114) 23500 52 2 3 0 = vL23_114 :=
  Nodes.suffix (start := 114) (count := 2) next pL23_114

private noncomputable def vL23_110 : Nat :=
  fastBlock! L 23500 52 2 3 110 4 vL23_114

private theorem pL23_110 :
    Nodes.pack ((L.drop 110).take 4) 23500 52 2 3 vL23_114 = vL23_110 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_110 (next : Nodes.pack (L.drop 116) 23500 52 2 3 0 = vL23_116) : Nodes.pack (L.drop 110) 23500 52 2 3 0 = vL23_110 :=
  Nodes.suffix (start := 110) (count := 4) (qL23_114 next) pL23_110

private noncomputable def vL23_106 : Nat :=
  fastBlock! L 23500 52 2 3 106 4 vL23_110

private theorem pL23_106 :
    Nodes.pack ((L.drop 106).take 4) 23500 52 2 3 vL23_110 = vL23_106 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_106 (next : Nodes.pack (L.drop 116) 23500 52 2 3 0 = vL23_116) : Nodes.pack (L.drop 106) 23500 52 2 3 0 = vL23_106 :=
  Nodes.suffix (start := 106) (count := 4) (qL23_110 next) pL23_106

private noncomputable def vL23_102 : Nat :=
  fastBlock! L 23500 52 2 3 102 4 vL23_106

private theorem pL23_102 :
    Nodes.pack ((L.drop 102).take 4) 23500 52 2 3 vL23_106 = vL23_102 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_102 (next : Nodes.pack (L.drop 116) 23500 52 2 3 0 = vL23_116) : Nodes.pack (L.drop 102) 23500 52 2 3 0 = vL23_102 :=
  Nodes.suffix (start := 102) (count := 4) (qL23_106 next) pL23_102

private noncomputable def vL23_98 : Nat :=
  fastBlock! L 23500 52 2 3 98 4 vL23_102

private theorem pL23_98 :
    Nodes.pack ((L.drop 98).take 4) 23500 52 2 3 vL23_102 = vL23_98 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_98 (next : Nodes.pack (L.drop 116) 23500 52 2 3 0 = vL23_116) : Nodes.pack (L.drop 98) 23500 52 2 3 0 = vL23_98 :=
  Nodes.suffix (start := 98) (count := 4) (qL23_102 next) pL23_98

private noncomputable def vL23_94 : Nat :=
  fastBlock! L 23500 52 2 3 94 4 vL23_98

private theorem pL23_94 :
    Nodes.pack ((L.drop 94).take 4) 23500 52 2 3 vL23_98 = vL23_94 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_94 (next : Nodes.pack (L.drop 116) 23500 52 2 3 0 = vL23_116) : Nodes.pack (L.drop 94) 23500 52 2 3 0 = vL23_94 :=
  Nodes.suffix (start := 94) (count := 4) (qL23_98 next) pL23_94

private noncomputable def vL23_90 : Nat :=
  fastBlock! L 23500 52 2 3 90 4 vL23_94

private theorem pL23_90 :
    Nodes.pack ((L.drop 90).take 4) 23500 52 2 3 vL23_94 = vL23_90 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_90 (next : Nodes.pack (L.drop 116) 23500 52 2 3 0 = vL23_116) : Nodes.pack (L.drop 90) 23500 52 2 3 0 = vL23_90 :=
  Nodes.suffix (start := 90) (count := 4) (qL23_94 next) pL23_90

private noncomputable def vL23_86 : Nat :=
  fastBlock! L 23500 52 2 3 86 4 vL23_90

private theorem pL23_86 :
    Nodes.pack ((L.drop 86).take 4) 23500 52 2 3 vL23_90 = vL23_86 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_86 (next : Nodes.pack (L.drop 116) 23500 52 2 3 0 = vL23_116) : Nodes.pack (L.drop 86) 23500 52 2 3 0 = vL23_86 :=
  Nodes.suffix (start := 86) (count := 4) (qL23_90 next) pL23_86

private noncomputable def vL23_82 : Nat :=
  fastBlock! L 23500 52 2 3 82 4 vL23_86

private theorem pL23_82 :
    Nodes.pack ((L.drop 82).take 4) 23500 52 2 3 vL23_86 = vL23_82 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_82 (next : Nodes.pack (L.drop 116) 23500 52 2 3 0 = vL23_116) : Nodes.pack (L.drop 82) 23500 52 2 3 0 = vL23_82 :=
  Nodes.suffix (start := 82) (count := 4) (qL23_86 next) pL23_82

private noncomputable def vL23_78 : Nat :=
  fastBlock! L 23500 52 2 3 78 4 vL23_82

private theorem pL23_78 :
    Nodes.pack ((L.drop 78).take 4) 23500 52 2 3 vL23_82 = vL23_78 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_78 (next : Nodes.pack (L.drop 116) 23500 52 2 3 0 = vL23_116) : Nodes.pack (L.drop 78) 23500 52 2 3 0 = vL23_78 :=
  Nodes.suffix (start := 78) (count := 4) (qL23_82 next) pL23_78

private noncomputable def vL23_74 : Nat :=
  fastBlock! L 23500 52 2 3 74 4 vL23_78

private theorem pL23_74 :
    Nodes.pack ((L.drop 74).take 4) 23500 52 2 3 vL23_78 = vL23_74 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_74 (next : Nodes.pack (L.drop 116) 23500 52 2 3 0 = vL23_116) : Nodes.pack (L.drop 74) 23500 52 2 3 0 = vL23_74 :=
  Nodes.suffix (start := 74) (count := 4) (qL23_78 next) pL23_74

private noncomputable def vL23_70 : Nat :=
  fastBlock! L 23500 52 2 3 70 4 vL23_74

private theorem pL23_70 :
    Nodes.pack ((L.drop 70).take 4) 23500 52 2 3 vL23_74 = vL23_70 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_70 (next : Nodes.pack (L.drop 116) 23500 52 2 3 0 = vL23_116) : Nodes.pack (L.drop 70) 23500 52 2 3 0 = vL23_70 :=
  Nodes.suffix (start := 70) (count := 4) (qL23_74 next) pL23_70

private noncomputable def vL23_66 : Nat :=
  fastBlock! L 23500 52 2 3 66 4 vL23_70

private theorem pL23_66 :
    Nodes.pack ((L.drop 66).take 4) 23500 52 2 3 vL23_70 = vL23_66 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_66 (next : Nodes.pack (L.drop 116) 23500 52 2 3 0 = vL23_116) : Nodes.pack (L.drop 66) 23500 52 2 3 0 = vL23_66 :=
  Nodes.suffix (start := 66) (count := 4) (qL23_70 next) pL23_66

private noncomputable def vL23_62 : Nat :=
  fastBlock! L 23500 52 2 3 62 4 vL23_66

private theorem pL23_62 :
    Nodes.pack ((L.drop 62).take 4) 23500 52 2 3 vL23_66 = vL23_62 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_62 (next : Nodes.pack (L.drop 116) 23500 52 2 3 0 = vL23_116) : Nodes.pack (L.drop 62) 23500 52 2 3 0 = vL23_62 :=
  Nodes.suffix (start := 62) (count := 4) (qL23_66 next) pL23_62

private theorem pL23_58 :
    Nodes.pack ((L.drop 58).take 4) 23500 52 2 3 vL23_62 = vL23_58 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL23_58 (next : Nodes.pack (L.drop 116) 23500 52 2 3 0 = vL23_116) : Nodes.pack (L.drop 58) 23500 52 2 3 0 = vL23_58 :=
  Nodes.suffix (start := 58) (count := 4) (qL23_62 next) pL23_58

end Erdos699.Peaks.Eight.Ord0143.P232
