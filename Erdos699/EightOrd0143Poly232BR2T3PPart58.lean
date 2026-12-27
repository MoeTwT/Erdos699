module

public import Erdos699.EightOrd0143Poly232BR2T3PEdges

/-!
# Rows 58 through 115 for form B, table P, point (2, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP23_114 : Nat :=
  fastBlock! P 23500 52 2 3 114 2 vP23_116

private theorem pP23_114 :
    Nodes.pack ((P.drop 114).take 2) 23500 52 2 3 vP23_116 = vP23_114 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_114 (next : Nodes.pack (P.drop 116) 23500 52 2 3 0 = vP23_116) : Nodes.pack (P.drop 114) 23500 52 2 3 0 = vP23_114 :=
  Nodes.suffix (start := 114) (count := 2) next pP23_114

private noncomputable def vP23_110 : Nat :=
  fastBlock! P 23500 52 2 3 110 4 vP23_114

private theorem pP23_110 :
    Nodes.pack ((P.drop 110).take 4) 23500 52 2 3 vP23_114 = vP23_110 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_110 (next : Nodes.pack (P.drop 116) 23500 52 2 3 0 = vP23_116) : Nodes.pack (P.drop 110) 23500 52 2 3 0 = vP23_110 :=
  Nodes.suffix (start := 110) (count := 4) (qP23_114 next) pP23_110

private noncomputable def vP23_106 : Nat :=
  fastBlock! P 23500 52 2 3 106 4 vP23_110

private theorem pP23_106 :
    Nodes.pack ((P.drop 106).take 4) 23500 52 2 3 vP23_110 = vP23_106 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_106 (next : Nodes.pack (P.drop 116) 23500 52 2 3 0 = vP23_116) : Nodes.pack (P.drop 106) 23500 52 2 3 0 = vP23_106 :=
  Nodes.suffix (start := 106) (count := 4) (qP23_110 next) pP23_106

private noncomputable def vP23_102 : Nat :=
  fastBlock! P 23500 52 2 3 102 4 vP23_106

private theorem pP23_102 :
    Nodes.pack ((P.drop 102).take 4) 23500 52 2 3 vP23_106 = vP23_102 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_102 (next : Nodes.pack (P.drop 116) 23500 52 2 3 0 = vP23_116) : Nodes.pack (P.drop 102) 23500 52 2 3 0 = vP23_102 :=
  Nodes.suffix (start := 102) (count := 4) (qP23_106 next) pP23_102

private noncomputable def vP23_98 : Nat :=
  fastBlock! P 23500 52 2 3 98 4 vP23_102

private theorem pP23_98 :
    Nodes.pack ((P.drop 98).take 4) 23500 52 2 3 vP23_102 = vP23_98 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_98 (next : Nodes.pack (P.drop 116) 23500 52 2 3 0 = vP23_116) : Nodes.pack (P.drop 98) 23500 52 2 3 0 = vP23_98 :=
  Nodes.suffix (start := 98) (count := 4) (qP23_102 next) pP23_98

private noncomputable def vP23_94 : Nat :=
  fastBlock! P 23500 52 2 3 94 4 vP23_98

private theorem pP23_94 :
    Nodes.pack ((P.drop 94).take 4) 23500 52 2 3 vP23_98 = vP23_94 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_94 (next : Nodes.pack (P.drop 116) 23500 52 2 3 0 = vP23_116) : Nodes.pack (P.drop 94) 23500 52 2 3 0 = vP23_94 :=
  Nodes.suffix (start := 94) (count := 4) (qP23_98 next) pP23_94

private noncomputable def vP23_90 : Nat :=
  fastBlock! P 23500 52 2 3 90 4 vP23_94

private theorem pP23_90 :
    Nodes.pack ((P.drop 90).take 4) 23500 52 2 3 vP23_94 = vP23_90 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_90 (next : Nodes.pack (P.drop 116) 23500 52 2 3 0 = vP23_116) : Nodes.pack (P.drop 90) 23500 52 2 3 0 = vP23_90 :=
  Nodes.suffix (start := 90) (count := 4) (qP23_94 next) pP23_90

private noncomputable def vP23_86 : Nat :=
  fastBlock! P 23500 52 2 3 86 4 vP23_90

private theorem pP23_86 :
    Nodes.pack ((P.drop 86).take 4) 23500 52 2 3 vP23_90 = vP23_86 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_86 (next : Nodes.pack (P.drop 116) 23500 52 2 3 0 = vP23_116) : Nodes.pack (P.drop 86) 23500 52 2 3 0 = vP23_86 :=
  Nodes.suffix (start := 86) (count := 4) (qP23_90 next) pP23_86

private noncomputable def vP23_82 : Nat :=
  fastBlock! P 23500 52 2 3 82 4 vP23_86

private theorem pP23_82 :
    Nodes.pack ((P.drop 82).take 4) 23500 52 2 3 vP23_86 = vP23_82 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_82 (next : Nodes.pack (P.drop 116) 23500 52 2 3 0 = vP23_116) : Nodes.pack (P.drop 82) 23500 52 2 3 0 = vP23_82 :=
  Nodes.suffix (start := 82) (count := 4) (qP23_86 next) pP23_82

private noncomputable def vP23_78 : Nat :=
  fastBlock! P 23500 52 2 3 78 4 vP23_82

private theorem pP23_78 :
    Nodes.pack ((P.drop 78).take 4) 23500 52 2 3 vP23_82 = vP23_78 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_78 (next : Nodes.pack (P.drop 116) 23500 52 2 3 0 = vP23_116) : Nodes.pack (P.drop 78) 23500 52 2 3 0 = vP23_78 :=
  Nodes.suffix (start := 78) (count := 4) (qP23_82 next) pP23_78

private noncomputable def vP23_74 : Nat :=
  fastBlock! P 23500 52 2 3 74 4 vP23_78

private theorem pP23_74 :
    Nodes.pack ((P.drop 74).take 4) 23500 52 2 3 vP23_78 = vP23_74 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_74 (next : Nodes.pack (P.drop 116) 23500 52 2 3 0 = vP23_116) : Nodes.pack (P.drop 74) 23500 52 2 3 0 = vP23_74 :=
  Nodes.suffix (start := 74) (count := 4) (qP23_78 next) pP23_74

private noncomputable def vP23_70 : Nat :=
  fastBlock! P 23500 52 2 3 70 4 vP23_74

private theorem pP23_70 :
    Nodes.pack ((P.drop 70).take 4) 23500 52 2 3 vP23_74 = vP23_70 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_70 (next : Nodes.pack (P.drop 116) 23500 52 2 3 0 = vP23_116) : Nodes.pack (P.drop 70) 23500 52 2 3 0 = vP23_70 :=
  Nodes.suffix (start := 70) (count := 4) (qP23_74 next) pP23_70

private noncomputable def vP23_66 : Nat :=
  fastBlock! P 23500 52 2 3 66 4 vP23_70

private theorem pP23_66 :
    Nodes.pack ((P.drop 66).take 4) 23500 52 2 3 vP23_70 = vP23_66 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_66 (next : Nodes.pack (P.drop 116) 23500 52 2 3 0 = vP23_116) : Nodes.pack (P.drop 66) 23500 52 2 3 0 = vP23_66 :=
  Nodes.suffix (start := 66) (count := 4) (qP23_70 next) pP23_66

private noncomputable def vP23_62 : Nat :=
  fastBlock! P 23500 52 2 3 62 4 vP23_66

private theorem pP23_62 :
    Nodes.pack ((P.drop 62).take 4) 23500 52 2 3 vP23_66 = vP23_62 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_62 (next : Nodes.pack (P.drop 116) 23500 52 2 3 0 = vP23_116) : Nodes.pack (P.drop 62) 23500 52 2 3 0 = vP23_62 :=
  Nodes.suffix (start := 62) (count := 4) (qP23_66 next) pP23_62

private theorem pP23_58 :
    Nodes.pack ((P.drop 58).take 4) 23500 52 2 3 vP23_62 = vP23_58 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP23_58 (next : Nodes.pack (P.drop 116) 23500 52 2 3 0 = vP23_116) : Nodes.pack (P.drop 58) 23500 52 2 3 0 = vP23_58 :=
  Nodes.suffix (start := 58) (count := 4) (qP23_62 next) pP23_58

end Erdos699.Peaks.Eight.Ord0143.P232
