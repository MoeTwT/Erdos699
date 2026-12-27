module

public import Erdos699.EightOrd0143Poly232BR3T4PEdges

/-!
# Rows 58 through 115 for form B, table P, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP34_114 : Nat :=
  fastBlock! P 23500 58 3 4 114 2 vP34_116

private theorem pP34_114 :
    Nodes.pack ((P.drop 114).take 2) 23500 58 3 4 vP34_116 = vP34_114 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_114 (next : Nodes.pack (P.drop 116) 23500 58 3 4 0 = vP34_116) : Nodes.pack (P.drop 114) 23500 58 3 4 0 = vP34_114 :=
  Nodes.suffix (start := 114) (count := 2) next pP34_114

private noncomputable def vP34_110 : Nat :=
  fastBlock! P 23500 58 3 4 110 4 vP34_114

private theorem pP34_110 :
    Nodes.pack ((P.drop 110).take 4) 23500 58 3 4 vP34_114 = vP34_110 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_110 (next : Nodes.pack (P.drop 116) 23500 58 3 4 0 = vP34_116) : Nodes.pack (P.drop 110) 23500 58 3 4 0 = vP34_110 :=
  Nodes.suffix (start := 110) (count := 4) (qP34_114 next) pP34_110

private noncomputable def vP34_106 : Nat :=
  fastBlock! P 23500 58 3 4 106 4 vP34_110

private theorem pP34_106 :
    Nodes.pack ((P.drop 106).take 4) 23500 58 3 4 vP34_110 = vP34_106 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_106 (next : Nodes.pack (P.drop 116) 23500 58 3 4 0 = vP34_116) : Nodes.pack (P.drop 106) 23500 58 3 4 0 = vP34_106 :=
  Nodes.suffix (start := 106) (count := 4) (qP34_110 next) pP34_106

private noncomputable def vP34_102 : Nat :=
  fastBlock! P 23500 58 3 4 102 4 vP34_106

private theorem pP34_102 :
    Nodes.pack ((P.drop 102).take 4) 23500 58 3 4 vP34_106 = vP34_102 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_102 (next : Nodes.pack (P.drop 116) 23500 58 3 4 0 = vP34_116) : Nodes.pack (P.drop 102) 23500 58 3 4 0 = vP34_102 :=
  Nodes.suffix (start := 102) (count := 4) (qP34_106 next) pP34_102

private noncomputable def vP34_98 : Nat :=
  fastBlock! P 23500 58 3 4 98 4 vP34_102

private theorem pP34_98 :
    Nodes.pack ((P.drop 98).take 4) 23500 58 3 4 vP34_102 = vP34_98 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_98 (next : Nodes.pack (P.drop 116) 23500 58 3 4 0 = vP34_116) : Nodes.pack (P.drop 98) 23500 58 3 4 0 = vP34_98 :=
  Nodes.suffix (start := 98) (count := 4) (qP34_102 next) pP34_98

private noncomputable def vP34_94 : Nat :=
  fastBlock! P 23500 58 3 4 94 4 vP34_98

private theorem pP34_94 :
    Nodes.pack ((P.drop 94).take 4) 23500 58 3 4 vP34_98 = vP34_94 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_94 (next : Nodes.pack (P.drop 116) 23500 58 3 4 0 = vP34_116) : Nodes.pack (P.drop 94) 23500 58 3 4 0 = vP34_94 :=
  Nodes.suffix (start := 94) (count := 4) (qP34_98 next) pP34_94

private noncomputable def vP34_90 : Nat :=
  fastBlock! P 23500 58 3 4 90 4 vP34_94

private theorem pP34_90 :
    Nodes.pack ((P.drop 90).take 4) 23500 58 3 4 vP34_94 = vP34_90 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_90 (next : Nodes.pack (P.drop 116) 23500 58 3 4 0 = vP34_116) : Nodes.pack (P.drop 90) 23500 58 3 4 0 = vP34_90 :=
  Nodes.suffix (start := 90) (count := 4) (qP34_94 next) pP34_90

private noncomputable def vP34_86 : Nat :=
  fastBlock! P 23500 58 3 4 86 4 vP34_90

private theorem pP34_86 :
    Nodes.pack ((P.drop 86).take 4) 23500 58 3 4 vP34_90 = vP34_86 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_86 (next : Nodes.pack (P.drop 116) 23500 58 3 4 0 = vP34_116) : Nodes.pack (P.drop 86) 23500 58 3 4 0 = vP34_86 :=
  Nodes.suffix (start := 86) (count := 4) (qP34_90 next) pP34_86

private noncomputable def vP34_82 : Nat :=
  fastBlock! P 23500 58 3 4 82 4 vP34_86

private theorem pP34_82 :
    Nodes.pack ((P.drop 82).take 4) 23500 58 3 4 vP34_86 = vP34_82 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_82 (next : Nodes.pack (P.drop 116) 23500 58 3 4 0 = vP34_116) : Nodes.pack (P.drop 82) 23500 58 3 4 0 = vP34_82 :=
  Nodes.suffix (start := 82) (count := 4) (qP34_86 next) pP34_82

private noncomputable def vP34_78 : Nat :=
  fastBlock! P 23500 58 3 4 78 4 vP34_82

private theorem pP34_78 :
    Nodes.pack ((P.drop 78).take 4) 23500 58 3 4 vP34_82 = vP34_78 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_78 (next : Nodes.pack (P.drop 116) 23500 58 3 4 0 = vP34_116) : Nodes.pack (P.drop 78) 23500 58 3 4 0 = vP34_78 :=
  Nodes.suffix (start := 78) (count := 4) (qP34_82 next) pP34_78

private noncomputable def vP34_74 : Nat :=
  fastBlock! P 23500 58 3 4 74 4 vP34_78

private theorem pP34_74 :
    Nodes.pack ((P.drop 74).take 4) 23500 58 3 4 vP34_78 = vP34_74 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_74 (next : Nodes.pack (P.drop 116) 23500 58 3 4 0 = vP34_116) : Nodes.pack (P.drop 74) 23500 58 3 4 0 = vP34_74 :=
  Nodes.suffix (start := 74) (count := 4) (qP34_78 next) pP34_74

private noncomputable def vP34_70 : Nat :=
  fastBlock! P 23500 58 3 4 70 4 vP34_74

private theorem pP34_70 :
    Nodes.pack ((P.drop 70).take 4) 23500 58 3 4 vP34_74 = vP34_70 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_70 (next : Nodes.pack (P.drop 116) 23500 58 3 4 0 = vP34_116) : Nodes.pack (P.drop 70) 23500 58 3 4 0 = vP34_70 :=
  Nodes.suffix (start := 70) (count := 4) (qP34_74 next) pP34_70

private noncomputable def vP34_66 : Nat :=
  fastBlock! P 23500 58 3 4 66 4 vP34_70

private theorem pP34_66 :
    Nodes.pack ((P.drop 66).take 4) 23500 58 3 4 vP34_70 = vP34_66 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_66 (next : Nodes.pack (P.drop 116) 23500 58 3 4 0 = vP34_116) : Nodes.pack (P.drop 66) 23500 58 3 4 0 = vP34_66 :=
  Nodes.suffix (start := 66) (count := 4) (qP34_70 next) pP34_66

private noncomputable def vP34_62 : Nat :=
  fastBlock! P 23500 58 3 4 62 4 vP34_66

private theorem pP34_62 :
    Nodes.pack ((P.drop 62).take 4) 23500 58 3 4 vP34_66 = vP34_62 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_62 (next : Nodes.pack (P.drop 116) 23500 58 3 4 0 = vP34_116) : Nodes.pack (P.drop 62) 23500 58 3 4 0 = vP34_62 :=
  Nodes.suffix (start := 62) (count := 4) (qP34_66 next) pP34_62

private theorem pP34_58 :
    Nodes.pack ((P.drop 58).take 4) 23500 58 3 4 vP34_62 = vP34_58 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP34_58 (next : Nodes.pack (P.drop 116) 23500 58 3 4 0 = vP34_116) : Nodes.pack (P.drop 58) 23500 58 3 4 0 = vP34_58 :=
  Nodes.suffix (start := 58) (count := 4) (qP34_62 next) pP34_58

end Erdos699.Peaks.Eight.Ord0143.P232
