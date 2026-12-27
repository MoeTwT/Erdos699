module

public import Erdos699.EightOrd0143Poly232BR3T4QEdges

/-!
# Rows 58 through 115 for form B, table Q, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ34_114 : Nat :=
  fastBlock! Q 23500 58 3 4 114 2 vQ34_116

private theorem pQ34_114 :
    Nodes.pack ((Q.drop 114).take 2) 23500 58 3 4 vQ34_116 = vQ34_114 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_114 (next : Nodes.pack (Q.drop 116) 23500 58 3 4 0 = vQ34_116) : Nodes.pack (Q.drop 114) 23500 58 3 4 0 = vQ34_114 :=
  Nodes.suffix (start := 114) (count := 2) next pQ34_114

private noncomputable def vQ34_110 : Nat :=
  fastBlock! Q 23500 58 3 4 110 4 vQ34_114

private theorem pQ34_110 :
    Nodes.pack ((Q.drop 110).take 4) 23500 58 3 4 vQ34_114 = vQ34_110 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_110 (next : Nodes.pack (Q.drop 116) 23500 58 3 4 0 = vQ34_116) : Nodes.pack (Q.drop 110) 23500 58 3 4 0 = vQ34_110 :=
  Nodes.suffix (start := 110) (count := 4) (qQ34_114 next) pQ34_110

private noncomputable def vQ34_106 : Nat :=
  fastBlock! Q 23500 58 3 4 106 4 vQ34_110

private theorem pQ34_106 :
    Nodes.pack ((Q.drop 106).take 4) 23500 58 3 4 vQ34_110 = vQ34_106 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_106 (next : Nodes.pack (Q.drop 116) 23500 58 3 4 0 = vQ34_116) : Nodes.pack (Q.drop 106) 23500 58 3 4 0 = vQ34_106 :=
  Nodes.suffix (start := 106) (count := 4) (qQ34_110 next) pQ34_106

private noncomputable def vQ34_102 : Nat :=
  fastBlock! Q 23500 58 3 4 102 4 vQ34_106

private theorem pQ34_102 :
    Nodes.pack ((Q.drop 102).take 4) 23500 58 3 4 vQ34_106 = vQ34_102 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_102 (next : Nodes.pack (Q.drop 116) 23500 58 3 4 0 = vQ34_116) : Nodes.pack (Q.drop 102) 23500 58 3 4 0 = vQ34_102 :=
  Nodes.suffix (start := 102) (count := 4) (qQ34_106 next) pQ34_102

private noncomputable def vQ34_98 : Nat :=
  fastBlock! Q 23500 58 3 4 98 4 vQ34_102

private theorem pQ34_98 :
    Nodes.pack ((Q.drop 98).take 4) 23500 58 3 4 vQ34_102 = vQ34_98 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_98 (next : Nodes.pack (Q.drop 116) 23500 58 3 4 0 = vQ34_116) : Nodes.pack (Q.drop 98) 23500 58 3 4 0 = vQ34_98 :=
  Nodes.suffix (start := 98) (count := 4) (qQ34_102 next) pQ34_98

private noncomputable def vQ34_94 : Nat :=
  fastBlock! Q 23500 58 3 4 94 4 vQ34_98

private theorem pQ34_94 :
    Nodes.pack ((Q.drop 94).take 4) 23500 58 3 4 vQ34_98 = vQ34_94 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_94 (next : Nodes.pack (Q.drop 116) 23500 58 3 4 0 = vQ34_116) : Nodes.pack (Q.drop 94) 23500 58 3 4 0 = vQ34_94 :=
  Nodes.suffix (start := 94) (count := 4) (qQ34_98 next) pQ34_94

private noncomputable def vQ34_90 : Nat :=
  fastBlock! Q 23500 58 3 4 90 4 vQ34_94

private theorem pQ34_90 :
    Nodes.pack ((Q.drop 90).take 4) 23500 58 3 4 vQ34_94 = vQ34_90 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_90 (next : Nodes.pack (Q.drop 116) 23500 58 3 4 0 = vQ34_116) : Nodes.pack (Q.drop 90) 23500 58 3 4 0 = vQ34_90 :=
  Nodes.suffix (start := 90) (count := 4) (qQ34_94 next) pQ34_90

private noncomputable def vQ34_86 : Nat :=
  fastBlock! Q 23500 58 3 4 86 4 vQ34_90

private theorem pQ34_86 :
    Nodes.pack ((Q.drop 86).take 4) 23500 58 3 4 vQ34_90 = vQ34_86 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_86 (next : Nodes.pack (Q.drop 116) 23500 58 3 4 0 = vQ34_116) : Nodes.pack (Q.drop 86) 23500 58 3 4 0 = vQ34_86 :=
  Nodes.suffix (start := 86) (count := 4) (qQ34_90 next) pQ34_86

private noncomputable def vQ34_82 : Nat :=
  fastBlock! Q 23500 58 3 4 82 4 vQ34_86

private theorem pQ34_82 :
    Nodes.pack ((Q.drop 82).take 4) 23500 58 3 4 vQ34_86 = vQ34_82 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_82 (next : Nodes.pack (Q.drop 116) 23500 58 3 4 0 = vQ34_116) : Nodes.pack (Q.drop 82) 23500 58 3 4 0 = vQ34_82 :=
  Nodes.suffix (start := 82) (count := 4) (qQ34_86 next) pQ34_82

private noncomputable def vQ34_78 : Nat :=
  fastBlock! Q 23500 58 3 4 78 4 vQ34_82

private theorem pQ34_78 :
    Nodes.pack ((Q.drop 78).take 4) 23500 58 3 4 vQ34_82 = vQ34_78 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_78 (next : Nodes.pack (Q.drop 116) 23500 58 3 4 0 = vQ34_116) : Nodes.pack (Q.drop 78) 23500 58 3 4 0 = vQ34_78 :=
  Nodes.suffix (start := 78) (count := 4) (qQ34_82 next) pQ34_78

private noncomputable def vQ34_74 : Nat :=
  fastBlock! Q 23500 58 3 4 74 4 vQ34_78

private theorem pQ34_74 :
    Nodes.pack ((Q.drop 74).take 4) 23500 58 3 4 vQ34_78 = vQ34_74 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_74 (next : Nodes.pack (Q.drop 116) 23500 58 3 4 0 = vQ34_116) : Nodes.pack (Q.drop 74) 23500 58 3 4 0 = vQ34_74 :=
  Nodes.suffix (start := 74) (count := 4) (qQ34_78 next) pQ34_74

private noncomputable def vQ34_70 : Nat :=
  fastBlock! Q 23500 58 3 4 70 4 vQ34_74

private theorem pQ34_70 :
    Nodes.pack ((Q.drop 70).take 4) 23500 58 3 4 vQ34_74 = vQ34_70 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_70 (next : Nodes.pack (Q.drop 116) 23500 58 3 4 0 = vQ34_116) : Nodes.pack (Q.drop 70) 23500 58 3 4 0 = vQ34_70 :=
  Nodes.suffix (start := 70) (count := 4) (qQ34_74 next) pQ34_70

private noncomputable def vQ34_66 : Nat :=
  fastBlock! Q 23500 58 3 4 66 4 vQ34_70

private theorem pQ34_66 :
    Nodes.pack ((Q.drop 66).take 4) 23500 58 3 4 vQ34_70 = vQ34_66 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_66 (next : Nodes.pack (Q.drop 116) 23500 58 3 4 0 = vQ34_116) : Nodes.pack (Q.drop 66) 23500 58 3 4 0 = vQ34_66 :=
  Nodes.suffix (start := 66) (count := 4) (qQ34_70 next) pQ34_66

private noncomputable def vQ34_62 : Nat :=
  fastBlock! Q 23500 58 3 4 62 4 vQ34_66

private theorem pQ34_62 :
    Nodes.pack ((Q.drop 62).take 4) 23500 58 3 4 vQ34_66 = vQ34_62 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_62 (next : Nodes.pack (Q.drop 116) 23500 58 3 4 0 = vQ34_116) : Nodes.pack (Q.drop 62) 23500 58 3 4 0 = vQ34_62 :=
  Nodes.suffix (start := 62) (count := 4) (qQ34_66 next) pQ34_62

private theorem pQ34_58 :
    Nodes.pack ((Q.drop 58).take 4) 23500 58 3 4 vQ34_62 = vQ34_58 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ34_58 (next : Nodes.pack (Q.drop 116) 23500 58 3 4 0 = vQ34_116) : Nodes.pack (Q.drop 58) 23500 58 3 4 0 = vQ34_58 :=
  Nodes.suffix (start := 58) (count := 4) (qQ34_62 next) pQ34_58

end Erdos699.Peaks.Eight.Ord0143.P232
