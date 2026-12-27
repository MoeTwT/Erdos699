module

public import Erdos699.EightOrd0143Poly232BR2T3QEdges

/-!
# Rows 58 through 115 for form B, table Q, point (2, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ23_114 : Nat :=
  fastBlock! Q 23500 52 2 3 114 2 vQ23_116

private theorem pQ23_114 :
    Nodes.pack ((Q.drop 114).take 2) 23500 52 2 3 vQ23_116 = vQ23_114 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_114 (next : Nodes.pack (Q.drop 116) 23500 52 2 3 0 = vQ23_116) : Nodes.pack (Q.drop 114) 23500 52 2 3 0 = vQ23_114 :=
  Nodes.suffix (start := 114) (count := 2) next pQ23_114

private noncomputable def vQ23_110 : Nat :=
  fastBlock! Q 23500 52 2 3 110 4 vQ23_114

private theorem pQ23_110 :
    Nodes.pack ((Q.drop 110).take 4) 23500 52 2 3 vQ23_114 = vQ23_110 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_110 (next : Nodes.pack (Q.drop 116) 23500 52 2 3 0 = vQ23_116) : Nodes.pack (Q.drop 110) 23500 52 2 3 0 = vQ23_110 :=
  Nodes.suffix (start := 110) (count := 4) (qQ23_114 next) pQ23_110

private noncomputable def vQ23_106 : Nat :=
  fastBlock! Q 23500 52 2 3 106 4 vQ23_110

private theorem pQ23_106 :
    Nodes.pack ((Q.drop 106).take 4) 23500 52 2 3 vQ23_110 = vQ23_106 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_106 (next : Nodes.pack (Q.drop 116) 23500 52 2 3 0 = vQ23_116) : Nodes.pack (Q.drop 106) 23500 52 2 3 0 = vQ23_106 :=
  Nodes.suffix (start := 106) (count := 4) (qQ23_110 next) pQ23_106

private noncomputable def vQ23_102 : Nat :=
  fastBlock! Q 23500 52 2 3 102 4 vQ23_106

private theorem pQ23_102 :
    Nodes.pack ((Q.drop 102).take 4) 23500 52 2 3 vQ23_106 = vQ23_102 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_102 (next : Nodes.pack (Q.drop 116) 23500 52 2 3 0 = vQ23_116) : Nodes.pack (Q.drop 102) 23500 52 2 3 0 = vQ23_102 :=
  Nodes.suffix (start := 102) (count := 4) (qQ23_106 next) pQ23_102

private noncomputable def vQ23_98 : Nat :=
  fastBlock! Q 23500 52 2 3 98 4 vQ23_102

private theorem pQ23_98 :
    Nodes.pack ((Q.drop 98).take 4) 23500 52 2 3 vQ23_102 = vQ23_98 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_98 (next : Nodes.pack (Q.drop 116) 23500 52 2 3 0 = vQ23_116) : Nodes.pack (Q.drop 98) 23500 52 2 3 0 = vQ23_98 :=
  Nodes.suffix (start := 98) (count := 4) (qQ23_102 next) pQ23_98

private noncomputable def vQ23_94 : Nat :=
  fastBlock! Q 23500 52 2 3 94 4 vQ23_98

private theorem pQ23_94 :
    Nodes.pack ((Q.drop 94).take 4) 23500 52 2 3 vQ23_98 = vQ23_94 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_94 (next : Nodes.pack (Q.drop 116) 23500 52 2 3 0 = vQ23_116) : Nodes.pack (Q.drop 94) 23500 52 2 3 0 = vQ23_94 :=
  Nodes.suffix (start := 94) (count := 4) (qQ23_98 next) pQ23_94

private noncomputable def vQ23_90 : Nat :=
  fastBlock! Q 23500 52 2 3 90 4 vQ23_94

private theorem pQ23_90 :
    Nodes.pack ((Q.drop 90).take 4) 23500 52 2 3 vQ23_94 = vQ23_90 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_90 (next : Nodes.pack (Q.drop 116) 23500 52 2 3 0 = vQ23_116) : Nodes.pack (Q.drop 90) 23500 52 2 3 0 = vQ23_90 :=
  Nodes.suffix (start := 90) (count := 4) (qQ23_94 next) pQ23_90

private noncomputable def vQ23_86 : Nat :=
  fastBlock! Q 23500 52 2 3 86 4 vQ23_90

private theorem pQ23_86 :
    Nodes.pack ((Q.drop 86).take 4) 23500 52 2 3 vQ23_90 = vQ23_86 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_86 (next : Nodes.pack (Q.drop 116) 23500 52 2 3 0 = vQ23_116) : Nodes.pack (Q.drop 86) 23500 52 2 3 0 = vQ23_86 :=
  Nodes.suffix (start := 86) (count := 4) (qQ23_90 next) pQ23_86

private noncomputable def vQ23_82 : Nat :=
  fastBlock! Q 23500 52 2 3 82 4 vQ23_86

private theorem pQ23_82 :
    Nodes.pack ((Q.drop 82).take 4) 23500 52 2 3 vQ23_86 = vQ23_82 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_82 (next : Nodes.pack (Q.drop 116) 23500 52 2 3 0 = vQ23_116) : Nodes.pack (Q.drop 82) 23500 52 2 3 0 = vQ23_82 :=
  Nodes.suffix (start := 82) (count := 4) (qQ23_86 next) pQ23_82

private noncomputable def vQ23_78 : Nat :=
  fastBlock! Q 23500 52 2 3 78 4 vQ23_82

private theorem pQ23_78 :
    Nodes.pack ((Q.drop 78).take 4) 23500 52 2 3 vQ23_82 = vQ23_78 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_78 (next : Nodes.pack (Q.drop 116) 23500 52 2 3 0 = vQ23_116) : Nodes.pack (Q.drop 78) 23500 52 2 3 0 = vQ23_78 :=
  Nodes.suffix (start := 78) (count := 4) (qQ23_82 next) pQ23_78

private noncomputable def vQ23_74 : Nat :=
  fastBlock! Q 23500 52 2 3 74 4 vQ23_78

private theorem pQ23_74 :
    Nodes.pack ((Q.drop 74).take 4) 23500 52 2 3 vQ23_78 = vQ23_74 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_74 (next : Nodes.pack (Q.drop 116) 23500 52 2 3 0 = vQ23_116) : Nodes.pack (Q.drop 74) 23500 52 2 3 0 = vQ23_74 :=
  Nodes.suffix (start := 74) (count := 4) (qQ23_78 next) pQ23_74

private noncomputable def vQ23_70 : Nat :=
  fastBlock! Q 23500 52 2 3 70 4 vQ23_74

private theorem pQ23_70 :
    Nodes.pack ((Q.drop 70).take 4) 23500 52 2 3 vQ23_74 = vQ23_70 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_70 (next : Nodes.pack (Q.drop 116) 23500 52 2 3 0 = vQ23_116) : Nodes.pack (Q.drop 70) 23500 52 2 3 0 = vQ23_70 :=
  Nodes.suffix (start := 70) (count := 4) (qQ23_74 next) pQ23_70

private noncomputable def vQ23_66 : Nat :=
  fastBlock! Q 23500 52 2 3 66 4 vQ23_70

private theorem pQ23_66 :
    Nodes.pack ((Q.drop 66).take 4) 23500 52 2 3 vQ23_70 = vQ23_66 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_66 (next : Nodes.pack (Q.drop 116) 23500 52 2 3 0 = vQ23_116) : Nodes.pack (Q.drop 66) 23500 52 2 3 0 = vQ23_66 :=
  Nodes.suffix (start := 66) (count := 4) (qQ23_70 next) pQ23_66

private noncomputable def vQ23_62 : Nat :=
  fastBlock! Q 23500 52 2 3 62 4 vQ23_66

private theorem pQ23_62 :
    Nodes.pack ((Q.drop 62).take 4) 23500 52 2 3 vQ23_66 = vQ23_62 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_62 (next : Nodes.pack (Q.drop 116) 23500 52 2 3 0 = vQ23_116) : Nodes.pack (Q.drop 62) 23500 52 2 3 0 = vQ23_62 :=
  Nodes.suffix (start := 62) (count := 4) (qQ23_66 next) pQ23_62

private theorem pQ23_58 :
    Nodes.pack ((Q.drop 58).take 4) 23500 52 2 3 vQ23_62 = vQ23_58 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ23_58 (next : Nodes.pack (Q.drop 116) 23500 52 2 3 0 = vQ23_116) : Nodes.pack (Q.drop 58) 23500 52 2 3 0 = vQ23_58 :=
  Nodes.suffix (start := 58) (count := 4) (qQ23_62 next) pQ23_58

end Erdos699.Peaks.Eight.Ord0143.P232
