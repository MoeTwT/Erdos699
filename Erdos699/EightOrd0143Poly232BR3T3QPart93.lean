module

public import Erdos699.EightOrd0143Poly232BR3T3QEdges

/-!
# Rows 93 through 139 for form B, table Q, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ33_138 : Nat :=
  fastBlock! Q 23500 66 3 3 138 2 vQ33_140

private theorem pQ33_138 :
    Nodes.pack ((Q.drop 138).take 2) 23500 66 3 3 vQ33_140 = vQ33_138 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_138 (next : Nodes.pack (Q.drop 140) 23500 66 3 3 0 = vQ33_140) : Nodes.pack (Q.drop 138) 23500 66 3 3 0 = vQ33_138 :=
  Nodes.suffix (start := 138) (count := 2) next pQ33_138

private noncomputable def vQ33_135 : Nat :=
  fastBlock! Q 23500 66 3 3 135 3 vQ33_138

private theorem pQ33_135 :
    Nodes.pack ((Q.drop 135).take 3) 23500 66 3 3 vQ33_138 = vQ33_135 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_135 (next : Nodes.pack (Q.drop 140) 23500 66 3 3 0 = vQ33_140) : Nodes.pack (Q.drop 135) 23500 66 3 3 0 = vQ33_135 :=
  Nodes.suffix (start := 135) (count := 3) (qQ33_138 next) pQ33_135

private noncomputable def vQ33_132 : Nat :=
  fastBlock! Q 23500 66 3 3 132 3 vQ33_135

private theorem pQ33_132 :
    Nodes.pack ((Q.drop 132).take 3) 23500 66 3 3 vQ33_135 = vQ33_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_132 (next : Nodes.pack (Q.drop 140) 23500 66 3 3 0 = vQ33_140) : Nodes.pack (Q.drop 132) 23500 66 3 3 0 = vQ33_132 :=
  Nodes.suffix (start := 132) (count := 3) (qQ33_135 next) pQ33_132

private noncomputable def vQ33_129 : Nat :=
  fastBlock! Q 23500 66 3 3 129 3 vQ33_132

private theorem pQ33_129 :
    Nodes.pack ((Q.drop 129).take 3) 23500 66 3 3 vQ33_132 = vQ33_129 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_129 (next : Nodes.pack (Q.drop 140) 23500 66 3 3 0 = vQ33_140) : Nodes.pack (Q.drop 129) 23500 66 3 3 0 = vQ33_129 :=
  Nodes.suffix (start := 129) (count := 3) (qQ33_132 next) pQ33_129

private noncomputable def vQ33_126 : Nat :=
  fastBlock! Q 23500 66 3 3 126 3 vQ33_129

private theorem pQ33_126 :
    Nodes.pack ((Q.drop 126).take 3) 23500 66 3 3 vQ33_129 = vQ33_126 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_126 (next : Nodes.pack (Q.drop 140) 23500 66 3 3 0 = vQ33_140) : Nodes.pack (Q.drop 126) 23500 66 3 3 0 = vQ33_126 :=
  Nodes.suffix (start := 126) (count := 3) (qQ33_129 next) pQ33_126

private noncomputable def vQ33_123 : Nat :=
  fastBlock! Q 23500 66 3 3 123 3 vQ33_126

private theorem pQ33_123 :
    Nodes.pack ((Q.drop 123).take 3) 23500 66 3 3 vQ33_126 = vQ33_123 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_123 (next : Nodes.pack (Q.drop 140) 23500 66 3 3 0 = vQ33_140) : Nodes.pack (Q.drop 123) 23500 66 3 3 0 = vQ33_123 :=
  Nodes.suffix (start := 123) (count := 3) (qQ33_126 next) pQ33_123

private noncomputable def vQ33_120 : Nat :=
  fastBlock! Q 23500 66 3 3 120 3 vQ33_123

private theorem pQ33_120 :
    Nodes.pack ((Q.drop 120).take 3) 23500 66 3 3 vQ33_123 = vQ33_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_120 (next : Nodes.pack (Q.drop 140) 23500 66 3 3 0 = vQ33_140) : Nodes.pack (Q.drop 120) 23500 66 3 3 0 = vQ33_120 :=
  Nodes.suffix (start := 120) (count := 3) (qQ33_123 next) pQ33_120

private noncomputable def vQ33_117 : Nat :=
  fastBlock! Q 23500 66 3 3 117 3 vQ33_120

private theorem pQ33_117 :
    Nodes.pack ((Q.drop 117).take 3) 23500 66 3 3 vQ33_120 = vQ33_117 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_117 (next : Nodes.pack (Q.drop 140) 23500 66 3 3 0 = vQ33_140) : Nodes.pack (Q.drop 117) 23500 66 3 3 0 = vQ33_117 :=
  Nodes.suffix (start := 117) (count := 3) (qQ33_120 next) pQ33_117

private noncomputable def vQ33_114 : Nat :=
  fastBlock! Q 23500 66 3 3 114 3 vQ33_117

private theorem pQ33_114 :
    Nodes.pack ((Q.drop 114).take 3) 23500 66 3 3 vQ33_117 = vQ33_114 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_114 (next : Nodes.pack (Q.drop 140) 23500 66 3 3 0 = vQ33_140) : Nodes.pack (Q.drop 114) 23500 66 3 3 0 = vQ33_114 :=
  Nodes.suffix (start := 114) (count := 3) (qQ33_117 next) pQ33_114

private noncomputable def vQ33_111 : Nat :=
  fastBlock! Q 23500 66 3 3 111 3 vQ33_114

private theorem pQ33_111 :
    Nodes.pack ((Q.drop 111).take 3) 23500 66 3 3 vQ33_114 = vQ33_111 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_111 (next : Nodes.pack (Q.drop 140) 23500 66 3 3 0 = vQ33_140) : Nodes.pack (Q.drop 111) 23500 66 3 3 0 = vQ33_111 :=
  Nodes.suffix (start := 111) (count := 3) (qQ33_114 next) pQ33_111

private noncomputable def vQ33_108 : Nat :=
  fastBlock! Q 23500 66 3 3 108 3 vQ33_111

private theorem pQ33_108 :
    Nodes.pack ((Q.drop 108).take 3) 23500 66 3 3 vQ33_111 = vQ33_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_108 (next : Nodes.pack (Q.drop 140) 23500 66 3 3 0 = vQ33_140) : Nodes.pack (Q.drop 108) 23500 66 3 3 0 = vQ33_108 :=
  Nodes.suffix (start := 108) (count := 3) (qQ33_111 next) pQ33_108

private noncomputable def vQ33_105 : Nat :=
  fastBlock! Q 23500 66 3 3 105 3 vQ33_108

private theorem pQ33_105 :
    Nodes.pack ((Q.drop 105).take 3) 23500 66 3 3 vQ33_108 = vQ33_105 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_105 (next : Nodes.pack (Q.drop 140) 23500 66 3 3 0 = vQ33_140) : Nodes.pack (Q.drop 105) 23500 66 3 3 0 = vQ33_105 :=
  Nodes.suffix (start := 105) (count := 3) (qQ33_108 next) pQ33_105

private noncomputable def vQ33_102 : Nat :=
  fastBlock! Q 23500 66 3 3 102 3 vQ33_105

private theorem pQ33_102 :
    Nodes.pack ((Q.drop 102).take 3) 23500 66 3 3 vQ33_105 = vQ33_102 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_102 (next : Nodes.pack (Q.drop 140) 23500 66 3 3 0 = vQ33_140) : Nodes.pack (Q.drop 102) 23500 66 3 3 0 = vQ33_102 :=
  Nodes.suffix (start := 102) (count := 3) (qQ33_105 next) pQ33_102

private noncomputable def vQ33_99 : Nat :=
  fastBlock! Q 23500 66 3 3 99 3 vQ33_102

private theorem pQ33_99 :
    Nodes.pack ((Q.drop 99).take 3) 23500 66 3 3 vQ33_102 = vQ33_99 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_99 (next : Nodes.pack (Q.drop 140) 23500 66 3 3 0 = vQ33_140) : Nodes.pack (Q.drop 99) 23500 66 3 3 0 = vQ33_99 :=
  Nodes.suffix (start := 99) (count := 3) (qQ33_102 next) pQ33_99

private noncomputable def vQ33_96 : Nat :=
  fastBlock! Q 23500 66 3 3 96 3 vQ33_99

private theorem pQ33_96 :
    Nodes.pack ((Q.drop 96).take 3) 23500 66 3 3 vQ33_99 = vQ33_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_96 (next : Nodes.pack (Q.drop 140) 23500 66 3 3 0 = vQ33_140) : Nodes.pack (Q.drop 96) 23500 66 3 3 0 = vQ33_96 :=
  Nodes.suffix (start := 96) (count := 3) (qQ33_99 next) pQ33_96

private theorem pQ33_93 :
    Nodes.pack ((Q.drop 93).take 3) 23500 66 3 3 vQ33_96 = vQ33_93 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ33_93 (next : Nodes.pack (Q.drop 140) 23500 66 3 3 0 = vQ33_140) : Nodes.pack (Q.drop 93) 23500 66 3 3 0 = vQ33_93 :=
  Nodes.suffix (start := 93) (count := 3) (qQ33_96 next) pQ33_93

end Erdos699.Peaks.Eight.Ord0143.P232
