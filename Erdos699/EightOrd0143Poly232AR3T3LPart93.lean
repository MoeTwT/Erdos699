module

public import Erdos699.EightOrd0143Poly232AR3T3LEdges

/-!
# Rows 93 through 139 for form A, table L, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL33_138 : Nat :=
  fastBlock! L 23500 66 3 3 138 2 vL33_140

private theorem pL33_138 :
    Nodes.pack ((L.drop 138).take 2) 23500 66 3 3 vL33_140 = vL33_138 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_138 (next : Nodes.pack (L.drop 140) 23500 66 3 3 0 = vL33_140) : Nodes.pack (L.drop 138) 23500 66 3 3 0 = vL33_138 :=
  Nodes.suffix (start := 138) (count := 2) next pL33_138

private noncomputable def vL33_135 : Nat :=
  fastBlock! L 23500 66 3 3 135 3 vL33_138

private theorem pL33_135 :
    Nodes.pack ((L.drop 135).take 3) 23500 66 3 3 vL33_138 = vL33_135 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_135 (next : Nodes.pack (L.drop 140) 23500 66 3 3 0 = vL33_140) : Nodes.pack (L.drop 135) 23500 66 3 3 0 = vL33_135 :=
  Nodes.suffix (start := 135) (count := 3) (qL33_138 next) pL33_135

private noncomputable def vL33_132 : Nat :=
  fastBlock! L 23500 66 3 3 132 3 vL33_135

private theorem pL33_132 :
    Nodes.pack ((L.drop 132).take 3) 23500 66 3 3 vL33_135 = vL33_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_132 (next : Nodes.pack (L.drop 140) 23500 66 3 3 0 = vL33_140) : Nodes.pack (L.drop 132) 23500 66 3 3 0 = vL33_132 :=
  Nodes.suffix (start := 132) (count := 3) (qL33_135 next) pL33_132

private noncomputable def vL33_129 : Nat :=
  fastBlock! L 23500 66 3 3 129 3 vL33_132

private theorem pL33_129 :
    Nodes.pack ((L.drop 129).take 3) 23500 66 3 3 vL33_132 = vL33_129 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_129 (next : Nodes.pack (L.drop 140) 23500 66 3 3 0 = vL33_140) : Nodes.pack (L.drop 129) 23500 66 3 3 0 = vL33_129 :=
  Nodes.suffix (start := 129) (count := 3) (qL33_132 next) pL33_129

private noncomputable def vL33_126 : Nat :=
  fastBlock! L 23500 66 3 3 126 3 vL33_129

private theorem pL33_126 :
    Nodes.pack ((L.drop 126).take 3) 23500 66 3 3 vL33_129 = vL33_126 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_126 (next : Nodes.pack (L.drop 140) 23500 66 3 3 0 = vL33_140) : Nodes.pack (L.drop 126) 23500 66 3 3 0 = vL33_126 :=
  Nodes.suffix (start := 126) (count := 3) (qL33_129 next) pL33_126

private noncomputable def vL33_123 : Nat :=
  fastBlock! L 23500 66 3 3 123 3 vL33_126

private theorem pL33_123 :
    Nodes.pack ((L.drop 123).take 3) 23500 66 3 3 vL33_126 = vL33_123 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_123 (next : Nodes.pack (L.drop 140) 23500 66 3 3 0 = vL33_140) : Nodes.pack (L.drop 123) 23500 66 3 3 0 = vL33_123 :=
  Nodes.suffix (start := 123) (count := 3) (qL33_126 next) pL33_123

private noncomputable def vL33_120 : Nat :=
  fastBlock! L 23500 66 3 3 120 3 vL33_123

private theorem pL33_120 :
    Nodes.pack ((L.drop 120).take 3) 23500 66 3 3 vL33_123 = vL33_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_120 (next : Nodes.pack (L.drop 140) 23500 66 3 3 0 = vL33_140) : Nodes.pack (L.drop 120) 23500 66 3 3 0 = vL33_120 :=
  Nodes.suffix (start := 120) (count := 3) (qL33_123 next) pL33_120

private noncomputable def vL33_117 : Nat :=
  fastBlock! L 23500 66 3 3 117 3 vL33_120

private theorem pL33_117 :
    Nodes.pack ((L.drop 117).take 3) 23500 66 3 3 vL33_120 = vL33_117 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_117 (next : Nodes.pack (L.drop 140) 23500 66 3 3 0 = vL33_140) : Nodes.pack (L.drop 117) 23500 66 3 3 0 = vL33_117 :=
  Nodes.suffix (start := 117) (count := 3) (qL33_120 next) pL33_117

private noncomputable def vL33_114 : Nat :=
  fastBlock! L 23500 66 3 3 114 3 vL33_117

private theorem pL33_114 :
    Nodes.pack ((L.drop 114).take 3) 23500 66 3 3 vL33_117 = vL33_114 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_114 (next : Nodes.pack (L.drop 140) 23500 66 3 3 0 = vL33_140) : Nodes.pack (L.drop 114) 23500 66 3 3 0 = vL33_114 :=
  Nodes.suffix (start := 114) (count := 3) (qL33_117 next) pL33_114

private noncomputable def vL33_111 : Nat :=
  fastBlock! L 23500 66 3 3 111 3 vL33_114

private theorem pL33_111 :
    Nodes.pack ((L.drop 111).take 3) 23500 66 3 3 vL33_114 = vL33_111 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_111 (next : Nodes.pack (L.drop 140) 23500 66 3 3 0 = vL33_140) : Nodes.pack (L.drop 111) 23500 66 3 3 0 = vL33_111 :=
  Nodes.suffix (start := 111) (count := 3) (qL33_114 next) pL33_111

private noncomputable def vL33_108 : Nat :=
  fastBlock! L 23500 66 3 3 108 3 vL33_111

private theorem pL33_108 :
    Nodes.pack ((L.drop 108).take 3) 23500 66 3 3 vL33_111 = vL33_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_108 (next : Nodes.pack (L.drop 140) 23500 66 3 3 0 = vL33_140) : Nodes.pack (L.drop 108) 23500 66 3 3 0 = vL33_108 :=
  Nodes.suffix (start := 108) (count := 3) (qL33_111 next) pL33_108

private noncomputable def vL33_105 : Nat :=
  fastBlock! L 23500 66 3 3 105 3 vL33_108

private theorem pL33_105 :
    Nodes.pack ((L.drop 105).take 3) 23500 66 3 3 vL33_108 = vL33_105 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_105 (next : Nodes.pack (L.drop 140) 23500 66 3 3 0 = vL33_140) : Nodes.pack (L.drop 105) 23500 66 3 3 0 = vL33_105 :=
  Nodes.suffix (start := 105) (count := 3) (qL33_108 next) pL33_105

private noncomputable def vL33_102 : Nat :=
  fastBlock! L 23500 66 3 3 102 3 vL33_105

private theorem pL33_102 :
    Nodes.pack ((L.drop 102).take 3) 23500 66 3 3 vL33_105 = vL33_102 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_102 (next : Nodes.pack (L.drop 140) 23500 66 3 3 0 = vL33_140) : Nodes.pack (L.drop 102) 23500 66 3 3 0 = vL33_102 :=
  Nodes.suffix (start := 102) (count := 3) (qL33_105 next) pL33_102

private noncomputable def vL33_99 : Nat :=
  fastBlock! L 23500 66 3 3 99 3 vL33_102

private theorem pL33_99 :
    Nodes.pack ((L.drop 99).take 3) 23500 66 3 3 vL33_102 = vL33_99 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_99 (next : Nodes.pack (L.drop 140) 23500 66 3 3 0 = vL33_140) : Nodes.pack (L.drop 99) 23500 66 3 3 0 = vL33_99 :=
  Nodes.suffix (start := 99) (count := 3) (qL33_102 next) pL33_99

private noncomputable def vL33_96 : Nat :=
  fastBlock! L 23500 66 3 3 96 3 vL33_99

private theorem pL33_96 :
    Nodes.pack ((L.drop 96).take 3) 23500 66 3 3 vL33_99 = vL33_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_96 (next : Nodes.pack (L.drop 140) 23500 66 3 3 0 = vL33_140) : Nodes.pack (L.drop 96) 23500 66 3 3 0 = vL33_96 :=
  Nodes.suffix (start := 96) (count := 3) (qL33_99 next) pL33_96

private theorem pL33_93 :
    Nodes.pack ((L.drop 93).take 3) 23500 66 3 3 vL33_96 = vL33_93 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL33_93 (next : Nodes.pack (L.drop 140) 23500 66 3 3 0 = vL33_140) : Nodes.pack (L.drop 93) 23500 66 3 3 0 = vL33_93 :=
  Nodes.suffix (start := 93) (count := 3) (qL33_96 next) pL33_93

end Erdos699.Peaks.Eight.Ord0143.P232
