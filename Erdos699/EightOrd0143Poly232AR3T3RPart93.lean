module

public import Erdos699.EightOrd0143Poly232AR3T3REdges

/-!
# Rows 93 through 139 for form A, table R, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR33_138 : Nat :=
  fastBlock! R 23500 66 3 3 138 2 vR33_140

private theorem pR33_138 :
    Nodes.pack ((R.drop 138).take 2) 23500 66 3 3 vR33_140 = vR33_138 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_138 (next : Nodes.pack (R.drop 140) 23500 66 3 3 0 = vR33_140) : Nodes.pack (R.drop 138) 23500 66 3 3 0 = vR33_138 :=
  Nodes.suffix (start := 138) (count := 2) next pR33_138

private noncomputable def vR33_135 : Nat :=
  fastBlock! R 23500 66 3 3 135 3 vR33_138

private theorem pR33_135 :
    Nodes.pack ((R.drop 135).take 3) 23500 66 3 3 vR33_138 = vR33_135 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_135 (next : Nodes.pack (R.drop 140) 23500 66 3 3 0 = vR33_140) : Nodes.pack (R.drop 135) 23500 66 3 3 0 = vR33_135 :=
  Nodes.suffix (start := 135) (count := 3) (qR33_138 next) pR33_135

private noncomputable def vR33_132 : Nat :=
  fastBlock! R 23500 66 3 3 132 3 vR33_135

private theorem pR33_132 :
    Nodes.pack ((R.drop 132).take 3) 23500 66 3 3 vR33_135 = vR33_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_132 (next : Nodes.pack (R.drop 140) 23500 66 3 3 0 = vR33_140) : Nodes.pack (R.drop 132) 23500 66 3 3 0 = vR33_132 :=
  Nodes.suffix (start := 132) (count := 3) (qR33_135 next) pR33_132

private noncomputable def vR33_129 : Nat :=
  fastBlock! R 23500 66 3 3 129 3 vR33_132

private theorem pR33_129 :
    Nodes.pack ((R.drop 129).take 3) 23500 66 3 3 vR33_132 = vR33_129 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_129 (next : Nodes.pack (R.drop 140) 23500 66 3 3 0 = vR33_140) : Nodes.pack (R.drop 129) 23500 66 3 3 0 = vR33_129 :=
  Nodes.suffix (start := 129) (count := 3) (qR33_132 next) pR33_129

private noncomputable def vR33_126 : Nat :=
  fastBlock! R 23500 66 3 3 126 3 vR33_129

private theorem pR33_126 :
    Nodes.pack ((R.drop 126).take 3) 23500 66 3 3 vR33_129 = vR33_126 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_126 (next : Nodes.pack (R.drop 140) 23500 66 3 3 0 = vR33_140) : Nodes.pack (R.drop 126) 23500 66 3 3 0 = vR33_126 :=
  Nodes.suffix (start := 126) (count := 3) (qR33_129 next) pR33_126

private noncomputable def vR33_123 : Nat :=
  fastBlock! R 23500 66 3 3 123 3 vR33_126

private theorem pR33_123 :
    Nodes.pack ((R.drop 123).take 3) 23500 66 3 3 vR33_126 = vR33_123 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_123 (next : Nodes.pack (R.drop 140) 23500 66 3 3 0 = vR33_140) : Nodes.pack (R.drop 123) 23500 66 3 3 0 = vR33_123 :=
  Nodes.suffix (start := 123) (count := 3) (qR33_126 next) pR33_123

private noncomputable def vR33_120 : Nat :=
  fastBlock! R 23500 66 3 3 120 3 vR33_123

private theorem pR33_120 :
    Nodes.pack ((R.drop 120).take 3) 23500 66 3 3 vR33_123 = vR33_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_120 (next : Nodes.pack (R.drop 140) 23500 66 3 3 0 = vR33_140) : Nodes.pack (R.drop 120) 23500 66 3 3 0 = vR33_120 :=
  Nodes.suffix (start := 120) (count := 3) (qR33_123 next) pR33_120

private noncomputable def vR33_117 : Nat :=
  fastBlock! R 23500 66 3 3 117 3 vR33_120

private theorem pR33_117 :
    Nodes.pack ((R.drop 117).take 3) 23500 66 3 3 vR33_120 = vR33_117 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_117 (next : Nodes.pack (R.drop 140) 23500 66 3 3 0 = vR33_140) : Nodes.pack (R.drop 117) 23500 66 3 3 0 = vR33_117 :=
  Nodes.suffix (start := 117) (count := 3) (qR33_120 next) pR33_117

private noncomputable def vR33_114 : Nat :=
  fastBlock! R 23500 66 3 3 114 3 vR33_117

private theorem pR33_114 :
    Nodes.pack ((R.drop 114).take 3) 23500 66 3 3 vR33_117 = vR33_114 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_114 (next : Nodes.pack (R.drop 140) 23500 66 3 3 0 = vR33_140) : Nodes.pack (R.drop 114) 23500 66 3 3 0 = vR33_114 :=
  Nodes.suffix (start := 114) (count := 3) (qR33_117 next) pR33_114

private noncomputable def vR33_111 : Nat :=
  fastBlock! R 23500 66 3 3 111 3 vR33_114

private theorem pR33_111 :
    Nodes.pack ((R.drop 111).take 3) 23500 66 3 3 vR33_114 = vR33_111 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_111 (next : Nodes.pack (R.drop 140) 23500 66 3 3 0 = vR33_140) : Nodes.pack (R.drop 111) 23500 66 3 3 0 = vR33_111 :=
  Nodes.suffix (start := 111) (count := 3) (qR33_114 next) pR33_111

private noncomputable def vR33_108 : Nat :=
  fastBlock! R 23500 66 3 3 108 3 vR33_111

private theorem pR33_108 :
    Nodes.pack ((R.drop 108).take 3) 23500 66 3 3 vR33_111 = vR33_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_108 (next : Nodes.pack (R.drop 140) 23500 66 3 3 0 = vR33_140) : Nodes.pack (R.drop 108) 23500 66 3 3 0 = vR33_108 :=
  Nodes.suffix (start := 108) (count := 3) (qR33_111 next) pR33_108

private noncomputable def vR33_105 : Nat :=
  fastBlock! R 23500 66 3 3 105 3 vR33_108

private theorem pR33_105 :
    Nodes.pack ((R.drop 105).take 3) 23500 66 3 3 vR33_108 = vR33_105 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_105 (next : Nodes.pack (R.drop 140) 23500 66 3 3 0 = vR33_140) : Nodes.pack (R.drop 105) 23500 66 3 3 0 = vR33_105 :=
  Nodes.suffix (start := 105) (count := 3) (qR33_108 next) pR33_105

private noncomputable def vR33_102 : Nat :=
  fastBlock! R 23500 66 3 3 102 3 vR33_105

private theorem pR33_102 :
    Nodes.pack ((R.drop 102).take 3) 23500 66 3 3 vR33_105 = vR33_102 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_102 (next : Nodes.pack (R.drop 140) 23500 66 3 3 0 = vR33_140) : Nodes.pack (R.drop 102) 23500 66 3 3 0 = vR33_102 :=
  Nodes.suffix (start := 102) (count := 3) (qR33_105 next) pR33_102

private noncomputable def vR33_99 : Nat :=
  fastBlock! R 23500 66 3 3 99 3 vR33_102

private theorem pR33_99 :
    Nodes.pack ((R.drop 99).take 3) 23500 66 3 3 vR33_102 = vR33_99 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_99 (next : Nodes.pack (R.drop 140) 23500 66 3 3 0 = vR33_140) : Nodes.pack (R.drop 99) 23500 66 3 3 0 = vR33_99 :=
  Nodes.suffix (start := 99) (count := 3) (qR33_102 next) pR33_99

private noncomputable def vR33_96 : Nat :=
  fastBlock! R 23500 66 3 3 96 3 vR33_99

private theorem pR33_96 :
    Nodes.pack ((R.drop 96).take 3) 23500 66 3 3 vR33_99 = vR33_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_96 (next : Nodes.pack (R.drop 140) 23500 66 3 3 0 = vR33_140) : Nodes.pack (R.drop 96) 23500 66 3 3 0 = vR33_96 :=
  Nodes.suffix (start := 96) (count := 3) (qR33_99 next) pR33_96

private theorem pR33_93 :
    Nodes.pack ((R.drop 93).take 3) 23500 66 3 3 vR33_96 = vR33_93 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR33_93 (next : Nodes.pack (R.drop 140) 23500 66 3 3 0 = vR33_140) : Nodes.pack (R.drop 93) 23500 66 3 3 0 = vR33_93 :=
  Nodes.suffix (start := 93) (count := 3) (qR33_96 next) pR33_93

end Erdos699.Peaks.Eight.Ord0143.P232
