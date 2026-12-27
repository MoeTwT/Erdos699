module

public import Erdos699.EightOrd0143Poly232BR3T3PEdges

/-!
# Rows 93 through 139 for form B, table P, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP33_138 : Nat :=
  fastBlock! P 23500 66 3 3 138 2 vP33_140

private theorem pP33_138 :
    Nodes.pack ((P.drop 138).take 2) 23500 66 3 3 vP33_140 = vP33_138 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_138 (next : Nodes.pack (P.drop 140) 23500 66 3 3 0 = vP33_140) : Nodes.pack (P.drop 138) 23500 66 3 3 0 = vP33_138 :=
  Nodes.suffix (start := 138) (count := 2) next pP33_138

private noncomputable def vP33_135 : Nat :=
  fastBlock! P 23500 66 3 3 135 3 vP33_138

private theorem pP33_135 :
    Nodes.pack ((P.drop 135).take 3) 23500 66 3 3 vP33_138 = vP33_135 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_135 (next : Nodes.pack (P.drop 140) 23500 66 3 3 0 = vP33_140) : Nodes.pack (P.drop 135) 23500 66 3 3 0 = vP33_135 :=
  Nodes.suffix (start := 135) (count := 3) (qP33_138 next) pP33_135

private noncomputable def vP33_132 : Nat :=
  fastBlock! P 23500 66 3 3 132 3 vP33_135

private theorem pP33_132 :
    Nodes.pack ((P.drop 132).take 3) 23500 66 3 3 vP33_135 = vP33_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_132 (next : Nodes.pack (P.drop 140) 23500 66 3 3 0 = vP33_140) : Nodes.pack (P.drop 132) 23500 66 3 3 0 = vP33_132 :=
  Nodes.suffix (start := 132) (count := 3) (qP33_135 next) pP33_132

private noncomputable def vP33_129 : Nat :=
  fastBlock! P 23500 66 3 3 129 3 vP33_132

private theorem pP33_129 :
    Nodes.pack ((P.drop 129).take 3) 23500 66 3 3 vP33_132 = vP33_129 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_129 (next : Nodes.pack (P.drop 140) 23500 66 3 3 0 = vP33_140) : Nodes.pack (P.drop 129) 23500 66 3 3 0 = vP33_129 :=
  Nodes.suffix (start := 129) (count := 3) (qP33_132 next) pP33_129

private noncomputable def vP33_126 : Nat :=
  fastBlock! P 23500 66 3 3 126 3 vP33_129

private theorem pP33_126 :
    Nodes.pack ((P.drop 126).take 3) 23500 66 3 3 vP33_129 = vP33_126 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_126 (next : Nodes.pack (P.drop 140) 23500 66 3 3 0 = vP33_140) : Nodes.pack (P.drop 126) 23500 66 3 3 0 = vP33_126 :=
  Nodes.suffix (start := 126) (count := 3) (qP33_129 next) pP33_126

private noncomputable def vP33_123 : Nat :=
  fastBlock! P 23500 66 3 3 123 3 vP33_126

private theorem pP33_123 :
    Nodes.pack ((P.drop 123).take 3) 23500 66 3 3 vP33_126 = vP33_123 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_123 (next : Nodes.pack (P.drop 140) 23500 66 3 3 0 = vP33_140) : Nodes.pack (P.drop 123) 23500 66 3 3 0 = vP33_123 :=
  Nodes.suffix (start := 123) (count := 3) (qP33_126 next) pP33_123

private noncomputable def vP33_120 : Nat :=
  fastBlock! P 23500 66 3 3 120 3 vP33_123

private theorem pP33_120 :
    Nodes.pack ((P.drop 120).take 3) 23500 66 3 3 vP33_123 = vP33_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_120 (next : Nodes.pack (P.drop 140) 23500 66 3 3 0 = vP33_140) : Nodes.pack (P.drop 120) 23500 66 3 3 0 = vP33_120 :=
  Nodes.suffix (start := 120) (count := 3) (qP33_123 next) pP33_120

private noncomputable def vP33_117 : Nat :=
  fastBlock! P 23500 66 3 3 117 3 vP33_120

private theorem pP33_117 :
    Nodes.pack ((P.drop 117).take 3) 23500 66 3 3 vP33_120 = vP33_117 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_117 (next : Nodes.pack (P.drop 140) 23500 66 3 3 0 = vP33_140) : Nodes.pack (P.drop 117) 23500 66 3 3 0 = vP33_117 :=
  Nodes.suffix (start := 117) (count := 3) (qP33_120 next) pP33_117

private noncomputable def vP33_114 : Nat :=
  fastBlock! P 23500 66 3 3 114 3 vP33_117

private theorem pP33_114 :
    Nodes.pack ((P.drop 114).take 3) 23500 66 3 3 vP33_117 = vP33_114 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_114 (next : Nodes.pack (P.drop 140) 23500 66 3 3 0 = vP33_140) : Nodes.pack (P.drop 114) 23500 66 3 3 0 = vP33_114 :=
  Nodes.suffix (start := 114) (count := 3) (qP33_117 next) pP33_114

private noncomputable def vP33_111 : Nat :=
  fastBlock! P 23500 66 3 3 111 3 vP33_114

private theorem pP33_111 :
    Nodes.pack ((P.drop 111).take 3) 23500 66 3 3 vP33_114 = vP33_111 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_111 (next : Nodes.pack (P.drop 140) 23500 66 3 3 0 = vP33_140) : Nodes.pack (P.drop 111) 23500 66 3 3 0 = vP33_111 :=
  Nodes.suffix (start := 111) (count := 3) (qP33_114 next) pP33_111

private noncomputable def vP33_108 : Nat :=
  fastBlock! P 23500 66 3 3 108 3 vP33_111

private theorem pP33_108 :
    Nodes.pack ((P.drop 108).take 3) 23500 66 3 3 vP33_111 = vP33_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_108 (next : Nodes.pack (P.drop 140) 23500 66 3 3 0 = vP33_140) : Nodes.pack (P.drop 108) 23500 66 3 3 0 = vP33_108 :=
  Nodes.suffix (start := 108) (count := 3) (qP33_111 next) pP33_108

private noncomputable def vP33_105 : Nat :=
  fastBlock! P 23500 66 3 3 105 3 vP33_108

private theorem pP33_105 :
    Nodes.pack ((P.drop 105).take 3) 23500 66 3 3 vP33_108 = vP33_105 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_105 (next : Nodes.pack (P.drop 140) 23500 66 3 3 0 = vP33_140) : Nodes.pack (P.drop 105) 23500 66 3 3 0 = vP33_105 :=
  Nodes.suffix (start := 105) (count := 3) (qP33_108 next) pP33_105

private noncomputable def vP33_102 : Nat :=
  fastBlock! P 23500 66 3 3 102 3 vP33_105

private theorem pP33_102 :
    Nodes.pack ((P.drop 102).take 3) 23500 66 3 3 vP33_105 = vP33_102 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_102 (next : Nodes.pack (P.drop 140) 23500 66 3 3 0 = vP33_140) : Nodes.pack (P.drop 102) 23500 66 3 3 0 = vP33_102 :=
  Nodes.suffix (start := 102) (count := 3) (qP33_105 next) pP33_102

private noncomputable def vP33_99 : Nat :=
  fastBlock! P 23500 66 3 3 99 3 vP33_102

private theorem pP33_99 :
    Nodes.pack ((P.drop 99).take 3) 23500 66 3 3 vP33_102 = vP33_99 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_99 (next : Nodes.pack (P.drop 140) 23500 66 3 3 0 = vP33_140) : Nodes.pack (P.drop 99) 23500 66 3 3 0 = vP33_99 :=
  Nodes.suffix (start := 99) (count := 3) (qP33_102 next) pP33_99

private noncomputable def vP33_96 : Nat :=
  fastBlock! P 23500 66 3 3 96 3 vP33_99

private theorem pP33_96 :
    Nodes.pack ((P.drop 96).take 3) 23500 66 3 3 vP33_99 = vP33_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_96 (next : Nodes.pack (P.drop 140) 23500 66 3 3 0 = vP33_140) : Nodes.pack (P.drop 96) 23500 66 3 3 0 = vP33_96 :=
  Nodes.suffix (start := 96) (count := 3) (qP33_99 next) pP33_96

private theorem pP33_93 :
    Nodes.pack ((P.drop 93).take 3) 23500 66 3 3 vP33_96 = vP33_93 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP33_93 (next : Nodes.pack (P.drop 140) 23500 66 3 3 0 = vP33_140) : Nodes.pack (P.drop 93) 23500 66 3 3 0 = vP33_93 :=
  Nodes.suffix (start := 93) (count := 3) (qP33_96 next) pP33_93

end Erdos699.Peaks.Eight.Ord0143.P232
