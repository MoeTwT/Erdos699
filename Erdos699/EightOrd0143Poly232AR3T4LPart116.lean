module

public import Erdos699.EightOrd0143Poly232AR3T4LEdges

/-!
# Rows 116 through 174 for form A, table L, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL34_172 : Nat :=
  fastBlock! L 23500 58 3 4 172 3 vL34_175

private theorem pL34_172 :
    Nodes.pack ((L.drop 172).take 3) 23500 58 3 4 vL34_175 = vL34_172 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_172 (next : Nodes.pack (L.drop 175) 23500 58 3 4 0 = vL34_175) : Nodes.pack (L.drop 172) 23500 58 3 4 0 = vL34_172 :=
  Nodes.suffix (start := 172) (count := 3) next pL34_172

private noncomputable def vL34_168 : Nat :=
  fastBlock! L 23500 58 3 4 168 4 vL34_172

private theorem pL34_168 :
    Nodes.pack ((L.drop 168).take 4) 23500 58 3 4 vL34_172 = vL34_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_168 (next : Nodes.pack (L.drop 175) 23500 58 3 4 0 = vL34_175) : Nodes.pack (L.drop 168) 23500 58 3 4 0 = vL34_168 :=
  Nodes.suffix (start := 168) (count := 4) (qL34_172 next) pL34_168

private noncomputable def vL34_164 : Nat :=
  fastBlock! L 23500 58 3 4 164 4 vL34_168

private theorem pL34_164 :
    Nodes.pack ((L.drop 164).take 4) 23500 58 3 4 vL34_168 = vL34_164 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_164 (next : Nodes.pack (L.drop 175) 23500 58 3 4 0 = vL34_175) : Nodes.pack (L.drop 164) 23500 58 3 4 0 = vL34_164 :=
  Nodes.suffix (start := 164) (count := 4) (qL34_168 next) pL34_164

private noncomputable def vL34_160 : Nat :=
  fastBlock! L 23500 58 3 4 160 4 vL34_164

private theorem pL34_160 :
    Nodes.pack ((L.drop 160).take 4) 23500 58 3 4 vL34_164 = vL34_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_160 (next : Nodes.pack (L.drop 175) 23500 58 3 4 0 = vL34_175) : Nodes.pack (L.drop 160) 23500 58 3 4 0 = vL34_160 :=
  Nodes.suffix (start := 160) (count := 4) (qL34_164 next) pL34_160

private noncomputable def vL34_156 : Nat :=
  fastBlock! L 23500 58 3 4 156 4 vL34_160

private theorem pL34_156 :
    Nodes.pack ((L.drop 156).take 4) 23500 58 3 4 vL34_160 = vL34_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_156 (next : Nodes.pack (L.drop 175) 23500 58 3 4 0 = vL34_175) : Nodes.pack (L.drop 156) 23500 58 3 4 0 = vL34_156 :=
  Nodes.suffix (start := 156) (count := 4) (qL34_160 next) pL34_156

private noncomputable def vL34_152 : Nat :=
  fastBlock! L 23500 58 3 4 152 4 vL34_156

private theorem pL34_152 :
    Nodes.pack ((L.drop 152).take 4) 23500 58 3 4 vL34_156 = vL34_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_152 (next : Nodes.pack (L.drop 175) 23500 58 3 4 0 = vL34_175) : Nodes.pack (L.drop 152) 23500 58 3 4 0 = vL34_152 :=
  Nodes.suffix (start := 152) (count := 4) (qL34_156 next) pL34_152

private noncomputable def vL34_148 : Nat :=
  fastBlock! L 23500 58 3 4 148 4 vL34_152

private theorem pL34_148 :
    Nodes.pack ((L.drop 148).take 4) 23500 58 3 4 vL34_152 = vL34_148 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_148 (next : Nodes.pack (L.drop 175) 23500 58 3 4 0 = vL34_175) : Nodes.pack (L.drop 148) 23500 58 3 4 0 = vL34_148 :=
  Nodes.suffix (start := 148) (count := 4) (qL34_152 next) pL34_148

private noncomputable def vL34_144 : Nat :=
  fastBlock! L 23500 58 3 4 144 4 vL34_148

private theorem pL34_144 :
    Nodes.pack ((L.drop 144).take 4) 23500 58 3 4 vL34_148 = vL34_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_144 (next : Nodes.pack (L.drop 175) 23500 58 3 4 0 = vL34_175) : Nodes.pack (L.drop 144) 23500 58 3 4 0 = vL34_144 :=
  Nodes.suffix (start := 144) (count := 4) (qL34_148 next) pL34_144

private noncomputable def vL34_140 : Nat :=
  fastBlock! L 23500 58 3 4 140 4 vL34_144

private theorem pL34_140 :
    Nodes.pack ((L.drop 140).take 4) 23500 58 3 4 vL34_144 = vL34_140 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_140 (next : Nodes.pack (L.drop 175) 23500 58 3 4 0 = vL34_175) : Nodes.pack (L.drop 140) 23500 58 3 4 0 = vL34_140 :=
  Nodes.suffix (start := 140) (count := 4) (qL34_144 next) pL34_140

private noncomputable def vL34_136 : Nat :=
  fastBlock! L 23500 58 3 4 136 4 vL34_140

private theorem pL34_136 :
    Nodes.pack ((L.drop 136).take 4) 23500 58 3 4 vL34_140 = vL34_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_136 (next : Nodes.pack (L.drop 175) 23500 58 3 4 0 = vL34_175) : Nodes.pack (L.drop 136) 23500 58 3 4 0 = vL34_136 :=
  Nodes.suffix (start := 136) (count := 4) (qL34_140 next) pL34_136

private noncomputable def vL34_132 : Nat :=
  fastBlock! L 23500 58 3 4 132 4 vL34_136

private theorem pL34_132 :
    Nodes.pack ((L.drop 132).take 4) 23500 58 3 4 vL34_136 = vL34_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_132 (next : Nodes.pack (L.drop 175) 23500 58 3 4 0 = vL34_175) : Nodes.pack (L.drop 132) 23500 58 3 4 0 = vL34_132 :=
  Nodes.suffix (start := 132) (count := 4) (qL34_136 next) pL34_132

private noncomputable def vL34_128 : Nat :=
  fastBlock! L 23500 58 3 4 128 4 vL34_132

private theorem pL34_128 :
    Nodes.pack ((L.drop 128).take 4) 23500 58 3 4 vL34_132 = vL34_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_128 (next : Nodes.pack (L.drop 175) 23500 58 3 4 0 = vL34_175) : Nodes.pack (L.drop 128) 23500 58 3 4 0 = vL34_128 :=
  Nodes.suffix (start := 128) (count := 4) (qL34_132 next) pL34_128

private noncomputable def vL34_124 : Nat :=
  fastBlock! L 23500 58 3 4 124 4 vL34_128

private theorem pL34_124 :
    Nodes.pack ((L.drop 124).take 4) 23500 58 3 4 vL34_128 = vL34_124 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_124 (next : Nodes.pack (L.drop 175) 23500 58 3 4 0 = vL34_175) : Nodes.pack (L.drop 124) 23500 58 3 4 0 = vL34_124 :=
  Nodes.suffix (start := 124) (count := 4) (qL34_128 next) pL34_124

private noncomputable def vL34_120 : Nat :=
  fastBlock! L 23500 58 3 4 120 4 vL34_124

private theorem pL34_120 :
    Nodes.pack ((L.drop 120).take 4) 23500 58 3 4 vL34_124 = vL34_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_120 (next : Nodes.pack (L.drop 175) 23500 58 3 4 0 = vL34_175) : Nodes.pack (L.drop 120) 23500 58 3 4 0 = vL34_120 :=
  Nodes.suffix (start := 120) (count := 4) (qL34_124 next) pL34_120

private theorem pL34_116 :
    Nodes.pack ((L.drop 116).take 4) 23500 58 3 4 vL34_120 = vL34_116 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL34_116 (next : Nodes.pack (L.drop 175) 23500 58 3 4 0 = vL34_175) : Nodes.pack (L.drop 116) 23500 58 3 4 0 = vL34_116 :=
  Nodes.suffix (start := 116) (count := 4) (qL34_120 next) pL34_116

end Erdos699.Peaks.Eight.Ord0143.P232
