module

public import Erdos699.EightOrd0143Poly232AR2T3LEdges

/-!
# Rows 116 through 174 for form A, table L, point (2, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL23_172 : Nat :=
  fastBlock! L 23500 52 2 3 172 3 vL23_175

private theorem pL23_172 :
    Nodes.pack ((L.drop 172).take 3) 23500 52 2 3 vL23_175 = vL23_172 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_172 (next : Nodes.pack (L.drop 175) 23500 52 2 3 0 = vL23_175) : Nodes.pack (L.drop 172) 23500 52 2 3 0 = vL23_172 :=
  Nodes.suffix (start := 172) (count := 3) next pL23_172

private noncomputable def vL23_168 : Nat :=
  fastBlock! L 23500 52 2 3 168 4 vL23_172

private theorem pL23_168 :
    Nodes.pack ((L.drop 168).take 4) 23500 52 2 3 vL23_172 = vL23_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_168 (next : Nodes.pack (L.drop 175) 23500 52 2 3 0 = vL23_175) : Nodes.pack (L.drop 168) 23500 52 2 3 0 = vL23_168 :=
  Nodes.suffix (start := 168) (count := 4) (qL23_172 next) pL23_168

private noncomputable def vL23_164 : Nat :=
  fastBlock! L 23500 52 2 3 164 4 vL23_168

private theorem pL23_164 :
    Nodes.pack ((L.drop 164).take 4) 23500 52 2 3 vL23_168 = vL23_164 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_164 (next : Nodes.pack (L.drop 175) 23500 52 2 3 0 = vL23_175) : Nodes.pack (L.drop 164) 23500 52 2 3 0 = vL23_164 :=
  Nodes.suffix (start := 164) (count := 4) (qL23_168 next) pL23_164

private noncomputable def vL23_160 : Nat :=
  fastBlock! L 23500 52 2 3 160 4 vL23_164

private theorem pL23_160 :
    Nodes.pack ((L.drop 160).take 4) 23500 52 2 3 vL23_164 = vL23_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_160 (next : Nodes.pack (L.drop 175) 23500 52 2 3 0 = vL23_175) : Nodes.pack (L.drop 160) 23500 52 2 3 0 = vL23_160 :=
  Nodes.suffix (start := 160) (count := 4) (qL23_164 next) pL23_160

private noncomputable def vL23_156 : Nat :=
  fastBlock! L 23500 52 2 3 156 4 vL23_160

private theorem pL23_156 :
    Nodes.pack ((L.drop 156).take 4) 23500 52 2 3 vL23_160 = vL23_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_156 (next : Nodes.pack (L.drop 175) 23500 52 2 3 0 = vL23_175) : Nodes.pack (L.drop 156) 23500 52 2 3 0 = vL23_156 :=
  Nodes.suffix (start := 156) (count := 4) (qL23_160 next) pL23_156

private noncomputable def vL23_152 : Nat :=
  fastBlock! L 23500 52 2 3 152 4 vL23_156

private theorem pL23_152 :
    Nodes.pack ((L.drop 152).take 4) 23500 52 2 3 vL23_156 = vL23_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_152 (next : Nodes.pack (L.drop 175) 23500 52 2 3 0 = vL23_175) : Nodes.pack (L.drop 152) 23500 52 2 3 0 = vL23_152 :=
  Nodes.suffix (start := 152) (count := 4) (qL23_156 next) pL23_152

private noncomputable def vL23_148 : Nat :=
  fastBlock! L 23500 52 2 3 148 4 vL23_152

private theorem pL23_148 :
    Nodes.pack ((L.drop 148).take 4) 23500 52 2 3 vL23_152 = vL23_148 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_148 (next : Nodes.pack (L.drop 175) 23500 52 2 3 0 = vL23_175) : Nodes.pack (L.drop 148) 23500 52 2 3 0 = vL23_148 :=
  Nodes.suffix (start := 148) (count := 4) (qL23_152 next) pL23_148

private noncomputable def vL23_144 : Nat :=
  fastBlock! L 23500 52 2 3 144 4 vL23_148

private theorem pL23_144 :
    Nodes.pack ((L.drop 144).take 4) 23500 52 2 3 vL23_148 = vL23_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_144 (next : Nodes.pack (L.drop 175) 23500 52 2 3 0 = vL23_175) : Nodes.pack (L.drop 144) 23500 52 2 3 0 = vL23_144 :=
  Nodes.suffix (start := 144) (count := 4) (qL23_148 next) pL23_144

private noncomputable def vL23_140 : Nat :=
  fastBlock! L 23500 52 2 3 140 4 vL23_144

private theorem pL23_140 :
    Nodes.pack ((L.drop 140).take 4) 23500 52 2 3 vL23_144 = vL23_140 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_140 (next : Nodes.pack (L.drop 175) 23500 52 2 3 0 = vL23_175) : Nodes.pack (L.drop 140) 23500 52 2 3 0 = vL23_140 :=
  Nodes.suffix (start := 140) (count := 4) (qL23_144 next) pL23_140

private noncomputable def vL23_136 : Nat :=
  fastBlock! L 23500 52 2 3 136 4 vL23_140

private theorem pL23_136 :
    Nodes.pack ((L.drop 136).take 4) 23500 52 2 3 vL23_140 = vL23_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_136 (next : Nodes.pack (L.drop 175) 23500 52 2 3 0 = vL23_175) : Nodes.pack (L.drop 136) 23500 52 2 3 0 = vL23_136 :=
  Nodes.suffix (start := 136) (count := 4) (qL23_140 next) pL23_136

private noncomputable def vL23_132 : Nat :=
  fastBlock! L 23500 52 2 3 132 4 vL23_136

private theorem pL23_132 :
    Nodes.pack ((L.drop 132).take 4) 23500 52 2 3 vL23_136 = vL23_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_132 (next : Nodes.pack (L.drop 175) 23500 52 2 3 0 = vL23_175) : Nodes.pack (L.drop 132) 23500 52 2 3 0 = vL23_132 :=
  Nodes.suffix (start := 132) (count := 4) (qL23_136 next) pL23_132

private noncomputable def vL23_128 : Nat :=
  fastBlock! L 23500 52 2 3 128 4 vL23_132

private theorem pL23_128 :
    Nodes.pack ((L.drop 128).take 4) 23500 52 2 3 vL23_132 = vL23_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_128 (next : Nodes.pack (L.drop 175) 23500 52 2 3 0 = vL23_175) : Nodes.pack (L.drop 128) 23500 52 2 3 0 = vL23_128 :=
  Nodes.suffix (start := 128) (count := 4) (qL23_132 next) pL23_128

private noncomputable def vL23_124 : Nat :=
  fastBlock! L 23500 52 2 3 124 4 vL23_128

private theorem pL23_124 :
    Nodes.pack ((L.drop 124).take 4) 23500 52 2 3 vL23_128 = vL23_124 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_124 (next : Nodes.pack (L.drop 175) 23500 52 2 3 0 = vL23_175) : Nodes.pack (L.drop 124) 23500 52 2 3 0 = vL23_124 :=
  Nodes.suffix (start := 124) (count := 4) (qL23_128 next) pL23_124

private noncomputable def vL23_120 : Nat :=
  fastBlock! L 23500 52 2 3 120 4 vL23_124

private theorem pL23_120 :
    Nodes.pack ((L.drop 120).take 4) 23500 52 2 3 vL23_124 = vL23_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_120 (next : Nodes.pack (L.drop 175) 23500 52 2 3 0 = vL23_175) : Nodes.pack (L.drop 120) 23500 52 2 3 0 = vL23_120 :=
  Nodes.suffix (start := 120) (count := 4) (qL23_124 next) pL23_120

private theorem pL23_116 :
    Nodes.pack ((L.drop 116).take 4) 23500 52 2 3 vL23_120 = vL23_116 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL23_116 (next : Nodes.pack (L.drop 175) 23500 52 2 3 0 = vL23_175) : Nodes.pack (L.drop 116) 23500 52 2 3 0 = vL23_116 :=
  Nodes.suffix (start := 116) (count := 4) (qL23_120 next) pL23_116

end Erdos699.Peaks.Eight.Ord0143.P232
