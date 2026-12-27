module

public import Erdos699.EightOrd0143Poly232AR2T3REdges

/-!
# Rows 116 through 174 for form A, table R, point (2, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR23_172 : Nat :=
  fastBlock! R 23500 52 2 3 172 3 vR23_175

private theorem pR23_172 :
    Nodes.pack ((R.drop 172).take 3) 23500 52 2 3 vR23_175 = vR23_172 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_172 (next : Nodes.pack (R.drop 175) 23500 52 2 3 0 = vR23_175) : Nodes.pack (R.drop 172) 23500 52 2 3 0 = vR23_172 :=
  Nodes.suffix (start := 172) (count := 3) next pR23_172

private noncomputable def vR23_168 : Nat :=
  fastBlock! R 23500 52 2 3 168 4 vR23_172

private theorem pR23_168 :
    Nodes.pack ((R.drop 168).take 4) 23500 52 2 3 vR23_172 = vR23_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_168 (next : Nodes.pack (R.drop 175) 23500 52 2 3 0 = vR23_175) : Nodes.pack (R.drop 168) 23500 52 2 3 0 = vR23_168 :=
  Nodes.suffix (start := 168) (count := 4) (qR23_172 next) pR23_168

private noncomputable def vR23_164 : Nat :=
  fastBlock! R 23500 52 2 3 164 4 vR23_168

private theorem pR23_164 :
    Nodes.pack ((R.drop 164).take 4) 23500 52 2 3 vR23_168 = vR23_164 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_164 (next : Nodes.pack (R.drop 175) 23500 52 2 3 0 = vR23_175) : Nodes.pack (R.drop 164) 23500 52 2 3 0 = vR23_164 :=
  Nodes.suffix (start := 164) (count := 4) (qR23_168 next) pR23_164

private noncomputable def vR23_160 : Nat :=
  fastBlock! R 23500 52 2 3 160 4 vR23_164

private theorem pR23_160 :
    Nodes.pack ((R.drop 160).take 4) 23500 52 2 3 vR23_164 = vR23_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_160 (next : Nodes.pack (R.drop 175) 23500 52 2 3 0 = vR23_175) : Nodes.pack (R.drop 160) 23500 52 2 3 0 = vR23_160 :=
  Nodes.suffix (start := 160) (count := 4) (qR23_164 next) pR23_160

private noncomputable def vR23_156 : Nat :=
  fastBlock! R 23500 52 2 3 156 4 vR23_160

private theorem pR23_156 :
    Nodes.pack ((R.drop 156).take 4) 23500 52 2 3 vR23_160 = vR23_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_156 (next : Nodes.pack (R.drop 175) 23500 52 2 3 0 = vR23_175) : Nodes.pack (R.drop 156) 23500 52 2 3 0 = vR23_156 :=
  Nodes.suffix (start := 156) (count := 4) (qR23_160 next) pR23_156

private noncomputable def vR23_152 : Nat :=
  fastBlock! R 23500 52 2 3 152 4 vR23_156

private theorem pR23_152 :
    Nodes.pack ((R.drop 152).take 4) 23500 52 2 3 vR23_156 = vR23_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_152 (next : Nodes.pack (R.drop 175) 23500 52 2 3 0 = vR23_175) : Nodes.pack (R.drop 152) 23500 52 2 3 0 = vR23_152 :=
  Nodes.suffix (start := 152) (count := 4) (qR23_156 next) pR23_152

private noncomputable def vR23_148 : Nat :=
  fastBlock! R 23500 52 2 3 148 4 vR23_152

private theorem pR23_148 :
    Nodes.pack ((R.drop 148).take 4) 23500 52 2 3 vR23_152 = vR23_148 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_148 (next : Nodes.pack (R.drop 175) 23500 52 2 3 0 = vR23_175) : Nodes.pack (R.drop 148) 23500 52 2 3 0 = vR23_148 :=
  Nodes.suffix (start := 148) (count := 4) (qR23_152 next) pR23_148

private noncomputable def vR23_144 : Nat :=
  fastBlock! R 23500 52 2 3 144 4 vR23_148

private theorem pR23_144 :
    Nodes.pack ((R.drop 144).take 4) 23500 52 2 3 vR23_148 = vR23_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_144 (next : Nodes.pack (R.drop 175) 23500 52 2 3 0 = vR23_175) : Nodes.pack (R.drop 144) 23500 52 2 3 0 = vR23_144 :=
  Nodes.suffix (start := 144) (count := 4) (qR23_148 next) pR23_144

private noncomputable def vR23_140 : Nat :=
  fastBlock! R 23500 52 2 3 140 4 vR23_144

private theorem pR23_140 :
    Nodes.pack ((R.drop 140).take 4) 23500 52 2 3 vR23_144 = vR23_140 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_140 (next : Nodes.pack (R.drop 175) 23500 52 2 3 0 = vR23_175) : Nodes.pack (R.drop 140) 23500 52 2 3 0 = vR23_140 :=
  Nodes.suffix (start := 140) (count := 4) (qR23_144 next) pR23_140

private noncomputable def vR23_136 : Nat :=
  fastBlock! R 23500 52 2 3 136 4 vR23_140

private theorem pR23_136 :
    Nodes.pack ((R.drop 136).take 4) 23500 52 2 3 vR23_140 = vR23_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_136 (next : Nodes.pack (R.drop 175) 23500 52 2 3 0 = vR23_175) : Nodes.pack (R.drop 136) 23500 52 2 3 0 = vR23_136 :=
  Nodes.suffix (start := 136) (count := 4) (qR23_140 next) pR23_136

private noncomputable def vR23_132 : Nat :=
  fastBlock! R 23500 52 2 3 132 4 vR23_136

private theorem pR23_132 :
    Nodes.pack ((R.drop 132).take 4) 23500 52 2 3 vR23_136 = vR23_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_132 (next : Nodes.pack (R.drop 175) 23500 52 2 3 0 = vR23_175) : Nodes.pack (R.drop 132) 23500 52 2 3 0 = vR23_132 :=
  Nodes.suffix (start := 132) (count := 4) (qR23_136 next) pR23_132

private noncomputable def vR23_128 : Nat :=
  fastBlock! R 23500 52 2 3 128 4 vR23_132

private theorem pR23_128 :
    Nodes.pack ((R.drop 128).take 4) 23500 52 2 3 vR23_132 = vR23_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_128 (next : Nodes.pack (R.drop 175) 23500 52 2 3 0 = vR23_175) : Nodes.pack (R.drop 128) 23500 52 2 3 0 = vR23_128 :=
  Nodes.suffix (start := 128) (count := 4) (qR23_132 next) pR23_128

private noncomputable def vR23_124 : Nat :=
  fastBlock! R 23500 52 2 3 124 4 vR23_128

private theorem pR23_124 :
    Nodes.pack ((R.drop 124).take 4) 23500 52 2 3 vR23_128 = vR23_124 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_124 (next : Nodes.pack (R.drop 175) 23500 52 2 3 0 = vR23_175) : Nodes.pack (R.drop 124) 23500 52 2 3 0 = vR23_124 :=
  Nodes.suffix (start := 124) (count := 4) (qR23_128 next) pR23_124

private noncomputable def vR23_120 : Nat :=
  fastBlock! R 23500 52 2 3 120 4 vR23_124

private theorem pR23_120 :
    Nodes.pack ((R.drop 120).take 4) 23500 52 2 3 vR23_124 = vR23_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_120 (next : Nodes.pack (R.drop 175) 23500 52 2 3 0 = vR23_175) : Nodes.pack (R.drop 120) 23500 52 2 3 0 = vR23_120 :=
  Nodes.suffix (start := 120) (count := 4) (qR23_124 next) pR23_120

private theorem pR23_116 :
    Nodes.pack ((R.drop 116).take 4) 23500 52 2 3 vR23_120 = vR23_116 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR23_116 (next : Nodes.pack (R.drop 175) 23500 52 2 3 0 = vR23_175) : Nodes.pack (R.drop 116) 23500 52 2 3 0 = vR23_116 :=
  Nodes.suffix (start := 116) (count := 4) (qR23_120 next) pR23_116

end Erdos699.Peaks.Eight.Ord0143.P232
