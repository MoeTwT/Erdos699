module

public import Erdos699.EightOrd0143Poly232AR3T4REdges

/-!
# Rows 116 through 174 for form A, table R, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR34_172 : Nat :=
  fastBlock! R 23500 58 3 4 172 3 vR34_175

private theorem pR34_172 :
    Nodes.pack ((R.drop 172).take 3) 23500 58 3 4 vR34_175 = vR34_172 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_172 (next : Nodes.pack (R.drop 175) 23500 58 3 4 0 = vR34_175) : Nodes.pack (R.drop 172) 23500 58 3 4 0 = vR34_172 :=
  Nodes.suffix (start := 172) (count := 3) next pR34_172

private noncomputable def vR34_168 : Nat :=
  fastBlock! R 23500 58 3 4 168 4 vR34_172

private theorem pR34_168 :
    Nodes.pack ((R.drop 168).take 4) 23500 58 3 4 vR34_172 = vR34_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_168 (next : Nodes.pack (R.drop 175) 23500 58 3 4 0 = vR34_175) : Nodes.pack (R.drop 168) 23500 58 3 4 0 = vR34_168 :=
  Nodes.suffix (start := 168) (count := 4) (qR34_172 next) pR34_168

private noncomputable def vR34_164 : Nat :=
  fastBlock! R 23500 58 3 4 164 4 vR34_168

private theorem pR34_164 :
    Nodes.pack ((R.drop 164).take 4) 23500 58 3 4 vR34_168 = vR34_164 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_164 (next : Nodes.pack (R.drop 175) 23500 58 3 4 0 = vR34_175) : Nodes.pack (R.drop 164) 23500 58 3 4 0 = vR34_164 :=
  Nodes.suffix (start := 164) (count := 4) (qR34_168 next) pR34_164

private noncomputable def vR34_160 : Nat :=
  fastBlock! R 23500 58 3 4 160 4 vR34_164

private theorem pR34_160 :
    Nodes.pack ((R.drop 160).take 4) 23500 58 3 4 vR34_164 = vR34_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_160 (next : Nodes.pack (R.drop 175) 23500 58 3 4 0 = vR34_175) : Nodes.pack (R.drop 160) 23500 58 3 4 0 = vR34_160 :=
  Nodes.suffix (start := 160) (count := 4) (qR34_164 next) pR34_160

private noncomputable def vR34_156 : Nat :=
  fastBlock! R 23500 58 3 4 156 4 vR34_160

private theorem pR34_156 :
    Nodes.pack ((R.drop 156).take 4) 23500 58 3 4 vR34_160 = vR34_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_156 (next : Nodes.pack (R.drop 175) 23500 58 3 4 0 = vR34_175) : Nodes.pack (R.drop 156) 23500 58 3 4 0 = vR34_156 :=
  Nodes.suffix (start := 156) (count := 4) (qR34_160 next) pR34_156

private noncomputable def vR34_152 : Nat :=
  fastBlock! R 23500 58 3 4 152 4 vR34_156

private theorem pR34_152 :
    Nodes.pack ((R.drop 152).take 4) 23500 58 3 4 vR34_156 = vR34_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_152 (next : Nodes.pack (R.drop 175) 23500 58 3 4 0 = vR34_175) : Nodes.pack (R.drop 152) 23500 58 3 4 0 = vR34_152 :=
  Nodes.suffix (start := 152) (count := 4) (qR34_156 next) pR34_152

private noncomputable def vR34_148 : Nat :=
  fastBlock! R 23500 58 3 4 148 4 vR34_152

private theorem pR34_148 :
    Nodes.pack ((R.drop 148).take 4) 23500 58 3 4 vR34_152 = vR34_148 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_148 (next : Nodes.pack (R.drop 175) 23500 58 3 4 0 = vR34_175) : Nodes.pack (R.drop 148) 23500 58 3 4 0 = vR34_148 :=
  Nodes.suffix (start := 148) (count := 4) (qR34_152 next) pR34_148

private noncomputable def vR34_144 : Nat :=
  fastBlock! R 23500 58 3 4 144 4 vR34_148

private theorem pR34_144 :
    Nodes.pack ((R.drop 144).take 4) 23500 58 3 4 vR34_148 = vR34_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_144 (next : Nodes.pack (R.drop 175) 23500 58 3 4 0 = vR34_175) : Nodes.pack (R.drop 144) 23500 58 3 4 0 = vR34_144 :=
  Nodes.suffix (start := 144) (count := 4) (qR34_148 next) pR34_144

private noncomputable def vR34_140 : Nat :=
  fastBlock! R 23500 58 3 4 140 4 vR34_144

private theorem pR34_140 :
    Nodes.pack ((R.drop 140).take 4) 23500 58 3 4 vR34_144 = vR34_140 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_140 (next : Nodes.pack (R.drop 175) 23500 58 3 4 0 = vR34_175) : Nodes.pack (R.drop 140) 23500 58 3 4 0 = vR34_140 :=
  Nodes.suffix (start := 140) (count := 4) (qR34_144 next) pR34_140

private noncomputable def vR34_136 : Nat :=
  fastBlock! R 23500 58 3 4 136 4 vR34_140

private theorem pR34_136 :
    Nodes.pack ((R.drop 136).take 4) 23500 58 3 4 vR34_140 = vR34_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_136 (next : Nodes.pack (R.drop 175) 23500 58 3 4 0 = vR34_175) : Nodes.pack (R.drop 136) 23500 58 3 4 0 = vR34_136 :=
  Nodes.suffix (start := 136) (count := 4) (qR34_140 next) pR34_136

private noncomputable def vR34_132 : Nat :=
  fastBlock! R 23500 58 3 4 132 4 vR34_136

private theorem pR34_132 :
    Nodes.pack ((R.drop 132).take 4) 23500 58 3 4 vR34_136 = vR34_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_132 (next : Nodes.pack (R.drop 175) 23500 58 3 4 0 = vR34_175) : Nodes.pack (R.drop 132) 23500 58 3 4 0 = vR34_132 :=
  Nodes.suffix (start := 132) (count := 4) (qR34_136 next) pR34_132

private noncomputable def vR34_128 : Nat :=
  fastBlock! R 23500 58 3 4 128 4 vR34_132

private theorem pR34_128 :
    Nodes.pack ((R.drop 128).take 4) 23500 58 3 4 vR34_132 = vR34_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_128 (next : Nodes.pack (R.drop 175) 23500 58 3 4 0 = vR34_175) : Nodes.pack (R.drop 128) 23500 58 3 4 0 = vR34_128 :=
  Nodes.suffix (start := 128) (count := 4) (qR34_132 next) pR34_128

private noncomputable def vR34_124 : Nat :=
  fastBlock! R 23500 58 3 4 124 4 vR34_128

private theorem pR34_124 :
    Nodes.pack ((R.drop 124).take 4) 23500 58 3 4 vR34_128 = vR34_124 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_124 (next : Nodes.pack (R.drop 175) 23500 58 3 4 0 = vR34_175) : Nodes.pack (R.drop 124) 23500 58 3 4 0 = vR34_124 :=
  Nodes.suffix (start := 124) (count := 4) (qR34_128 next) pR34_124

private noncomputable def vR34_120 : Nat :=
  fastBlock! R 23500 58 3 4 120 4 vR34_124

private theorem pR34_120 :
    Nodes.pack ((R.drop 120).take 4) 23500 58 3 4 vR34_124 = vR34_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_120 (next : Nodes.pack (R.drop 175) 23500 58 3 4 0 = vR34_175) : Nodes.pack (R.drop 120) 23500 58 3 4 0 = vR34_120 :=
  Nodes.suffix (start := 120) (count := 4) (qR34_124 next) pR34_120

private theorem pR34_116 :
    Nodes.pack ((R.drop 116).take 4) 23500 58 3 4 vR34_120 = vR34_116 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR34_116 (next : Nodes.pack (R.drop 175) 23500 58 3 4 0 = vR34_175) : Nodes.pack (R.drop 116) 23500 58 3 4 0 = vR34_116 :=
  Nodes.suffix (start := 116) (count := 4) (qR34_120 next) pR34_116

end Erdos699.Peaks.Eight.Ord0143.P232
