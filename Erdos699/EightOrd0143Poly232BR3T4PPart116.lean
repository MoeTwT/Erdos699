module

public import Erdos699.EightOrd0143Poly232BR3T4PEdges

/-!
# Rows 116 through 174 for form B, table P, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP34_172 : Nat :=
  fastBlock! P 23500 58 3 4 172 3 vP34_175

private theorem pP34_172 :
    Nodes.pack ((P.drop 172).take 3) 23500 58 3 4 vP34_175 = vP34_172 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_172 (next : Nodes.pack (P.drop 175) 23500 58 3 4 0 = vP34_175) : Nodes.pack (P.drop 172) 23500 58 3 4 0 = vP34_172 :=
  Nodes.suffix (start := 172) (count := 3) next pP34_172

private noncomputable def vP34_168 : Nat :=
  fastBlock! P 23500 58 3 4 168 4 vP34_172

private theorem pP34_168 :
    Nodes.pack ((P.drop 168).take 4) 23500 58 3 4 vP34_172 = vP34_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_168 (next : Nodes.pack (P.drop 175) 23500 58 3 4 0 = vP34_175) : Nodes.pack (P.drop 168) 23500 58 3 4 0 = vP34_168 :=
  Nodes.suffix (start := 168) (count := 4) (qP34_172 next) pP34_168

private noncomputable def vP34_164 : Nat :=
  fastBlock! P 23500 58 3 4 164 4 vP34_168

private theorem pP34_164 :
    Nodes.pack ((P.drop 164).take 4) 23500 58 3 4 vP34_168 = vP34_164 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_164 (next : Nodes.pack (P.drop 175) 23500 58 3 4 0 = vP34_175) : Nodes.pack (P.drop 164) 23500 58 3 4 0 = vP34_164 :=
  Nodes.suffix (start := 164) (count := 4) (qP34_168 next) pP34_164

private noncomputable def vP34_160 : Nat :=
  fastBlock! P 23500 58 3 4 160 4 vP34_164

private theorem pP34_160 :
    Nodes.pack ((P.drop 160).take 4) 23500 58 3 4 vP34_164 = vP34_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_160 (next : Nodes.pack (P.drop 175) 23500 58 3 4 0 = vP34_175) : Nodes.pack (P.drop 160) 23500 58 3 4 0 = vP34_160 :=
  Nodes.suffix (start := 160) (count := 4) (qP34_164 next) pP34_160

private noncomputable def vP34_156 : Nat :=
  fastBlock! P 23500 58 3 4 156 4 vP34_160

private theorem pP34_156 :
    Nodes.pack ((P.drop 156).take 4) 23500 58 3 4 vP34_160 = vP34_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_156 (next : Nodes.pack (P.drop 175) 23500 58 3 4 0 = vP34_175) : Nodes.pack (P.drop 156) 23500 58 3 4 0 = vP34_156 :=
  Nodes.suffix (start := 156) (count := 4) (qP34_160 next) pP34_156

private noncomputable def vP34_152 : Nat :=
  fastBlock! P 23500 58 3 4 152 4 vP34_156

private theorem pP34_152 :
    Nodes.pack ((P.drop 152).take 4) 23500 58 3 4 vP34_156 = vP34_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_152 (next : Nodes.pack (P.drop 175) 23500 58 3 4 0 = vP34_175) : Nodes.pack (P.drop 152) 23500 58 3 4 0 = vP34_152 :=
  Nodes.suffix (start := 152) (count := 4) (qP34_156 next) pP34_152

private noncomputable def vP34_148 : Nat :=
  fastBlock! P 23500 58 3 4 148 4 vP34_152

private theorem pP34_148 :
    Nodes.pack ((P.drop 148).take 4) 23500 58 3 4 vP34_152 = vP34_148 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_148 (next : Nodes.pack (P.drop 175) 23500 58 3 4 0 = vP34_175) : Nodes.pack (P.drop 148) 23500 58 3 4 0 = vP34_148 :=
  Nodes.suffix (start := 148) (count := 4) (qP34_152 next) pP34_148

private noncomputable def vP34_144 : Nat :=
  fastBlock! P 23500 58 3 4 144 4 vP34_148

private theorem pP34_144 :
    Nodes.pack ((P.drop 144).take 4) 23500 58 3 4 vP34_148 = vP34_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_144 (next : Nodes.pack (P.drop 175) 23500 58 3 4 0 = vP34_175) : Nodes.pack (P.drop 144) 23500 58 3 4 0 = vP34_144 :=
  Nodes.suffix (start := 144) (count := 4) (qP34_148 next) pP34_144

private noncomputable def vP34_140 : Nat :=
  fastBlock! P 23500 58 3 4 140 4 vP34_144

private theorem pP34_140 :
    Nodes.pack ((P.drop 140).take 4) 23500 58 3 4 vP34_144 = vP34_140 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_140 (next : Nodes.pack (P.drop 175) 23500 58 3 4 0 = vP34_175) : Nodes.pack (P.drop 140) 23500 58 3 4 0 = vP34_140 :=
  Nodes.suffix (start := 140) (count := 4) (qP34_144 next) pP34_140

private noncomputable def vP34_136 : Nat :=
  fastBlock! P 23500 58 3 4 136 4 vP34_140

private theorem pP34_136 :
    Nodes.pack ((P.drop 136).take 4) 23500 58 3 4 vP34_140 = vP34_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_136 (next : Nodes.pack (P.drop 175) 23500 58 3 4 0 = vP34_175) : Nodes.pack (P.drop 136) 23500 58 3 4 0 = vP34_136 :=
  Nodes.suffix (start := 136) (count := 4) (qP34_140 next) pP34_136

private noncomputable def vP34_132 : Nat :=
  fastBlock! P 23500 58 3 4 132 4 vP34_136

private theorem pP34_132 :
    Nodes.pack ((P.drop 132).take 4) 23500 58 3 4 vP34_136 = vP34_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_132 (next : Nodes.pack (P.drop 175) 23500 58 3 4 0 = vP34_175) : Nodes.pack (P.drop 132) 23500 58 3 4 0 = vP34_132 :=
  Nodes.suffix (start := 132) (count := 4) (qP34_136 next) pP34_132

private noncomputable def vP34_128 : Nat :=
  fastBlock! P 23500 58 3 4 128 4 vP34_132

private theorem pP34_128 :
    Nodes.pack ((P.drop 128).take 4) 23500 58 3 4 vP34_132 = vP34_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_128 (next : Nodes.pack (P.drop 175) 23500 58 3 4 0 = vP34_175) : Nodes.pack (P.drop 128) 23500 58 3 4 0 = vP34_128 :=
  Nodes.suffix (start := 128) (count := 4) (qP34_132 next) pP34_128

private noncomputable def vP34_124 : Nat :=
  fastBlock! P 23500 58 3 4 124 4 vP34_128

private theorem pP34_124 :
    Nodes.pack ((P.drop 124).take 4) 23500 58 3 4 vP34_128 = vP34_124 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_124 (next : Nodes.pack (P.drop 175) 23500 58 3 4 0 = vP34_175) : Nodes.pack (P.drop 124) 23500 58 3 4 0 = vP34_124 :=
  Nodes.suffix (start := 124) (count := 4) (qP34_128 next) pP34_124

private noncomputable def vP34_120 : Nat :=
  fastBlock! P 23500 58 3 4 120 4 vP34_124

private theorem pP34_120 :
    Nodes.pack ((P.drop 120).take 4) 23500 58 3 4 vP34_124 = vP34_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_120 (next : Nodes.pack (P.drop 175) 23500 58 3 4 0 = vP34_175) : Nodes.pack (P.drop 120) 23500 58 3 4 0 = vP34_120 :=
  Nodes.suffix (start := 120) (count := 4) (qP34_124 next) pP34_120

private theorem pP34_116 :
    Nodes.pack ((P.drop 116).take 4) 23500 58 3 4 vP34_120 = vP34_116 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP34_116 (next : Nodes.pack (P.drop 175) 23500 58 3 4 0 = vP34_175) : Nodes.pack (P.drop 116) 23500 58 3 4 0 = vP34_116 :=
  Nodes.suffix (start := 116) (count := 4) (qP34_120 next) pP34_116

end Erdos699.Peaks.Eight.Ord0143.P232
