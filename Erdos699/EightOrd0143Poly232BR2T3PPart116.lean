module

public import Erdos699.EightOrd0143Poly232BR2T3PEdges

/-!
# Rows 116 through 174 for form B, table P, point (2, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP23_172 : Nat :=
  fastBlock! P 23500 52 2 3 172 3 vP23_175

private theorem pP23_172 :
    Nodes.pack ((P.drop 172).take 3) 23500 52 2 3 vP23_175 = vP23_172 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_172 (next : Nodes.pack (P.drop 175) 23500 52 2 3 0 = vP23_175) : Nodes.pack (P.drop 172) 23500 52 2 3 0 = vP23_172 :=
  Nodes.suffix (start := 172) (count := 3) next pP23_172

private noncomputable def vP23_168 : Nat :=
  fastBlock! P 23500 52 2 3 168 4 vP23_172

private theorem pP23_168 :
    Nodes.pack ((P.drop 168).take 4) 23500 52 2 3 vP23_172 = vP23_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_168 (next : Nodes.pack (P.drop 175) 23500 52 2 3 0 = vP23_175) : Nodes.pack (P.drop 168) 23500 52 2 3 0 = vP23_168 :=
  Nodes.suffix (start := 168) (count := 4) (qP23_172 next) pP23_168

private noncomputable def vP23_164 : Nat :=
  fastBlock! P 23500 52 2 3 164 4 vP23_168

private theorem pP23_164 :
    Nodes.pack ((P.drop 164).take 4) 23500 52 2 3 vP23_168 = vP23_164 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_164 (next : Nodes.pack (P.drop 175) 23500 52 2 3 0 = vP23_175) : Nodes.pack (P.drop 164) 23500 52 2 3 0 = vP23_164 :=
  Nodes.suffix (start := 164) (count := 4) (qP23_168 next) pP23_164

private noncomputable def vP23_160 : Nat :=
  fastBlock! P 23500 52 2 3 160 4 vP23_164

private theorem pP23_160 :
    Nodes.pack ((P.drop 160).take 4) 23500 52 2 3 vP23_164 = vP23_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_160 (next : Nodes.pack (P.drop 175) 23500 52 2 3 0 = vP23_175) : Nodes.pack (P.drop 160) 23500 52 2 3 0 = vP23_160 :=
  Nodes.suffix (start := 160) (count := 4) (qP23_164 next) pP23_160

private noncomputable def vP23_156 : Nat :=
  fastBlock! P 23500 52 2 3 156 4 vP23_160

private theorem pP23_156 :
    Nodes.pack ((P.drop 156).take 4) 23500 52 2 3 vP23_160 = vP23_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_156 (next : Nodes.pack (P.drop 175) 23500 52 2 3 0 = vP23_175) : Nodes.pack (P.drop 156) 23500 52 2 3 0 = vP23_156 :=
  Nodes.suffix (start := 156) (count := 4) (qP23_160 next) pP23_156

private noncomputable def vP23_152 : Nat :=
  fastBlock! P 23500 52 2 3 152 4 vP23_156

private theorem pP23_152 :
    Nodes.pack ((P.drop 152).take 4) 23500 52 2 3 vP23_156 = vP23_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_152 (next : Nodes.pack (P.drop 175) 23500 52 2 3 0 = vP23_175) : Nodes.pack (P.drop 152) 23500 52 2 3 0 = vP23_152 :=
  Nodes.suffix (start := 152) (count := 4) (qP23_156 next) pP23_152

private noncomputable def vP23_148 : Nat :=
  fastBlock! P 23500 52 2 3 148 4 vP23_152

private theorem pP23_148 :
    Nodes.pack ((P.drop 148).take 4) 23500 52 2 3 vP23_152 = vP23_148 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_148 (next : Nodes.pack (P.drop 175) 23500 52 2 3 0 = vP23_175) : Nodes.pack (P.drop 148) 23500 52 2 3 0 = vP23_148 :=
  Nodes.suffix (start := 148) (count := 4) (qP23_152 next) pP23_148

private noncomputable def vP23_144 : Nat :=
  fastBlock! P 23500 52 2 3 144 4 vP23_148

private theorem pP23_144 :
    Nodes.pack ((P.drop 144).take 4) 23500 52 2 3 vP23_148 = vP23_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_144 (next : Nodes.pack (P.drop 175) 23500 52 2 3 0 = vP23_175) : Nodes.pack (P.drop 144) 23500 52 2 3 0 = vP23_144 :=
  Nodes.suffix (start := 144) (count := 4) (qP23_148 next) pP23_144

private noncomputable def vP23_140 : Nat :=
  fastBlock! P 23500 52 2 3 140 4 vP23_144

private theorem pP23_140 :
    Nodes.pack ((P.drop 140).take 4) 23500 52 2 3 vP23_144 = vP23_140 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_140 (next : Nodes.pack (P.drop 175) 23500 52 2 3 0 = vP23_175) : Nodes.pack (P.drop 140) 23500 52 2 3 0 = vP23_140 :=
  Nodes.suffix (start := 140) (count := 4) (qP23_144 next) pP23_140

private noncomputable def vP23_136 : Nat :=
  fastBlock! P 23500 52 2 3 136 4 vP23_140

private theorem pP23_136 :
    Nodes.pack ((P.drop 136).take 4) 23500 52 2 3 vP23_140 = vP23_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_136 (next : Nodes.pack (P.drop 175) 23500 52 2 3 0 = vP23_175) : Nodes.pack (P.drop 136) 23500 52 2 3 0 = vP23_136 :=
  Nodes.suffix (start := 136) (count := 4) (qP23_140 next) pP23_136

private noncomputable def vP23_132 : Nat :=
  fastBlock! P 23500 52 2 3 132 4 vP23_136

private theorem pP23_132 :
    Nodes.pack ((P.drop 132).take 4) 23500 52 2 3 vP23_136 = vP23_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_132 (next : Nodes.pack (P.drop 175) 23500 52 2 3 0 = vP23_175) : Nodes.pack (P.drop 132) 23500 52 2 3 0 = vP23_132 :=
  Nodes.suffix (start := 132) (count := 4) (qP23_136 next) pP23_132

private noncomputable def vP23_128 : Nat :=
  fastBlock! P 23500 52 2 3 128 4 vP23_132

private theorem pP23_128 :
    Nodes.pack ((P.drop 128).take 4) 23500 52 2 3 vP23_132 = vP23_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_128 (next : Nodes.pack (P.drop 175) 23500 52 2 3 0 = vP23_175) : Nodes.pack (P.drop 128) 23500 52 2 3 0 = vP23_128 :=
  Nodes.suffix (start := 128) (count := 4) (qP23_132 next) pP23_128

private noncomputable def vP23_124 : Nat :=
  fastBlock! P 23500 52 2 3 124 4 vP23_128

private theorem pP23_124 :
    Nodes.pack ((P.drop 124).take 4) 23500 52 2 3 vP23_128 = vP23_124 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_124 (next : Nodes.pack (P.drop 175) 23500 52 2 3 0 = vP23_175) : Nodes.pack (P.drop 124) 23500 52 2 3 0 = vP23_124 :=
  Nodes.suffix (start := 124) (count := 4) (qP23_128 next) pP23_124

private noncomputable def vP23_120 : Nat :=
  fastBlock! P 23500 52 2 3 120 4 vP23_124

private theorem pP23_120 :
    Nodes.pack ((P.drop 120).take 4) 23500 52 2 3 vP23_124 = vP23_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_120 (next : Nodes.pack (P.drop 175) 23500 52 2 3 0 = vP23_175) : Nodes.pack (P.drop 120) 23500 52 2 3 0 = vP23_120 :=
  Nodes.suffix (start := 120) (count := 4) (qP23_124 next) pP23_120

private theorem pP23_116 :
    Nodes.pack ((P.drop 116).take 4) 23500 52 2 3 vP23_120 = vP23_116 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP23_116 (next : Nodes.pack (P.drop 175) 23500 52 2 3 0 = vP23_175) : Nodes.pack (P.drop 116) 23500 52 2 3 0 = vP23_116 :=
  Nodes.suffix (start := 116) (count := 4) (qP23_120 next) pP23_116

end Erdos699.Peaks.Eight.Ord0143.P232
