module

public import Erdos699.EightOrd0143Poly232BR3T4QEdges

/-!
# Rows 116 through 174 for form B, table Q, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ34_172 : Nat :=
  fastBlock! Q 23500 58 3 4 172 3 vQ34_175

private theorem pQ34_172 :
    Nodes.pack ((Q.drop 172).take 3) 23500 58 3 4 vQ34_175 = vQ34_172 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_172 (next : Nodes.pack (Q.drop 175) 23500 58 3 4 0 = vQ34_175) : Nodes.pack (Q.drop 172) 23500 58 3 4 0 = vQ34_172 :=
  Nodes.suffix (start := 172) (count := 3) next pQ34_172

private noncomputable def vQ34_168 : Nat :=
  fastBlock! Q 23500 58 3 4 168 4 vQ34_172

private theorem pQ34_168 :
    Nodes.pack ((Q.drop 168).take 4) 23500 58 3 4 vQ34_172 = vQ34_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_168 (next : Nodes.pack (Q.drop 175) 23500 58 3 4 0 = vQ34_175) : Nodes.pack (Q.drop 168) 23500 58 3 4 0 = vQ34_168 :=
  Nodes.suffix (start := 168) (count := 4) (qQ34_172 next) pQ34_168

private noncomputable def vQ34_164 : Nat :=
  fastBlock! Q 23500 58 3 4 164 4 vQ34_168

private theorem pQ34_164 :
    Nodes.pack ((Q.drop 164).take 4) 23500 58 3 4 vQ34_168 = vQ34_164 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_164 (next : Nodes.pack (Q.drop 175) 23500 58 3 4 0 = vQ34_175) : Nodes.pack (Q.drop 164) 23500 58 3 4 0 = vQ34_164 :=
  Nodes.suffix (start := 164) (count := 4) (qQ34_168 next) pQ34_164

private noncomputable def vQ34_160 : Nat :=
  fastBlock! Q 23500 58 3 4 160 4 vQ34_164

private theorem pQ34_160 :
    Nodes.pack ((Q.drop 160).take 4) 23500 58 3 4 vQ34_164 = vQ34_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_160 (next : Nodes.pack (Q.drop 175) 23500 58 3 4 0 = vQ34_175) : Nodes.pack (Q.drop 160) 23500 58 3 4 0 = vQ34_160 :=
  Nodes.suffix (start := 160) (count := 4) (qQ34_164 next) pQ34_160

private noncomputable def vQ34_156 : Nat :=
  fastBlock! Q 23500 58 3 4 156 4 vQ34_160

private theorem pQ34_156 :
    Nodes.pack ((Q.drop 156).take 4) 23500 58 3 4 vQ34_160 = vQ34_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_156 (next : Nodes.pack (Q.drop 175) 23500 58 3 4 0 = vQ34_175) : Nodes.pack (Q.drop 156) 23500 58 3 4 0 = vQ34_156 :=
  Nodes.suffix (start := 156) (count := 4) (qQ34_160 next) pQ34_156

private noncomputable def vQ34_152 : Nat :=
  fastBlock! Q 23500 58 3 4 152 4 vQ34_156

private theorem pQ34_152 :
    Nodes.pack ((Q.drop 152).take 4) 23500 58 3 4 vQ34_156 = vQ34_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_152 (next : Nodes.pack (Q.drop 175) 23500 58 3 4 0 = vQ34_175) : Nodes.pack (Q.drop 152) 23500 58 3 4 0 = vQ34_152 :=
  Nodes.suffix (start := 152) (count := 4) (qQ34_156 next) pQ34_152

private noncomputable def vQ34_148 : Nat :=
  fastBlock! Q 23500 58 3 4 148 4 vQ34_152

private theorem pQ34_148 :
    Nodes.pack ((Q.drop 148).take 4) 23500 58 3 4 vQ34_152 = vQ34_148 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_148 (next : Nodes.pack (Q.drop 175) 23500 58 3 4 0 = vQ34_175) : Nodes.pack (Q.drop 148) 23500 58 3 4 0 = vQ34_148 :=
  Nodes.suffix (start := 148) (count := 4) (qQ34_152 next) pQ34_148

private noncomputable def vQ34_144 : Nat :=
  fastBlock! Q 23500 58 3 4 144 4 vQ34_148

private theorem pQ34_144 :
    Nodes.pack ((Q.drop 144).take 4) 23500 58 3 4 vQ34_148 = vQ34_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_144 (next : Nodes.pack (Q.drop 175) 23500 58 3 4 0 = vQ34_175) : Nodes.pack (Q.drop 144) 23500 58 3 4 0 = vQ34_144 :=
  Nodes.suffix (start := 144) (count := 4) (qQ34_148 next) pQ34_144

private noncomputable def vQ34_140 : Nat :=
  fastBlock! Q 23500 58 3 4 140 4 vQ34_144

private theorem pQ34_140 :
    Nodes.pack ((Q.drop 140).take 4) 23500 58 3 4 vQ34_144 = vQ34_140 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_140 (next : Nodes.pack (Q.drop 175) 23500 58 3 4 0 = vQ34_175) : Nodes.pack (Q.drop 140) 23500 58 3 4 0 = vQ34_140 :=
  Nodes.suffix (start := 140) (count := 4) (qQ34_144 next) pQ34_140

private noncomputable def vQ34_136 : Nat :=
  fastBlock! Q 23500 58 3 4 136 4 vQ34_140

private theorem pQ34_136 :
    Nodes.pack ((Q.drop 136).take 4) 23500 58 3 4 vQ34_140 = vQ34_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_136 (next : Nodes.pack (Q.drop 175) 23500 58 3 4 0 = vQ34_175) : Nodes.pack (Q.drop 136) 23500 58 3 4 0 = vQ34_136 :=
  Nodes.suffix (start := 136) (count := 4) (qQ34_140 next) pQ34_136

private noncomputable def vQ34_132 : Nat :=
  fastBlock! Q 23500 58 3 4 132 4 vQ34_136

private theorem pQ34_132 :
    Nodes.pack ((Q.drop 132).take 4) 23500 58 3 4 vQ34_136 = vQ34_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_132 (next : Nodes.pack (Q.drop 175) 23500 58 3 4 0 = vQ34_175) : Nodes.pack (Q.drop 132) 23500 58 3 4 0 = vQ34_132 :=
  Nodes.suffix (start := 132) (count := 4) (qQ34_136 next) pQ34_132

private noncomputable def vQ34_128 : Nat :=
  fastBlock! Q 23500 58 3 4 128 4 vQ34_132

private theorem pQ34_128 :
    Nodes.pack ((Q.drop 128).take 4) 23500 58 3 4 vQ34_132 = vQ34_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_128 (next : Nodes.pack (Q.drop 175) 23500 58 3 4 0 = vQ34_175) : Nodes.pack (Q.drop 128) 23500 58 3 4 0 = vQ34_128 :=
  Nodes.suffix (start := 128) (count := 4) (qQ34_132 next) pQ34_128

private noncomputable def vQ34_124 : Nat :=
  fastBlock! Q 23500 58 3 4 124 4 vQ34_128

private theorem pQ34_124 :
    Nodes.pack ((Q.drop 124).take 4) 23500 58 3 4 vQ34_128 = vQ34_124 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_124 (next : Nodes.pack (Q.drop 175) 23500 58 3 4 0 = vQ34_175) : Nodes.pack (Q.drop 124) 23500 58 3 4 0 = vQ34_124 :=
  Nodes.suffix (start := 124) (count := 4) (qQ34_128 next) pQ34_124

private noncomputable def vQ34_120 : Nat :=
  fastBlock! Q 23500 58 3 4 120 4 vQ34_124

private theorem pQ34_120 :
    Nodes.pack ((Q.drop 120).take 4) 23500 58 3 4 vQ34_124 = vQ34_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_120 (next : Nodes.pack (Q.drop 175) 23500 58 3 4 0 = vQ34_175) : Nodes.pack (Q.drop 120) 23500 58 3 4 0 = vQ34_120 :=
  Nodes.suffix (start := 120) (count := 4) (qQ34_124 next) pQ34_120

private theorem pQ34_116 :
    Nodes.pack ((Q.drop 116).take 4) 23500 58 3 4 vQ34_120 = vQ34_116 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ34_116 (next : Nodes.pack (Q.drop 175) 23500 58 3 4 0 = vQ34_175) : Nodes.pack (Q.drop 116) 23500 58 3 4 0 = vQ34_116 :=
  Nodes.suffix (start := 116) (count := 4) (qQ34_120 next) pQ34_116

end Erdos699.Peaks.Eight.Ord0143.P232
