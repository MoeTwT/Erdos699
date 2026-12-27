module

public import Erdos699.EightOrd0143Poly232BR2T3QEdges

/-!
# Rows 116 through 174 for form B, table Q, point (2, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ23_172 : Nat :=
  fastBlock! Q 23500 52 2 3 172 3 vQ23_175

private theorem pQ23_172 :
    Nodes.pack ((Q.drop 172).take 3) 23500 52 2 3 vQ23_175 = vQ23_172 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_172 (next : Nodes.pack (Q.drop 175) 23500 52 2 3 0 = vQ23_175) : Nodes.pack (Q.drop 172) 23500 52 2 3 0 = vQ23_172 :=
  Nodes.suffix (start := 172) (count := 3) next pQ23_172

private noncomputable def vQ23_168 : Nat :=
  fastBlock! Q 23500 52 2 3 168 4 vQ23_172

private theorem pQ23_168 :
    Nodes.pack ((Q.drop 168).take 4) 23500 52 2 3 vQ23_172 = vQ23_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_168 (next : Nodes.pack (Q.drop 175) 23500 52 2 3 0 = vQ23_175) : Nodes.pack (Q.drop 168) 23500 52 2 3 0 = vQ23_168 :=
  Nodes.suffix (start := 168) (count := 4) (qQ23_172 next) pQ23_168

private noncomputable def vQ23_164 : Nat :=
  fastBlock! Q 23500 52 2 3 164 4 vQ23_168

private theorem pQ23_164 :
    Nodes.pack ((Q.drop 164).take 4) 23500 52 2 3 vQ23_168 = vQ23_164 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_164 (next : Nodes.pack (Q.drop 175) 23500 52 2 3 0 = vQ23_175) : Nodes.pack (Q.drop 164) 23500 52 2 3 0 = vQ23_164 :=
  Nodes.suffix (start := 164) (count := 4) (qQ23_168 next) pQ23_164

private noncomputable def vQ23_160 : Nat :=
  fastBlock! Q 23500 52 2 3 160 4 vQ23_164

private theorem pQ23_160 :
    Nodes.pack ((Q.drop 160).take 4) 23500 52 2 3 vQ23_164 = vQ23_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_160 (next : Nodes.pack (Q.drop 175) 23500 52 2 3 0 = vQ23_175) : Nodes.pack (Q.drop 160) 23500 52 2 3 0 = vQ23_160 :=
  Nodes.suffix (start := 160) (count := 4) (qQ23_164 next) pQ23_160

private noncomputable def vQ23_156 : Nat :=
  fastBlock! Q 23500 52 2 3 156 4 vQ23_160

private theorem pQ23_156 :
    Nodes.pack ((Q.drop 156).take 4) 23500 52 2 3 vQ23_160 = vQ23_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_156 (next : Nodes.pack (Q.drop 175) 23500 52 2 3 0 = vQ23_175) : Nodes.pack (Q.drop 156) 23500 52 2 3 0 = vQ23_156 :=
  Nodes.suffix (start := 156) (count := 4) (qQ23_160 next) pQ23_156

private noncomputable def vQ23_152 : Nat :=
  fastBlock! Q 23500 52 2 3 152 4 vQ23_156

private theorem pQ23_152 :
    Nodes.pack ((Q.drop 152).take 4) 23500 52 2 3 vQ23_156 = vQ23_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_152 (next : Nodes.pack (Q.drop 175) 23500 52 2 3 0 = vQ23_175) : Nodes.pack (Q.drop 152) 23500 52 2 3 0 = vQ23_152 :=
  Nodes.suffix (start := 152) (count := 4) (qQ23_156 next) pQ23_152

private noncomputable def vQ23_148 : Nat :=
  fastBlock! Q 23500 52 2 3 148 4 vQ23_152

private theorem pQ23_148 :
    Nodes.pack ((Q.drop 148).take 4) 23500 52 2 3 vQ23_152 = vQ23_148 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_148 (next : Nodes.pack (Q.drop 175) 23500 52 2 3 0 = vQ23_175) : Nodes.pack (Q.drop 148) 23500 52 2 3 0 = vQ23_148 :=
  Nodes.suffix (start := 148) (count := 4) (qQ23_152 next) pQ23_148

private noncomputable def vQ23_144 : Nat :=
  fastBlock! Q 23500 52 2 3 144 4 vQ23_148

private theorem pQ23_144 :
    Nodes.pack ((Q.drop 144).take 4) 23500 52 2 3 vQ23_148 = vQ23_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_144 (next : Nodes.pack (Q.drop 175) 23500 52 2 3 0 = vQ23_175) : Nodes.pack (Q.drop 144) 23500 52 2 3 0 = vQ23_144 :=
  Nodes.suffix (start := 144) (count := 4) (qQ23_148 next) pQ23_144

private noncomputable def vQ23_140 : Nat :=
  fastBlock! Q 23500 52 2 3 140 4 vQ23_144

private theorem pQ23_140 :
    Nodes.pack ((Q.drop 140).take 4) 23500 52 2 3 vQ23_144 = vQ23_140 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_140 (next : Nodes.pack (Q.drop 175) 23500 52 2 3 0 = vQ23_175) : Nodes.pack (Q.drop 140) 23500 52 2 3 0 = vQ23_140 :=
  Nodes.suffix (start := 140) (count := 4) (qQ23_144 next) pQ23_140

private noncomputable def vQ23_136 : Nat :=
  fastBlock! Q 23500 52 2 3 136 4 vQ23_140

private theorem pQ23_136 :
    Nodes.pack ((Q.drop 136).take 4) 23500 52 2 3 vQ23_140 = vQ23_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_136 (next : Nodes.pack (Q.drop 175) 23500 52 2 3 0 = vQ23_175) : Nodes.pack (Q.drop 136) 23500 52 2 3 0 = vQ23_136 :=
  Nodes.suffix (start := 136) (count := 4) (qQ23_140 next) pQ23_136

private noncomputable def vQ23_132 : Nat :=
  fastBlock! Q 23500 52 2 3 132 4 vQ23_136

private theorem pQ23_132 :
    Nodes.pack ((Q.drop 132).take 4) 23500 52 2 3 vQ23_136 = vQ23_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_132 (next : Nodes.pack (Q.drop 175) 23500 52 2 3 0 = vQ23_175) : Nodes.pack (Q.drop 132) 23500 52 2 3 0 = vQ23_132 :=
  Nodes.suffix (start := 132) (count := 4) (qQ23_136 next) pQ23_132

private noncomputable def vQ23_128 : Nat :=
  fastBlock! Q 23500 52 2 3 128 4 vQ23_132

private theorem pQ23_128 :
    Nodes.pack ((Q.drop 128).take 4) 23500 52 2 3 vQ23_132 = vQ23_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_128 (next : Nodes.pack (Q.drop 175) 23500 52 2 3 0 = vQ23_175) : Nodes.pack (Q.drop 128) 23500 52 2 3 0 = vQ23_128 :=
  Nodes.suffix (start := 128) (count := 4) (qQ23_132 next) pQ23_128

private noncomputable def vQ23_124 : Nat :=
  fastBlock! Q 23500 52 2 3 124 4 vQ23_128

private theorem pQ23_124 :
    Nodes.pack ((Q.drop 124).take 4) 23500 52 2 3 vQ23_128 = vQ23_124 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_124 (next : Nodes.pack (Q.drop 175) 23500 52 2 3 0 = vQ23_175) : Nodes.pack (Q.drop 124) 23500 52 2 3 0 = vQ23_124 :=
  Nodes.suffix (start := 124) (count := 4) (qQ23_128 next) pQ23_124

private noncomputable def vQ23_120 : Nat :=
  fastBlock! Q 23500 52 2 3 120 4 vQ23_124

private theorem pQ23_120 :
    Nodes.pack ((Q.drop 120).take 4) 23500 52 2 3 vQ23_124 = vQ23_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_120 (next : Nodes.pack (Q.drop 175) 23500 52 2 3 0 = vQ23_175) : Nodes.pack (Q.drop 120) 23500 52 2 3 0 = vQ23_120 :=
  Nodes.suffix (start := 120) (count := 4) (qQ23_124 next) pQ23_120

private theorem pQ23_116 :
    Nodes.pack ((Q.drop 116).take 4) 23500 52 2 3 vQ23_120 = vQ23_116 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ23_116 (next : Nodes.pack (Q.drop 175) 23500 52 2 3 0 = vQ23_175) : Nodes.pack (Q.drop 116) 23500 52 2 3 0 = vQ23_116 :=
  Nodes.suffix (start := 116) (count := 4) (qQ23_120 next) pQ23_116

end Erdos699.Peaks.Eight.Ord0143.P232
