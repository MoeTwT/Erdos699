module

public import Erdos699.EightOrd0143Poly232BR0T2QEdges

/-!
# Rows 116 through 154 for form B, table Q, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ02_152 : Nat :=
  fastBlock! Q 23500 78 0 2 152 3 vQ02_155

private theorem pQ02_152 :
    Nodes.pack ((Q.drop 152).take 3) 23500 78 0 2 vQ02_155 = vQ02_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_152 (next : Nodes.pack (Q.drop 155) 23500 78 0 2 0 = vQ02_155) : Nodes.pack (Q.drop 152) 23500 78 0 2 0 = vQ02_152 :=
  Nodes.suffix (start := 152) (count := 3) next pQ02_152

private noncomputable def vQ02_149 : Nat :=
  fastBlock! Q 23500 78 0 2 149 3 vQ02_152

private theorem pQ02_149 :
    Nodes.pack ((Q.drop 149).take 3) 23500 78 0 2 vQ02_152 = vQ02_149 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_149 (next : Nodes.pack (Q.drop 155) 23500 78 0 2 0 = vQ02_155) : Nodes.pack (Q.drop 149) 23500 78 0 2 0 = vQ02_149 :=
  Nodes.suffix (start := 149) (count := 3) (qQ02_152 next) pQ02_149

private noncomputable def vQ02_146 : Nat :=
  fastBlock! Q 23500 78 0 2 146 3 vQ02_149

private theorem pQ02_146 :
    Nodes.pack ((Q.drop 146).take 3) 23500 78 0 2 vQ02_149 = vQ02_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_146 (next : Nodes.pack (Q.drop 155) 23500 78 0 2 0 = vQ02_155) : Nodes.pack (Q.drop 146) 23500 78 0 2 0 = vQ02_146 :=
  Nodes.suffix (start := 146) (count := 3) (qQ02_149 next) pQ02_146

private noncomputable def vQ02_143 : Nat :=
  fastBlock! Q 23500 78 0 2 143 3 vQ02_146

private theorem pQ02_143 :
    Nodes.pack ((Q.drop 143).take 3) 23500 78 0 2 vQ02_146 = vQ02_143 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_143 (next : Nodes.pack (Q.drop 155) 23500 78 0 2 0 = vQ02_155) : Nodes.pack (Q.drop 143) 23500 78 0 2 0 = vQ02_143 :=
  Nodes.suffix (start := 143) (count := 3) (qQ02_146 next) pQ02_143

private noncomputable def vQ02_140 : Nat :=
  fastBlock! Q 23500 78 0 2 140 3 vQ02_143

private theorem pQ02_140 :
    Nodes.pack ((Q.drop 140).take 3) 23500 78 0 2 vQ02_143 = vQ02_140 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_140 (next : Nodes.pack (Q.drop 155) 23500 78 0 2 0 = vQ02_155) : Nodes.pack (Q.drop 140) 23500 78 0 2 0 = vQ02_140 :=
  Nodes.suffix (start := 140) (count := 3) (qQ02_143 next) pQ02_140

private noncomputable def vQ02_137 : Nat :=
  fastBlock! Q 23500 78 0 2 137 3 vQ02_140

private theorem pQ02_137 :
    Nodes.pack ((Q.drop 137).take 3) 23500 78 0 2 vQ02_140 = vQ02_137 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_137 (next : Nodes.pack (Q.drop 155) 23500 78 0 2 0 = vQ02_155) : Nodes.pack (Q.drop 137) 23500 78 0 2 0 = vQ02_137 :=
  Nodes.suffix (start := 137) (count := 3) (qQ02_140 next) pQ02_137

private noncomputable def vQ02_134 : Nat :=
  fastBlock! Q 23500 78 0 2 134 3 vQ02_137

private theorem pQ02_134 :
    Nodes.pack ((Q.drop 134).take 3) 23500 78 0 2 vQ02_137 = vQ02_134 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_134 (next : Nodes.pack (Q.drop 155) 23500 78 0 2 0 = vQ02_155) : Nodes.pack (Q.drop 134) 23500 78 0 2 0 = vQ02_134 :=
  Nodes.suffix (start := 134) (count := 3) (qQ02_137 next) pQ02_134

private noncomputable def vQ02_131 : Nat :=
  fastBlock! Q 23500 78 0 2 131 3 vQ02_134

private theorem pQ02_131 :
    Nodes.pack ((Q.drop 131).take 3) 23500 78 0 2 vQ02_134 = vQ02_131 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_131 (next : Nodes.pack (Q.drop 155) 23500 78 0 2 0 = vQ02_155) : Nodes.pack (Q.drop 131) 23500 78 0 2 0 = vQ02_131 :=
  Nodes.suffix (start := 131) (count := 3) (qQ02_134 next) pQ02_131

private noncomputable def vQ02_128 : Nat :=
  fastBlock! Q 23500 78 0 2 128 3 vQ02_131

private theorem pQ02_128 :
    Nodes.pack ((Q.drop 128).take 3) 23500 78 0 2 vQ02_131 = vQ02_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_128 (next : Nodes.pack (Q.drop 155) 23500 78 0 2 0 = vQ02_155) : Nodes.pack (Q.drop 128) 23500 78 0 2 0 = vQ02_128 :=
  Nodes.suffix (start := 128) (count := 3) (qQ02_131 next) pQ02_128

private noncomputable def vQ02_125 : Nat :=
  fastBlock! Q 23500 78 0 2 125 3 vQ02_128

private theorem pQ02_125 :
    Nodes.pack ((Q.drop 125).take 3) 23500 78 0 2 vQ02_128 = vQ02_125 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_125 (next : Nodes.pack (Q.drop 155) 23500 78 0 2 0 = vQ02_155) : Nodes.pack (Q.drop 125) 23500 78 0 2 0 = vQ02_125 :=
  Nodes.suffix (start := 125) (count := 3) (qQ02_128 next) pQ02_125

private noncomputable def vQ02_122 : Nat :=
  fastBlock! Q 23500 78 0 2 122 3 vQ02_125

private theorem pQ02_122 :
    Nodes.pack ((Q.drop 122).take 3) 23500 78 0 2 vQ02_125 = vQ02_122 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_122 (next : Nodes.pack (Q.drop 155) 23500 78 0 2 0 = vQ02_155) : Nodes.pack (Q.drop 122) 23500 78 0 2 0 = vQ02_122 :=
  Nodes.suffix (start := 122) (count := 3) (qQ02_125 next) pQ02_122

private noncomputable def vQ02_119 : Nat :=
  fastBlock! Q 23500 78 0 2 119 3 vQ02_122

private theorem pQ02_119 :
    Nodes.pack ((Q.drop 119).take 3) 23500 78 0 2 vQ02_122 = vQ02_119 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_119 (next : Nodes.pack (Q.drop 155) 23500 78 0 2 0 = vQ02_155) : Nodes.pack (Q.drop 119) 23500 78 0 2 0 = vQ02_119 :=
  Nodes.suffix (start := 119) (count := 3) (qQ02_122 next) pQ02_119

private theorem pQ02_116 :
    Nodes.pack ((Q.drop 116).take 3) 23500 78 0 2 vQ02_119 = vQ02_116 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ02_116 (next : Nodes.pack (Q.drop 155) 23500 78 0 2 0 = vQ02_155) : Nodes.pack (Q.drop 116) 23500 78 0 2 0 = vQ02_116 :=
  Nodes.suffix (start := 116) (count := 3) (qQ02_119 next) pQ02_116

end Erdos699.Peaks.Eight.Ord0143.P232
