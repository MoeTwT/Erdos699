module

public import Erdos699.EightOrd0143Poly232BR1T1QEdges

/-!
# Rows 116 through 154 for form B, table Q, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ11_152 : Nat :=
  fastBlock! Q 23500 76 1 1 152 3 vQ11_155

private theorem pQ11_152 :
    Nodes.pack ((Q.drop 152).take 3) 23500 76 1 1 vQ11_155 = vQ11_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_152 (next : Nodes.pack (Q.drop 155) 23500 76 1 1 0 = vQ11_155) : Nodes.pack (Q.drop 152) 23500 76 1 1 0 = vQ11_152 :=
  Nodes.suffix (start := 152) (count := 3) next pQ11_152

private noncomputable def vQ11_149 : Nat :=
  fastBlock! Q 23500 76 1 1 149 3 vQ11_152

private theorem pQ11_149 :
    Nodes.pack ((Q.drop 149).take 3) 23500 76 1 1 vQ11_152 = vQ11_149 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_149 (next : Nodes.pack (Q.drop 155) 23500 76 1 1 0 = vQ11_155) : Nodes.pack (Q.drop 149) 23500 76 1 1 0 = vQ11_149 :=
  Nodes.suffix (start := 149) (count := 3) (qQ11_152 next) pQ11_149

private noncomputable def vQ11_146 : Nat :=
  fastBlock! Q 23500 76 1 1 146 3 vQ11_149

private theorem pQ11_146 :
    Nodes.pack ((Q.drop 146).take 3) 23500 76 1 1 vQ11_149 = vQ11_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_146 (next : Nodes.pack (Q.drop 155) 23500 76 1 1 0 = vQ11_155) : Nodes.pack (Q.drop 146) 23500 76 1 1 0 = vQ11_146 :=
  Nodes.suffix (start := 146) (count := 3) (qQ11_149 next) pQ11_146

private noncomputable def vQ11_143 : Nat :=
  fastBlock! Q 23500 76 1 1 143 3 vQ11_146

private theorem pQ11_143 :
    Nodes.pack ((Q.drop 143).take 3) 23500 76 1 1 vQ11_146 = vQ11_143 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_143 (next : Nodes.pack (Q.drop 155) 23500 76 1 1 0 = vQ11_155) : Nodes.pack (Q.drop 143) 23500 76 1 1 0 = vQ11_143 :=
  Nodes.suffix (start := 143) (count := 3) (qQ11_146 next) pQ11_143

private noncomputable def vQ11_140 : Nat :=
  fastBlock! Q 23500 76 1 1 140 3 vQ11_143

private theorem pQ11_140 :
    Nodes.pack ((Q.drop 140).take 3) 23500 76 1 1 vQ11_143 = vQ11_140 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_140 (next : Nodes.pack (Q.drop 155) 23500 76 1 1 0 = vQ11_155) : Nodes.pack (Q.drop 140) 23500 76 1 1 0 = vQ11_140 :=
  Nodes.suffix (start := 140) (count := 3) (qQ11_143 next) pQ11_140

private noncomputable def vQ11_137 : Nat :=
  fastBlock! Q 23500 76 1 1 137 3 vQ11_140

private theorem pQ11_137 :
    Nodes.pack ((Q.drop 137).take 3) 23500 76 1 1 vQ11_140 = vQ11_137 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_137 (next : Nodes.pack (Q.drop 155) 23500 76 1 1 0 = vQ11_155) : Nodes.pack (Q.drop 137) 23500 76 1 1 0 = vQ11_137 :=
  Nodes.suffix (start := 137) (count := 3) (qQ11_140 next) pQ11_137

private noncomputable def vQ11_134 : Nat :=
  fastBlock! Q 23500 76 1 1 134 3 vQ11_137

private theorem pQ11_134 :
    Nodes.pack ((Q.drop 134).take 3) 23500 76 1 1 vQ11_137 = vQ11_134 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_134 (next : Nodes.pack (Q.drop 155) 23500 76 1 1 0 = vQ11_155) : Nodes.pack (Q.drop 134) 23500 76 1 1 0 = vQ11_134 :=
  Nodes.suffix (start := 134) (count := 3) (qQ11_137 next) pQ11_134

private noncomputable def vQ11_131 : Nat :=
  fastBlock! Q 23500 76 1 1 131 3 vQ11_134

private theorem pQ11_131 :
    Nodes.pack ((Q.drop 131).take 3) 23500 76 1 1 vQ11_134 = vQ11_131 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_131 (next : Nodes.pack (Q.drop 155) 23500 76 1 1 0 = vQ11_155) : Nodes.pack (Q.drop 131) 23500 76 1 1 0 = vQ11_131 :=
  Nodes.suffix (start := 131) (count := 3) (qQ11_134 next) pQ11_131

private noncomputable def vQ11_128 : Nat :=
  fastBlock! Q 23500 76 1 1 128 3 vQ11_131

private theorem pQ11_128 :
    Nodes.pack ((Q.drop 128).take 3) 23500 76 1 1 vQ11_131 = vQ11_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_128 (next : Nodes.pack (Q.drop 155) 23500 76 1 1 0 = vQ11_155) : Nodes.pack (Q.drop 128) 23500 76 1 1 0 = vQ11_128 :=
  Nodes.suffix (start := 128) (count := 3) (qQ11_131 next) pQ11_128

private noncomputable def vQ11_125 : Nat :=
  fastBlock! Q 23500 76 1 1 125 3 vQ11_128

private theorem pQ11_125 :
    Nodes.pack ((Q.drop 125).take 3) 23500 76 1 1 vQ11_128 = vQ11_125 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_125 (next : Nodes.pack (Q.drop 155) 23500 76 1 1 0 = vQ11_155) : Nodes.pack (Q.drop 125) 23500 76 1 1 0 = vQ11_125 :=
  Nodes.suffix (start := 125) (count := 3) (qQ11_128 next) pQ11_125

private noncomputable def vQ11_122 : Nat :=
  fastBlock! Q 23500 76 1 1 122 3 vQ11_125

private theorem pQ11_122 :
    Nodes.pack ((Q.drop 122).take 3) 23500 76 1 1 vQ11_125 = vQ11_122 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_122 (next : Nodes.pack (Q.drop 155) 23500 76 1 1 0 = vQ11_155) : Nodes.pack (Q.drop 122) 23500 76 1 1 0 = vQ11_122 :=
  Nodes.suffix (start := 122) (count := 3) (qQ11_125 next) pQ11_122

private noncomputable def vQ11_119 : Nat :=
  fastBlock! Q 23500 76 1 1 119 3 vQ11_122

private theorem pQ11_119 :
    Nodes.pack ((Q.drop 119).take 3) 23500 76 1 1 vQ11_122 = vQ11_119 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_119 (next : Nodes.pack (Q.drop 155) 23500 76 1 1 0 = vQ11_155) : Nodes.pack (Q.drop 119) 23500 76 1 1 0 = vQ11_119 :=
  Nodes.suffix (start := 119) (count := 3) (qQ11_122 next) pQ11_119

private theorem pQ11_116 :
    Nodes.pack ((Q.drop 116).take 3) 23500 76 1 1 vQ11_119 = vQ11_116 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ11_116 (next : Nodes.pack (Q.drop 155) 23500 76 1 1 0 = vQ11_155) : Nodes.pack (Q.drop 116) 23500 76 1 1 0 = vQ11_116 :=
  Nodes.suffix (start := 116) (count := 3) (qQ11_119 next) pQ11_116

end Erdos699.Peaks.Eight.Ord0143.P232
