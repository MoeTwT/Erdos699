module

public import Erdos699.EightOrd0143Poly232BR0T2PEdges

/-!
# Rows 116 through 154 for form B, table P, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP02_152 : Nat :=
  fastBlock! P 23500 78 0 2 152 3 vP02_155

private theorem pP02_152 :
    Nodes.pack ((P.drop 152).take 3) 23500 78 0 2 vP02_155 = vP02_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_152 (next : Nodes.pack (P.drop 155) 23500 78 0 2 0 = vP02_155) : Nodes.pack (P.drop 152) 23500 78 0 2 0 = vP02_152 :=
  Nodes.suffix (start := 152) (count := 3) next pP02_152

private noncomputable def vP02_149 : Nat :=
  fastBlock! P 23500 78 0 2 149 3 vP02_152

private theorem pP02_149 :
    Nodes.pack ((P.drop 149).take 3) 23500 78 0 2 vP02_152 = vP02_149 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_149 (next : Nodes.pack (P.drop 155) 23500 78 0 2 0 = vP02_155) : Nodes.pack (P.drop 149) 23500 78 0 2 0 = vP02_149 :=
  Nodes.suffix (start := 149) (count := 3) (qP02_152 next) pP02_149

private noncomputable def vP02_146 : Nat :=
  fastBlock! P 23500 78 0 2 146 3 vP02_149

private theorem pP02_146 :
    Nodes.pack ((P.drop 146).take 3) 23500 78 0 2 vP02_149 = vP02_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_146 (next : Nodes.pack (P.drop 155) 23500 78 0 2 0 = vP02_155) : Nodes.pack (P.drop 146) 23500 78 0 2 0 = vP02_146 :=
  Nodes.suffix (start := 146) (count := 3) (qP02_149 next) pP02_146

private noncomputable def vP02_143 : Nat :=
  fastBlock! P 23500 78 0 2 143 3 vP02_146

private theorem pP02_143 :
    Nodes.pack ((P.drop 143).take 3) 23500 78 0 2 vP02_146 = vP02_143 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_143 (next : Nodes.pack (P.drop 155) 23500 78 0 2 0 = vP02_155) : Nodes.pack (P.drop 143) 23500 78 0 2 0 = vP02_143 :=
  Nodes.suffix (start := 143) (count := 3) (qP02_146 next) pP02_143

private noncomputable def vP02_140 : Nat :=
  fastBlock! P 23500 78 0 2 140 3 vP02_143

private theorem pP02_140 :
    Nodes.pack ((P.drop 140).take 3) 23500 78 0 2 vP02_143 = vP02_140 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_140 (next : Nodes.pack (P.drop 155) 23500 78 0 2 0 = vP02_155) : Nodes.pack (P.drop 140) 23500 78 0 2 0 = vP02_140 :=
  Nodes.suffix (start := 140) (count := 3) (qP02_143 next) pP02_140

private noncomputable def vP02_137 : Nat :=
  fastBlock! P 23500 78 0 2 137 3 vP02_140

private theorem pP02_137 :
    Nodes.pack ((P.drop 137).take 3) 23500 78 0 2 vP02_140 = vP02_137 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_137 (next : Nodes.pack (P.drop 155) 23500 78 0 2 0 = vP02_155) : Nodes.pack (P.drop 137) 23500 78 0 2 0 = vP02_137 :=
  Nodes.suffix (start := 137) (count := 3) (qP02_140 next) pP02_137

private noncomputable def vP02_134 : Nat :=
  fastBlock! P 23500 78 0 2 134 3 vP02_137

private theorem pP02_134 :
    Nodes.pack ((P.drop 134).take 3) 23500 78 0 2 vP02_137 = vP02_134 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_134 (next : Nodes.pack (P.drop 155) 23500 78 0 2 0 = vP02_155) : Nodes.pack (P.drop 134) 23500 78 0 2 0 = vP02_134 :=
  Nodes.suffix (start := 134) (count := 3) (qP02_137 next) pP02_134

private noncomputable def vP02_131 : Nat :=
  fastBlock! P 23500 78 0 2 131 3 vP02_134

private theorem pP02_131 :
    Nodes.pack ((P.drop 131).take 3) 23500 78 0 2 vP02_134 = vP02_131 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_131 (next : Nodes.pack (P.drop 155) 23500 78 0 2 0 = vP02_155) : Nodes.pack (P.drop 131) 23500 78 0 2 0 = vP02_131 :=
  Nodes.suffix (start := 131) (count := 3) (qP02_134 next) pP02_131

private noncomputable def vP02_128 : Nat :=
  fastBlock! P 23500 78 0 2 128 3 vP02_131

private theorem pP02_128 :
    Nodes.pack ((P.drop 128).take 3) 23500 78 0 2 vP02_131 = vP02_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_128 (next : Nodes.pack (P.drop 155) 23500 78 0 2 0 = vP02_155) : Nodes.pack (P.drop 128) 23500 78 0 2 0 = vP02_128 :=
  Nodes.suffix (start := 128) (count := 3) (qP02_131 next) pP02_128

private noncomputable def vP02_125 : Nat :=
  fastBlock! P 23500 78 0 2 125 3 vP02_128

private theorem pP02_125 :
    Nodes.pack ((P.drop 125).take 3) 23500 78 0 2 vP02_128 = vP02_125 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_125 (next : Nodes.pack (P.drop 155) 23500 78 0 2 0 = vP02_155) : Nodes.pack (P.drop 125) 23500 78 0 2 0 = vP02_125 :=
  Nodes.suffix (start := 125) (count := 3) (qP02_128 next) pP02_125

private noncomputable def vP02_122 : Nat :=
  fastBlock! P 23500 78 0 2 122 3 vP02_125

private theorem pP02_122 :
    Nodes.pack ((P.drop 122).take 3) 23500 78 0 2 vP02_125 = vP02_122 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_122 (next : Nodes.pack (P.drop 155) 23500 78 0 2 0 = vP02_155) : Nodes.pack (P.drop 122) 23500 78 0 2 0 = vP02_122 :=
  Nodes.suffix (start := 122) (count := 3) (qP02_125 next) pP02_122

private noncomputable def vP02_119 : Nat :=
  fastBlock! P 23500 78 0 2 119 3 vP02_122

private theorem pP02_119 :
    Nodes.pack ((P.drop 119).take 3) 23500 78 0 2 vP02_122 = vP02_119 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_119 (next : Nodes.pack (P.drop 155) 23500 78 0 2 0 = vP02_155) : Nodes.pack (P.drop 119) 23500 78 0 2 0 = vP02_119 :=
  Nodes.suffix (start := 119) (count := 3) (qP02_122 next) pP02_119

private theorem pP02_116 :
    Nodes.pack ((P.drop 116).take 3) 23500 78 0 2 vP02_119 = vP02_116 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP02_116 (next : Nodes.pack (P.drop 155) 23500 78 0 2 0 = vP02_155) : Nodes.pack (P.drop 116) 23500 78 0 2 0 = vP02_116 :=
  Nodes.suffix (start := 116) (count := 3) (qP02_119 next) pP02_116

end Erdos699.Peaks.Eight.Ord0143.P232
