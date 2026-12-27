module

public import Erdos699.EightOrd0143Poly232BR1T1PEdges

/-!
# Rows 116 through 154 for form B, table P, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP11_152 : Nat :=
  fastBlock! P 23500 76 1 1 152 3 vP11_155

private theorem pP11_152 :
    Nodes.pack ((P.drop 152).take 3) 23500 76 1 1 vP11_155 = vP11_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_152 (next : Nodes.pack (P.drop 155) 23500 76 1 1 0 = vP11_155) : Nodes.pack (P.drop 152) 23500 76 1 1 0 = vP11_152 :=
  Nodes.suffix (start := 152) (count := 3) next pP11_152

private noncomputable def vP11_149 : Nat :=
  fastBlock! P 23500 76 1 1 149 3 vP11_152

private theorem pP11_149 :
    Nodes.pack ((P.drop 149).take 3) 23500 76 1 1 vP11_152 = vP11_149 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_149 (next : Nodes.pack (P.drop 155) 23500 76 1 1 0 = vP11_155) : Nodes.pack (P.drop 149) 23500 76 1 1 0 = vP11_149 :=
  Nodes.suffix (start := 149) (count := 3) (qP11_152 next) pP11_149

private noncomputable def vP11_146 : Nat :=
  fastBlock! P 23500 76 1 1 146 3 vP11_149

private theorem pP11_146 :
    Nodes.pack ((P.drop 146).take 3) 23500 76 1 1 vP11_149 = vP11_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_146 (next : Nodes.pack (P.drop 155) 23500 76 1 1 0 = vP11_155) : Nodes.pack (P.drop 146) 23500 76 1 1 0 = vP11_146 :=
  Nodes.suffix (start := 146) (count := 3) (qP11_149 next) pP11_146

private noncomputable def vP11_143 : Nat :=
  fastBlock! P 23500 76 1 1 143 3 vP11_146

private theorem pP11_143 :
    Nodes.pack ((P.drop 143).take 3) 23500 76 1 1 vP11_146 = vP11_143 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_143 (next : Nodes.pack (P.drop 155) 23500 76 1 1 0 = vP11_155) : Nodes.pack (P.drop 143) 23500 76 1 1 0 = vP11_143 :=
  Nodes.suffix (start := 143) (count := 3) (qP11_146 next) pP11_143

private noncomputable def vP11_140 : Nat :=
  fastBlock! P 23500 76 1 1 140 3 vP11_143

private theorem pP11_140 :
    Nodes.pack ((P.drop 140).take 3) 23500 76 1 1 vP11_143 = vP11_140 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_140 (next : Nodes.pack (P.drop 155) 23500 76 1 1 0 = vP11_155) : Nodes.pack (P.drop 140) 23500 76 1 1 0 = vP11_140 :=
  Nodes.suffix (start := 140) (count := 3) (qP11_143 next) pP11_140

private noncomputable def vP11_137 : Nat :=
  fastBlock! P 23500 76 1 1 137 3 vP11_140

private theorem pP11_137 :
    Nodes.pack ((P.drop 137).take 3) 23500 76 1 1 vP11_140 = vP11_137 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_137 (next : Nodes.pack (P.drop 155) 23500 76 1 1 0 = vP11_155) : Nodes.pack (P.drop 137) 23500 76 1 1 0 = vP11_137 :=
  Nodes.suffix (start := 137) (count := 3) (qP11_140 next) pP11_137

private noncomputable def vP11_134 : Nat :=
  fastBlock! P 23500 76 1 1 134 3 vP11_137

private theorem pP11_134 :
    Nodes.pack ((P.drop 134).take 3) 23500 76 1 1 vP11_137 = vP11_134 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_134 (next : Nodes.pack (P.drop 155) 23500 76 1 1 0 = vP11_155) : Nodes.pack (P.drop 134) 23500 76 1 1 0 = vP11_134 :=
  Nodes.suffix (start := 134) (count := 3) (qP11_137 next) pP11_134

private noncomputable def vP11_131 : Nat :=
  fastBlock! P 23500 76 1 1 131 3 vP11_134

private theorem pP11_131 :
    Nodes.pack ((P.drop 131).take 3) 23500 76 1 1 vP11_134 = vP11_131 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_131 (next : Nodes.pack (P.drop 155) 23500 76 1 1 0 = vP11_155) : Nodes.pack (P.drop 131) 23500 76 1 1 0 = vP11_131 :=
  Nodes.suffix (start := 131) (count := 3) (qP11_134 next) pP11_131

private noncomputable def vP11_128 : Nat :=
  fastBlock! P 23500 76 1 1 128 3 vP11_131

private theorem pP11_128 :
    Nodes.pack ((P.drop 128).take 3) 23500 76 1 1 vP11_131 = vP11_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_128 (next : Nodes.pack (P.drop 155) 23500 76 1 1 0 = vP11_155) : Nodes.pack (P.drop 128) 23500 76 1 1 0 = vP11_128 :=
  Nodes.suffix (start := 128) (count := 3) (qP11_131 next) pP11_128

private noncomputable def vP11_125 : Nat :=
  fastBlock! P 23500 76 1 1 125 3 vP11_128

private theorem pP11_125 :
    Nodes.pack ((P.drop 125).take 3) 23500 76 1 1 vP11_128 = vP11_125 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_125 (next : Nodes.pack (P.drop 155) 23500 76 1 1 0 = vP11_155) : Nodes.pack (P.drop 125) 23500 76 1 1 0 = vP11_125 :=
  Nodes.suffix (start := 125) (count := 3) (qP11_128 next) pP11_125

private noncomputable def vP11_122 : Nat :=
  fastBlock! P 23500 76 1 1 122 3 vP11_125

private theorem pP11_122 :
    Nodes.pack ((P.drop 122).take 3) 23500 76 1 1 vP11_125 = vP11_122 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_122 (next : Nodes.pack (P.drop 155) 23500 76 1 1 0 = vP11_155) : Nodes.pack (P.drop 122) 23500 76 1 1 0 = vP11_122 :=
  Nodes.suffix (start := 122) (count := 3) (qP11_125 next) pP11_122

private noncomputable def vP11_119 : Nat :=
  fastBlock! P 23500 76 1 1 119 3 vP11_122

private theorem pP11_119 :
    Nodes.pack ((P.drop 119).take 3) 23500 76 1 1 vP11_122 = vP11_119 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_119 (next : Nodes.pack (P.drop 155) 23500 76 1 1 0 = vP11_155) : Nodes.pack (P.drop 119) 23500 76 1 1 0 = vP11_119 :=
  Nodes.suffix (start := 119) (count := 3) (qP11_122 next) pP11_119

private theorem pP11_116 :
    Nodes.pack ((P.drop 116).take 3) 23500 76 1 1 vP11_119 = vP11_116 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP11_116 (next : Nodes.pack (P.drop 155) 23500 76 1 1 0 = vP11_155) : Nodes.pack (P.drop 116) 23500 76 1 1 0 = vP11_116 :=
  Nodes.suffix (start := 116) (count := 3) (qP11_119 next) pP11_116

end Erdos699.Peaks.Eight.Ord0143.P232
