module

public import Erdos699.EightOrd0143Poly232AR1T1LEdges

/-!
# Rows 116 through 154 for form A, table L, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL11_152 : Nat :=
  fastBlock! L 23500 76 1 1 152 3 vL11_155

private theorem pL11_152 :
    Nodes.pack ((L.drop 152).take 3) 23500 76 1 1 vL11_155 = vL11_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_152 (next : Nodes.pack (L.drop 155) 23500 76 1 1 0 = vL11_155) : Nodes.pack (L.drop 152) 23500 76 1 1 0 = vL11_152 :=
  Nodes.suffix (start := 152) (count := 3) next pL11_152

private noncomputable def vL11_149 : Nat :=
  fastBlock! L 23500 76 1 1 149 3 vL11_152

private theorem pL11_149 :
    Nodes.pack ((L.drop 149).take 3) 23500 76 1 1 vL11_152 = vL11_149 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_149 (next : Nodes.pack (L.drop 155) 23500 76 1 1 0 = vL11_155) : Nodes.pack (L.drop 149) 23500 76 1 1 0 = vL11_149 :=
  Nodes.suffix (start := 149) (count := 3) (qL11_152 next) pL11_149

private noncomputable def vL11_146 : Nat :=
  fastBlock! L 23500 76 1 1 146 3 vL11_149

private theorem pL11_146 :
    Nodes.pack ((L.drop 146).take 3) 23500 76 1 1 vL11_149 = vL11_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_146 (next : Nodes.pack (L.drop 155) 23500 76 1 1 0 = vL11_155) : Nodes.pack (L.drop 146) 23500 76 1 1 0 = vL11_146 :=
  Nodes.suffix (start := 146) (count := 3) (qL11_149 next) pL11_146

private noncomputable def vL11_143 : Nat :=
  fastBlock! L 23500 76 1 1 143 3 vL11_146

private theorem pL11_143 :
    Nodes.pack ((L.drop 143).take 3) 23500 76 1 1 vL11_146 = vL11_143 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_143 (next : Nodes.pack (L.drop 155) 23500 76 1 1 0 = vL11_155) : Nodes.pack (L.drop 143) 23500 76 1 1 0 = vL11_143 :=
  Nodes.suffix (start := 143) (count := 3) (qL11_146 next) pL11_143

private noncomputable def vL11_140 : Nat :=
  fastBlock! L 23500 76 1 1 140 3 vL11_143

private theorem pL11_140 :
    Nodes.pack ((L.drop 140).take 3) 23500 76 1 1 vL11_143 = vL11_140 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_140 (next : Nodes.pack (L.drop 155) 23500 76 1 1 0 = vL11_155) : Nodes.pack (L.drop 140) 23500 76 1 1 0 = vL11_140 :=
  Nodes.suffix (start := 140) (count := 3) (qL11_143 next) pL11_140

private noncomputable def vL11_137 : Nat :=
  fastBlock! L 23500 76 1 1 137 3 vL11_140

private theorem pL11_137 :
    Nodes.pack ((L.drop 137).take 3) 23500 76 1 1 vL11_140 = vL11_137 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_137 (next : Nodes.pack (L.drop 155) 23500 76 1 1 0 = vL11_155) : Nodes.pack (L.drop 137) 23500 76 1 1 0 = vL11_137 :=
  Nodes.suffix (start := 137) (count := 3) (qL11_140 next) pL11_137

private noncomputable def vL11_134 : Nat :=
  fastBlock! L 23500 76 1 1 134 3 vL11_137

private theorem pL11_134 :
    Nodes.pack ((L.drop 134).take 3) 23500 76 1 1 vL11_137 = vL11_134 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_134 (next : Nodes.pack (L.drop 155) 23500 76 1 1 0 = vL11_155) : Nodes.pack (L.drop 134) 23500 76 1 1 0 = vL11_134 :=
  Nodes.suffix (start := 134) (count := 3) (qL11_137 next) pL11_134

private noncomputable def vL11_131 : Nat :=
  fastBlock! L 23500 76 1 1 131 3 vL11_134

private theorem pL11_131 :
    Nodes.pack ((L.drop 131).take 3) 23500 76 1 1 vL11_134 = vL11_131 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_131 (next : Nodes.pack (L.drop 155) 23500 76 1 1 0 = vL11_155) : Nodes.pack (L.drop 131) 23500 76 1 1 0 = vL11_131 :=
  Nodes.suffix (start := 131) (count := 3) (qL11_134 next) pL11_131

private noncomputable def vL11_128 : Nat :=
  fastBlock! L 23500 76 1 1 128 3 vL11_131

private theorem pL11_128 :
    Nodes.pack ((L.drop 128).take 3) 23500 76 1 1 vL11_131 = vL11_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_128 (next : Nodes.pack (L.drop 155) 23500 76 1 1 0 = vL11_155) : Nodes.pack (L.drop 128) 23500 76 1 1 0 = vL11_128 :=
  Nodes.suffix (start := 128) (count := 3) (qL11_131 next) pL11_128

private noncomputable def vL11_125 : Nat :=
  fastBlock! L 23500 76 1 1 125 3 vL11_128

private theorem pL11_125 :
    Nodes.pack ((L.drop 125).take 3) 23500 76 1 1 vL11_128 = vL11_125 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_125 (next : Nodes.pack (L.drop 155) 23500 76 1 1 0 = vL11_155) : Nodes.pack (L.drop 125) 23500 76 1 1 0 = vL11_125 :=
  Nodes.suffix (start := 125) (count := 3) (qL11_128 next) pL11_125

private noncomputable def vL11_122 : Nat :=
  fastBlock! L 23500 76 1 1 122 3 vL11_125

private theorem pL11_122 :
    Nodes.pack ((L.drop 122).take 3) 23500 76 1 1 vL11_125 = vL11_122 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_122 (next : Nodes.pack (L.drop 155) 23500 76 1 1 0 = vL11_155) : Nodes.pack (L.drop 122) 23500 76 1 1 0 = vL11_122 :=
  Nodes.suffix (start := 122) (count := 3) (qL11_125 next) pL11_122

private noncomputable def vL11_119 : Nat :=
  fastBlock! L 23500 76 1 1 119 3 vL11_122

private theorem pL11_119 :
    Nodes.pack ((L.drop 119).take 3) 23500 76 1 1 vL11_122 = vL11_119 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_119 (next : Nodes.pack (L.drop 155) 23500 76 1 1 0 = vL11_155) : Nodes.pack (L.drop 119) 23500 76 1 1 0 = vL11_119 :=
  Nodes.suffix (start := 119) (count := 3) (qL11_122 next) pL11_119

private theorem pL11_116 :
    Nodes.pack ((L.drop 116).take 3) 23500 76 1 1 vL11_119 = vL11_116 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL11_116 (next : Nodes.pack (L.drop 155) 23500 76 1 1 0 = vL11_155) : Nodes.pack (L.drop 116) 23500 76 1 1 0 = vL11_116 :=
  Nodes.suffix (start := 116) (count := 3) (qL11_119 next) pL11_116

end Erdos699.Peaks.Eight.Ord0143.P232
