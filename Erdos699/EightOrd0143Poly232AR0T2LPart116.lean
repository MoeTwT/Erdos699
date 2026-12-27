module

public import Erdos699.EightOrd0143Poly232AR0T2LEdges

/-!
# Rows 116 through 154 for form A, table L, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL02_152 : Nat :=
  fastBlock! L 23500 78 0 2 152 3 vL02_155

private theorem pL02_152 :
    Nodes.pack ((L.drop 152).take 3) 23500 78 0 2 vL02_155 = vL02_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_152 (next : Nodes.pack (L.drop 155) 23500 78 0 2 0 = vL02_155) : Nodes.pack (L.drop 152) 23500 78 0 2 0 = vL02_152 :=
  Nodes.suffix (start := 152) (count := 3) next pL02_152

private noncomputable def vL02_149 : Nat :=
  fastBlock! L 23500 78 0 2 149 3 vL02_152

private theorem pL02_149 :
    Nodes.pack ((L.drop 149).take 3) 23500 78 0 2 vL02_152 = vL02_149 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_149 (next : Nodes.pack (L.drop 155) 23500 78 0 2 0 = vL02_155) : Nodes.pack (L.drop 149) 23500 78 0 2 0 = vL02_149 :=
  Nodes.suffix (start := 149) (count := 3) (qL02_152 next) pL02_149

private noncomputable def vL02_146 : Nat :=
  fastBlock! L 23500 78 0 2 146 3 vL02_149

private theorem pL02_146 :
    Nodes.pack ((L.drop 146).take 3) 23500 78 0 2 vL02_149 = vL02_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_146 (next : Nodes.pack (L.drop 155) 23500 78 0 2 0 = vL02_155) : Nodes.pack (L.drop 146) 23500 78 0 2 0 = vL02_146 :=
  Nodes.suffix (start := 146) (count := 3) (qL02_149 next) pL02_146

private noncomputable def vL02_143 : Nat :=
  fastBlock! L 23500 78 0 2 143 3 vL02_146

private theorem pL02_143 :
    Nodes.pack ((L.drop 143).take 3) 23500 78 0 2 vL02_146 = vL02_143 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_143 (next : Nodes.pack (L.drop 155) 23500 78 0 2 0 = vL02_155) : Nodes.pack (L.drop 143) 23500 78 0 2 0 = vL02_143 :=
  Nodes.suffix (start := 143) (count := 3) (qL02_146 next) pL02_143

private noncomputable def vL02_140 : Nat :=
  fastBlock! L 23500 78 0 2 140 3 vL02_143

private theorem pL02_140 :
    Nodes.pack ((L.drop 140).take 3) 23500 78 0 2 vL02_143 = vL02_140 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_140 (next : Nodes.pack (L.drop 155) 23500 78 0 2 0 = vL02_155) : Nodes.pack (L.drop 140) 23500 78 0 2 0 = vL02_140 :=
  Nodes.suffix (start := 140) (count := 3) (qL02_143 next) pL02_140

private noncomputable def vL02_137 : Nat :=
  fastBlock! L 23500 78 0 2 137 3 vL02_140

private theorem pL02_137 :
    Nodes.pack ((L.drop 137).take 3) 23500 78 0 2 vL02_140 = vL02_137 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_137 (next : Nodes.pack (L.drop 155) 23500 78 0 2 0 = vL02_155) : Nodes.pack (L.drop 137) 23500 78 0 2 0 = vL02_137 :=
  Nodes.suffix (start := 137) (count := 3) (qL02_140 next) pL02_137

private noncomputable def vL02_134 : Nat :=
  fastBlock! L 23500 78 0 2 134 3 vL02_137

private theorem pL02_134 :
    Nodes.pack ((L.drop 134).take 3) 23500 78 0 2 vL02_137 = vL02_134 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_134 (next : Nodes.pack (L.drop 155) 23500 78 0 2 0 = vL02_155) : Nodes.pack (L.drop 134) 23500 78 0 2 0 = vL02_134 :=
  Nodes.suffix (start := 134) (count := 3) (qL02_137 next) pL02_134

private noncomputable def vL02_131 : Nat :=
  fastBlock! L 23500 78 0 2 131 3 vL02_134

private theorem pL02_131 :
    Nodes.pack ((L.drop 131).take 3) 23500 78 0 2 vL02_134 = vL02_131 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_131 (next : Nodes.pack (L.drop 155) 23500 78 0 2 0 = vL02_155) : Nodes.pack (L.drop 131) 23500 78 0 2 0 = vL02_131 :=
  Nodes.suffix (start := 131) (count := 3) (qL02_134 next) pL02_131

private noncomputable def vL02_128 : Nat :=
  fastBlock! L 23500 78 0 2 128 3 vL02_131

private theorem pL02_128 :
    Nodes.pack ((L.drop 128).take 3) 23500 78 0 2 vL02_131 = vL02_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_128 (next : Nodes.pack (L.drop 155) 23500 78 0 2 0 = vL02_155) : Nodes.pack (L.drop 128) 23500 78 0 2 0 = vL02_128 :=
  Nodes.suffix (start := 128) (count := 3) (qL02_131 next) pL02_128

private noncomputable def vL02_125 : Nat :=
  fastBlock! L 23500 78 0 2 125 3 vL02_128

private theorem pL02_125 :
    Nodes.pack ((L.drop 125).take 3) 23500 78 0 2 vL02_128 = vL02_125 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_125 (next : Nodes.pack (L.drop 155) 23500 78 0 2 0 = vL02_155) : Nodes.pack (L.drop 125) 23500 78 0 2 0 = vL02_125 :=
  Nodes.suffix (start := 125) (count := 3) (qL02_128 next) pL02_125

private noncomputable def vL02_122 : Nat :=
  fastBlock! L 23500 78 0 2 122 3 vL02_125

private theorem pL02_122 :
    Nodes.pack ((L.drop 122).take 3) 23500 78 0 2 vL02_125 = vL02_122 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_122 (next : Nodes.pack (L.drop 155) 23500 78 0 2 0 = vL02_155) : Nodes.pack (L.drop 122) 23500 78 0 2 0 = vL02_122 :=
  Nodes.suffix (start := 122) (count := 3) (qL02_125 next) pL02_122

private noncomputable def vL02_119 : Nat :=
  fastBlock! L 23500 78 0 2 119 3 vL02_122

private theorem pL02_119 :
    Nodes.pack ((L.drop 119).take 3) 23500 78 0 2 vL02_122 = vL02_119 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_119 (next : Nodes.pack (L.drop 155) 23500 78 0 2 0 = vL02_155) : Nodes.pack (L.drop 119) 23500 78 0 2 0 = vL02_119 :=
  Nodes.suffix (start := 119) (count := 3) (qL02_122 next) pL02_119

private theorem pL02_116 :
    Nodes.pack ((L.drop 116).take 3) 23500 78 0 2 vL02_119 = vL02_116 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL02_116 (next : Nodes.pack (L.drop 155) 23500 78 0 2 0 = vL02_155) : Nodes.pack (L.drop 116) 23500 78 0 2 0 = vL02_116 :=
  Nodes.suffix (start := 116) (count := 3) (qL02_119 next) pL02_116

end Erdos699.Peaks.Eight.Ord0143.P232
