module

public import Erdos699.EightOrd0143Poly232AR0T2REdges

/-!
# Rows 116 through 154 for form A, table R, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR02_152 : Nat :=
  fastBlock! R 23500 78 0 2 152 3 vR02_155

private theorem pR02_152 :
    Nodes.pack ((R.drop 152).take 3) 23500 78 0 2 vR02_155 = vR02_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_152 (next : Nodes.pack (R.drop 155) 23500 78 0 2 0 = vR02_155) : Nodes.pack (R.drop 152) 23500 78 0 2 0 = vR02_152 :=
  Nodes.suffix (start := 152) (count := 3) next pR02_152

private noncomputable def vR02_149 : Nat :=
  fastBlock! R 23500 78 0 2 149 3 vR02_152

private theorem pR02_149 :
    Nodes.pack ((R.drop 149).take 3) 23500 78 0 2 vR02_152 = vR02_149 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_149 (next : Nodes.pack (R.drop 155) 23500 78 0 2 0 = vR02_155) : Nodes.pack (R.drop 149) 23500 78 0 2 0 = vR02_149 :=
  Nodes.suffix (start := 149) (count := 3) (qR02_152 next) pR02_149

private noncomputable def vR02_146 : Nat :=
  fastBlock! R 23500 78 0 2 146 3 vR02_149

private theorem pR02_146 :
    Nodes.pack ((R.drop 146).take 3) 23500 78 0 2 vR02_149 = vR02_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_146 (next : Nodes.pack (R.drop 155) 23500 78 0 2 0 = vR02_155) : Nodes.pack (R.drop 146) 23500 78 0 2 0 = vR02_146 :=
  Nodes.suffix (start := 146) (count := 3) (qR02_149 next) pR02_146

private noncomputable def vR02_143 : Nat :=
  fastBlock! R 23500 78 0 2 143 3 vR02_146

private theorem pR02_143 :
    Nodes.pack ((R.drop 143).take 3) 23500 78 0 2 vR02_146 = vR02_143 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_143 (next : Nodes.pack (R.drop 155) 23500 78 0 2 0 = vR02_155) : Nodes.pack (R.drop 143) 23500 78 0 2 0 = vR02_143 :=
  Nodes.suffix (start := 143) (count := 3) (qR02_146 next) pR02_143

private noncomputable def vR02_140 : Nat :=
  fastBlock! R 23500 78 0 2 140 3 vR02_143

private theorem pR02_140 :
    Nodes.pack ((R.drop 140).take 3) 23500 78 0 2 vR02_143 = vR02_140 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_140 (next : Nodes.pack (R.drop 155) 23500 78 0 2 0 = vR02_155) : Nodes.pack (R.drop 140) 23500 78 0 2 0 = vR02_140 :=
  Nodes.suffix (start := 140) (count := 3) (qR02_143 next) pR02_140

private noncomputable def vR02_137 : Nat :=
  fastBlock! R 23500 78 0 2 137 3 vR02_140

private theorem pR02_137 :
    Nodes.pack ((R.drop 137).take 3) 23500 78 0 2 vR02_140 = vR02_137 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_137 (next : Nodes.pack (R.drop 155) 23500 78 0 2 0 = vR02_155) : Nodes.pack (R.drop 137) 23500 78 0 2 0 = vR02_137 :=
  Nodes.suffix (start := 137) (count := 3) (qR02_140 next) pR02_137

private noncomputable def vR02_134 : Nat :=
  fastBlock! R 23500 78 0 2 134 3 vR02_137

private theorem pR02_134 :
    Nodes.pack ((R.drop 134).take 3) 23500 78 0 2 vR02_137 = vR02_134 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_134 (next : Nodes.pack (R.drop 155) 23500 78 0 2 0 = vR02_155) : Nodes.pack (R.drop 134) 23500 78 0 2 0 = vR02_134 :=
  Nodes.suffix (start := 134) (count := 3) (qR02_137 next) pR02_134

private noncomputable def vR02_131 : Nat :=
  fastBlock! R 23500 78 0 2 131 3 vR02_134

private theorem pR02_131 :
    Nodes.pack ((R.drop 131).take 3) 23500 78 0 2 vR02_134 = vR02_131 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_131 (next : Nodes.pack (R.drop 155) 23500 78 0 2 0 = vR02_155) : Nodes.pack (R.drop 131) 23500 78 0 2 0 = vR02_131 :=
  Nodes.suffix (start := 131) (count := 3) (qR02_134 next) pR02_131

private noncomputable def vR02_128 : Nat :=
  fastBlock! R 23500 78 0 2 128 3 vR02_131

private theorem pR02_128 :
    Nodes.pack ((R.drop 128).take 3) 23500 78 0 2 vR02_131 = vR02_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_128 (next : Nodes.pack (R.drop 155) 23500 78 0 2 0 = vR02_155) : Nodes.pack (R.drop 128) 23500 78 0 2 0 = vR02_128 :=
  Nodes.suffix (start := 128) (count := 3) (qR02_131 next) pR02_128

private noncomputable def vR02_125 : Nat :=
  fastBlock! R 23500 78 0 2 125 3 vR02_128

private theorem pR02_125 :
    Nodes.pack ((R.drop 125).take 3) 23500 78 0 2 vR02_128 = vR02_125 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_125 (next : Nodes.pack (R.drop 155) 23500 78 0 2 0 = vR02_155) : Nodes.pack (R.drop 125) 23500 78 0 2 0 = vR02_125 :=
  Nodes.suffix (start := 125) (count := 3) (qR02_128 next) pR02_125

private noncomputable def vR02_122 : Nat :=
  fastBlock! R 23500 78 0 2 122 3 vR02_125

private theorem pR02_122 :
    Nodes.pack ((R.drop 122).take 3) 23500 78 0 2 vR02_125 = vR02_122 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_122 (next : Nodes.pack (R.drop 155) 23500 78 0 2 0 = vR02_155) : Nodes.pack (R.drop 122) 23500 78 0 2 0 = vR02_122 :=
  Nodes.suffix (start := 122) (count := 3) (qR02_125 next) pR02_122

private noncomputable def vR02_119 : Nat :=
  fastBlock! R 23500 78 0 2 119 3 vR02_122

private theorem pR02_119 :
    Nodes.pack ((R.drop 119).take 3) 23500 78 0 2 vR02_122 = vR02_119 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_119 (next : Nodes.pack (R.drop 155) 23500 78 0 2 0 = vR02_155) : Nodes.pack (R.drop 119) 23500 78 0 2 0 = vR02_119 :=
  Nodes.suffix (start := 119) (count := 3) (qR02_122 next) pR02_119

private theorem pR02_116 :
    Nodes.pack ((R.drop 116).take 3) 23500 78 0 2 vR02_119 = vR02_116 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR02_116 (next : Nodes.pack (R.drop 155) 23500 78 0 2 0 = vR02_155) : Nodes.pack (R.drop 116) 23500 78 0 2 0 = vR02_116 :=
  Nodes.suffix (start := 116) (count := 3) (qR02_119 next) pR02_116

end Erdos699.Peaks.Eight.Ord0143.P232
