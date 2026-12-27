module

public import Erdos699.EightOrd0143Poly232AR1T1REdges

/-!
# Rows 116 through 154 for form A, table R, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR11_152 : Nat :=
  fastBlock! R 23500 76 1 1 152 3 vR11_155

private theorem pR11_152 :
    Nodes.pack ((R.drop 152).take 3) 23500 76 1 1 vR11_155 = vR11_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_152 (next : Nodes.pack (R.drop 155) 23500 76 1 1 0 = vR11_155) : Nodes.pack (R.drop 152) 23500 76 1 1 0 = vR11_152 :=
  Nodes.suffix (start := 152) (count := 3) next pR11_152

private noncomputable def vR11_149 : Nat :=
  fastBlock! R 23500 76 1 1 149 3 vR11_152

private theorem pR11_149 :
    Nodes.pack ((R.drop 149).take 3) 23500 76 1 1 vR11_152 = vR11_149 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_149 (next : Nodes.pack (R.drop 155) 23500 76 1 1 0 = vR11_155) : Nodes.pack (R.drop 149) 23500 76 1 1 0 = vR11_149 :=
  Nodes.suffix (start := 149) (count := 3) (qR11_152 next) pR11_149

private noncomputable def vR11_146 : Nat :=
  fastBlock! R 23500 76 1 1 146 3 vR11_149

private theorem pR11_146 :
    Nodes.pack ((R.drop 146).take 3) 23500 76 1 1 vR11_149 = vR11_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_146 (next : Nodes.pack (R.drop 155) 23500 76 1 1 0 = vR11_155) : Nodes.pack (R.drop 146) 23500 76 1 1 0 = vR11_146 :=
  Nodes.suffix (start := 146) (count := 3) (qR11_149 next) pR11_146

private noncomputable def vR11_143 : Nat :=
  fastBlock! R 23500 76 1 1 143 3 vR11_146

private theorem pR11_143 :
    Nodes.pack ((R.drop 143).take 3) 23500 76 1 1 vR11_146 = vR11_143 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_143 (next : Nodes.pack (R.drop 155) 23500 76 1 1 0 = vR11_155) : Nodes.pack (R.drop 143) 23500 76 1 1 0 = vR11_143 :=
  Nodes.suffix (start := 143) (count := 3) (qR11_146 next) pR11_143

private noncomputable def vR11_140 : Nat :=
  fastBlock! R 23500 76 1 1 140 3 vR11_143

private theorem pR11_140 :
    Nodes.pack ((R.drop 140).take 3) 23500 76 1 1 vR11_143 = vR11_140 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_140 (next : Nodes.pack (R.drop 155) 23500 76 1 1 0 = vR11_155) : Nodes.pack (R.drop 140) 23500 76 1 1 0 = vR11_140 :=
  Nodes.suffix (start := 140) (count := 3) (qR11_143 next) pR11_140

private noncomputable def vR11_137 : Nat :=
  fastBlock! R 23500 76 1 1 137 3 vR11_140

private theorem pR11_137 :
    Nodes.pack ((R.drop 137).take 3) 23500 76 1 1 vR11_140 = vR11_137 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_137 (next : Nodes.pack (R.drop 155) 23500 76 1 1 0 = vR11_155) : Nodes.pack (R.drop 137) 23500 76 1 1 0 = vR11_137 :=
  Nodes.suffix (start := 137) (count := 3) (qR11_140 next) pR11_137

private noncomputable def vR11_134 : Nat :=
  fastBlock! R 23500 76 1 1 134 3 vR11_137

private theorem pR11_134 :
    Nodes.pack ((R.drop 134).take 3) 23500 76 1 1 vR11_137 = vR11_134 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_134 (next : Nodes.pack (R.drop 155) 23500 76 1 1 0 = vR11_155) : Nodes.pack (R.drop 134) 23500 76 1 1 0 = vR11_134 :=
  Nodes.suffix (start := 134) (count := 3) (qR11_137 next) pR11_134

private noncomputable def vR11_131 : Nat :=
  fastBlock! R 23500 76 1 1 131 3 vR11_134

private theorem pR11_131 :
    Nodes.pack ((R.drop 131).take 3) 23500 76 1 1 vR11_134 = vR11_131 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_131 (next : Nodes.pack (R.drop 155) 23500 76 1 1 0 = vR11_155) : Nodes.pack (R.drop 131) 23500 76 1 1 0 = vR11_131 :=
  Nodes.suffix (start := 131) (count := 3) (qR11_134 next) pR11_131

private noncomputable def vR11_128 : Nat :=
  fastBlock! R 23500 76 1 1 128 3 vR11_131

private theorem pR11_128 :
    Nodes.pack ((R.drop 128).take 3) 23500 76 1 1 vR11_131 = vR11_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_128 (next : Nodes.pack (R.drop 155) 23500 76 1 1 0 = vR11_155) : Nodes.pack (R.drop 128) 23500 76 1 1 0 = vR11_128 :=
  Nodes.suffix (start := 128) (count := 3) (qR11_131 next) pR11_128

private noncomputable def vR11_125 : Nat :=
  fastBlock! R 23500 76 1 1 125 3 vR11_128

private theorem pR11_125 :
    Nodes.pack ((R.drop 125).take 3) 23500 76 1 1 vR11_128 = vR11_125 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_125 (next : Nodes.pack (R.drop 155) 23500 76 1 1 0 = vR11_155) : Nodes.pack (R.drop 125) 23500 76 1 1 0 = vR11_125 :=
  Nodes.suffix (start := 125) (count := 3) (qR11_128 next) pR11_125

private noncomputable def vR11_122 : Nat :=
  fastBlock! R 23500 76 1 1 122 3 vR11_125

private theorem pR11_122 :
    Nodes.pack ((R.drop 122).take 3) 23500 76 1 1 vR11_125 = vR11_122 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_122 (next : Nodes.pack (R.drop 155) 23500 76 1 1 0 = vR11_155) : Nodes.pack (R.drop 122) 23500 76 1 1 0 = vR11_122 :=
  Nodes.suffix (start := 122) (count := 3) (qR11_125 next) pR11_122

private noncomputable def vR11_119 : Nat :=
  fastBlock! R 23500 76 1 1 119 3 vR11_122

private theorem pR11_119 :
    Nodes.pack ((R.drop 119).take 3) 23500 76 1 1 vR11_122 = vR11_119 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_119 (next : Nodes.pack (R.drop 155) 23500 76 1 1 0 = vR11_155) : Nodes.pack (R.drop 119) 23500 76 1 1 0 = vR11_119 :=
  Nodes.suffix (start := 119) (count := 3) (qR11_122 next) pR11_119

private theorem pR11_116 :
    Nodes.pack ((R.drop 116).take 3) 23500 76 1 1 vR11_119 = vR11_116 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR11_116 (next : Nodes.pack (R.drop 155) 23500 76 1 1 0 = vR11_155) : Nodes.pack (R.drop 116) 23500 76 1 1 0 = vR11_116 :=
  Nodes.suffix (start := 116) (count := 3) (qR11_119 next) pR11_116

end Erdos699.Peaks.Eight.Ord0143.P232
