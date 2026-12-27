module

public import Erdos699.EightOrd0143Poly232AR3T3REdges

/-!
# Rows 140 through 185 for form A, table R, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR33_185 : Nat :=
  fastBlock! R 23500 66 3 3 185 1 vR33_186

private theorem pR33_185 :
    Nodes.pack ((R.drop 185).take 1) 23500 66 3 3 vR33_186 = vR33_185 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_185 (next : Nodes.pack (R.drop 186) 23500 66 3 3 0 = vR33_186) : Nodes.pack (R.drop 185) 23500 66 3 3 0 = vR33_185 :=
  Nodes.suffix (start := 185) (count := 1) next pR33_185

private noncomputable def vR33_182 : Nat :=
  fastBlock! R 23500 66 3 3 182 3 vR33_185

private theorem pR33_182 :
    Nodes.pack ((R.drop 182).take 3) 23500 66 3 3 vR33_185 = vR33_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_182 (next : Nodes.pack (R.drop 186) 23500 66 3 3 0 = vR33_186) : Nodes.pack (R.drop 182) 23500 66 3 3 0 = vR33_182 :=
  Nodes.suffix (start := 182) (count := 3) (qR33_185 next) pR33_182

private noncomputable def vR33_179 : Nat :=
  fastBlock! R 23500 66 3 3 179 3 vR33_182

private theorem pR33_179 :
    Nodes.pack ((R.drop 179).take 3) 23500 66 3 3 vR33_182 = vR33_179 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_179 (next : Nodes.pack (R.drop 186) 23500 66 3 3 0 = vR33_186) : Nodes.pack (R.drop 179) 23500 66 3 3 0 = vR33_179 :=
  Nodes.suffix (start := 179) (count := 3) (qR33_182 next) pR33_179

private noncomputable def vR33_176 : Nat :=
  fastBlock! R 23500 66 3 3 176 3 vR33_179

private theorem pR33_176 :
    Nodes.pack ((R.drop 176).take 3) 23500 66 3 3 vR33_179 = vR33_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_176 (next : Nodes.pack (R.drop 186) 23500 66 3 3 0 = vR33_186) : Nodes.pack (R.drop 176) 23500 66 3 3 0 = vR33_176 :=
  Nodes.suffix (start := 176) (count := 3) (qR33_179 next) pR33_176

private noncomputable def vR33_173 : Nat :=
  fastBlock! R 23500 66 3 3 173 3 vR33_176

private theorem pR33_173 :
    Nodes.pack ((R.drop 173).take 3) 23500 66 3 3 vR33_176 = vR33_173 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_173 (next : Nodes.pack (R.drop 186) 23500 66 3 3 0 = vR33_186) : Nodes.pack (R.drop 173) 23500 66 3 3 0 = vR33_173 :=
  Nodes.suffix (start := 173) (count := 3) (qR33_176 next) pR33_173

private noncomputable def vR33_170 : Nat :=
  fastBlock! R 23500 66 3 3 170 3 vR33_173

private theorem pR33_170 :
    Nodes.pack ((R.drop 170).take 3) 23500 66 3 3 vR33_173 = vR33_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_170 (next : Nodes.pack (R.drop 186) 23500 66 3 3 0 = vR33_186) : Nodes.pack (R.drop 170) 23500 66 3 3 0 = vR33_170 :=
  Nodes.suffix (start := 170) (count := 3) (qR33_173 next) pR33_170

private noncomputable def vR33_167 : Nat :=
  fastBlock! R 23500 66 3 3 167 3 vR33_170

private theorem pR33_167 :
    Nodes.pack ((R.drop 167).take 3) 23500 66 3 3 vR33_170 = vR33_167 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_167 (next : Nodes.pack (R.drop 186) 23500 66 3 3 0 = vR33_186) : Nodes.pack (R.drop 167) 23500 66 3 3 0 = vR33_167 :=
  Nodes.suffix (start := 167) (count := 3) (qR33_170 next) pR33_167

private noncomputable def vR33_164 : Nat :=
  fastBlock! R 23500 66 3 3 164 3 vR33_167

private theorem pR33_164 :
    Nodes.pack ((R.drop 164).take 3) 23500 66 3 3 vR33_167 = vR33_164 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_164 (next : Nodes.pack (R.drop 186) 23500 66 3 3 0 = vR33_186) : Nodes.pack (R.drop 164) 23500 66 3 3 0 = vR33_164 :=
  Nodes.suffix (start := 164) (count := 3) (qR33_167 next) pR33_164

private noncomputable def vR33_161 : Nat :=
  fastBlock! R 23500 66 3 3 161 3 vR33_164

private theorem pR33_161 :
    Nodes.pack ((R.drop 161).take 3) 23500 66 3 3 vR33_164 = vR33_161 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_161 (next : Nodes.pack (R.drop 186) 23500 66 3 3 0 = vR33_186) : Nodes.pack (R.drop 161) 23500 66 3 3 0 = vR33_161 :=
  Nodes.suffix (start := 161) (count := 3) (qR33_164 next) pR33_161

private noncomputable def vR33_158 : Nat :=
  fastBlock! R 23500 66 3 3 158 3 vR33_161

private theorem pR33_158 :
    Nodes.pack ((R.drop 158).take 3) 23500 66 3 3 vR33_161 = vR33_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_158 (next : Nodes.pack (R.drop 186) 23500 66 3 3 0 = vR33_186) : Nodes.pack (R.drop 158) 23500 66 3 3 0 = vR33_158 :=
  Nodes.suffix (start := 158) (count := 3) (qR33_161 next) pR33_158

private noncomputable def vR33_155 : Nat :=
  fastBlock! R 23500 66 3 3 155 3 vR33_158

private theorem pR33_155 :
    Nodes.pack ((R.drop 155).take 3) 23500 66 3 3 vR33_158 = vR33_155 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_155 (next : Nodes.pack (R.drop 186) 23500 66 3 3 0 = vR33_186) : Nodes.pack (R.drop 155) 23500 66 3 3 0 = vR33_155 :=
  Nodes.suffix (start := 155) (count := 3) (qR33_158 next) pR33_155

private noncomputable def vR33_152 : Nat :=
  fastBlock! R 23500 66 3 3 152 3 vR33_155

private theorem pR33_152 :
    Nodes.pack ((R.drop 152).take 3) 23500 66 3 3 vR33_155 = vR33_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_152 (next : Nodes.pack (R.drop 186) 23500 66 3 3 0 = vR33_186) : Nodes.pack (R.drop 152) 23500 66 3 3 0 = vR33_152 :=
  Nodes.suffix (start := 152) (count := 3) (qR33_155 next) pR33_152

private noncomputable def vR33_149 : Nat :=
  fastBlock! R 23500 66 3 3 149 3 vR33_152

private theorem pR33_149 :
    Nodes.pack ((R.drop 149).take 3) 23500 66 3 3 vR33_152 = vR33_149 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_149 (next : Nodes.pack (R.drop 186) 23500 66 3 3 0 = vR33_186) : Nodes.pack (R.drop 149) 23500 66 3 3 0 = vR33_149 :=
  Nodes.suffix (start := 149) (count := 3) (qR33_152 next) pR33_149

private noncomputable def vR33_146 : Nat :=
  fastBlock! R 23500 66 3 3 146 3 vR33_149

private theorem pR33_146 :
    Nodes.pack ((R.drop 146).take 3) 23500 66 3 3 vR33_149 = vR33_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_146 (next : Nodes.pack (R.drop 186) 23500 66 3 3 0 = vR33_186) : Nodes.pack (R.drop 146) 23500 66 3 3 0 = vR33_146 :=
  Nodes.suffix (start := 146) (count := 3) (qR33_149 next) pR33_146

private noncomputable def vR33_143 : Nat :=
  fastBlock! R 23500 66 3 3 143 3 vR33_146

private theorem pR33_143 :
    Nodes.pack ((R.drop 143).take 3) 23500 66 3 3 vR33_146 = vR33_143 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_143 (next : Nodes.pack (R.drop 186) 23500 66 3 3 0 = vR33_186) : Nodes.pack (R.drop 143) 23500 66 3 3 0 = vR33_143 :=
  Nodes.suffix (start := 143) (count := 3) (qR33_146 next) pR33_143

private theorem pR33_140 :
    Nodes.pack ((R.drop 140).take 3) 23500 66 3 3 vR33_143 = vR33_140 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR33_140 (next : Nodes.pack (R.drop 186) 23500 66 3 3 0 = vR33_186) : Nodes.pack (R.drop 140) 23500 66 3 3 0 = vR33_140 :=
  Nodes.suffix (start := 140) (count := 3) (qR33_143 next) pR33_140

end Erdos699.Peaks.Eight.Ord0143.P232
