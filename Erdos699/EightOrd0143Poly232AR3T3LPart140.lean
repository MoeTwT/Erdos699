module

public import Erdos699.EightOrd0143Poly232AR3T3LEdges

/-!
# Rows 140 through 185 for form A, table L, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL33_185 : Nat :=
  fastBlock! L 23500 66 3 3 185 1 vL33_186

private theorem pL33_185 :
    Nodes.pack ((L.drop 185).take 1) 23500 66 3 3 vL33_186 = vL33_185 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_185 (next : Nodes.pack (L.drop 186) 23500 66 3 3 0 = vL33_186) : Nodes.pack (L.drop 185) 23500 66 3 3 0 = vL33_185 :=
  Nodes.suffix (start := 185) (count := 1) next pL33_185

private noncomputable def vL33_182 : Nat :=
  fastBlock! L 23500 66 3 3 182 3 vL33_185

private theorem pL33_182 :
    Nodes.pack ((L.drop 182).take 3) 23500 66 3 3 vL33_185 = vL33_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_182 (next : Nodes.pack (L.drop 186) 23500 66 3 3 0 = vL33_186) : Nodes.pack (L.drop 182) 23500 66 3 3 0 = vL33_182 :=
  Nodes.suffix (start := 182) (count := 3) (qL33_185 next) pL33_182

private noncomputable def vL33_179 : Nat :=
  fastBlock! L 23500 66 3 3 179 3 vL33_182

private theorem pL33_179 :
    Nodes.pack ((L.drop 179).take 3) 23500 66 3 3 vL33_182 = vL33_179 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_179 (next : Nodes.pack (L.drop 186) 23500 66 3 3 0 = vL33_186) : Nodes.pack (L.drop 179) 23500 66 3 3 0 = vL33_179 :=
  Nodes.suffix (start := 179) (count := 3) (qL33_182 next) pL33_179

private noncomputable def vL33_176 : Nat :=
  fastBlock! L 23500 66 3 3 176 3 vL33_179

private theorem pL33_176 :
    Nodes.pack ((L.drop 176).take 3) 23500 66 3 3 vL33_179 = vL33_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_176 (next : Nodes.pack (L.drop 186) 23500 66 3 3 0 = vL33_186) : Nodes.pack (L.drop 176) 23500 66 3 3 0 = vL33_176 :=
  Nodes.suffix (start := 176) (count := 3) (qL33_179 next) pL33_176

private noncomputable def vL33_173 : Nat :=
  fastBlock! L 23500 66 3 3 173 3 vL33_176

private theorem pL33_173 :
    Nodes.pack ((L.drop 173).take 3) 23500 66 3 3 vL33_176 = vL33_173 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_173 (next : Nodes.pack (L.drop 186) 23500 66 3 3 0 = vL33_186) : Nodes.pack (L.drop 173) 23500 66 3 3 0 = vL33_173 :=
  Nodes.suffix (start := 173) (count := 3) (qL33_176 next) pL33_173

private noncomputable def vL33_170 : Nat :=
  fastBlock! L 23500 66 3 3 170 3 vL33_173

private theorem pL33_170 :
    Nodes.pack ((L.drop 170).take 3) 23500 66 3 3 vL33_173 = vL33_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_170 (next : Nodes.pack (L.drop 186) 23500 66 3 3 0 = vL33_186) : Nodes.pack (L.drop 170) 23500 66 3 3 0 = vL33_170 :=
  Nodes.suffix (start := 170) (count := 3) (qL33_173 next) pL33_170

private noncomputable def vL33_167 : Nat :=
  fastBlock! L 23500 66 3 3 167 3 vL33_170

private theorem pL33_167 :
    Nodes.pack ((L.drop 167).take 3) 23500 66 3 3 vL33_170 = vL33_167 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_167 (next : Nodes.pack (L.drop 186) 23500 66 3 3 0 = vL33_186) : Nodes.pack (L.drop 167) 23500 66 3 3 0 = vL33_167 :=
  Nodes.suffix (start := 167) (count := 3) (qL33_170 next) pL33_167

private noncomputable def vL33_164 : Nat :=
  fastBlock! L 23500 66 3 3 164 3 vL33_167

private theorem pL33_164 :
    Nodes.pack ((L.drop 164).take 3) 23500 66 3 3 vL33_167 = vL33_164 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_164 (next : Nodes.pack (L.drop 186) 23500 66 3 3 0 = vL33_186) : Nodes.pack (L.drop 164) 23500 66 3 3 0 = vL33_164 :=
  Nodes.suffix (start := 164) (count := 3) (qL33_167 next) pL33_164

private noncomputable def vL33_161 : Nat :=
  fastBlock! L 23500 66 3 3 161 3 vL33_164

private theorem pL33_161 :
    Nodes.pack ((L.drop 161).take 3) 23500 66 3 3 vL33_164 = vL33_161 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_161 (next : Nodes.pack (L.drop 186) 23500 66 3 3 0 = vL33_186) : Nodes.pack (L.drop 161) 23500 66 3 3 0 = vL33_161 :=
  Nodes.suffix (start := 161) (count := 3) (qL33_164 next) pL33_161

private noncomputable def vL33_158 : Nat :=
  fastBlock! L 23500 66 3 3 158 3 vL33_161

private theorem pL33_158 :
    Nodes.pack ((L.drop 158).take 3) 23500 66 3 3 vL33_161 = vL33_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_158 (next : Nodes.pack (L.drop 186) 23500 66 3 3 0 = vL33_186) : Nodes.pack (L.drop 158) 23500 66 3 3 0 = vL33_158 :=
  Nodes.suffix (start := 158) (count := 3) (qL33_161 next) pL33_158

private noncomputable def vL33_155 : Nat :=
  fastBlock! L 23500 66 3 3 155 3 vL33_158

private theorem pL33_155 :
    Nodes.pack ((L.drop 155).take 3) 23500 66 3 3 vL33_158 = vL33_155 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_155 (next : Nodes.pack (L.drop 186) 23500 66 3 3 0 = vL33_186) : Nodes.pack (L.drop 155) 23500 66 3 3 0 = vL33_155 :=
  Nodes.suffix (start := 155) (count := 3) (qL33_158 next) pL33_155

private noncomputable def vL33_152 : Nat :=
  fastBlock! L 23500 66 3 3 152 3 vL33_155

private theorem pL33_152 :
    Nodes.pack ((L.drop 152).take 3) 23500 66 3 3 vL33_155 = vL33_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_152 (next : Nodes.pack (L.drop 186) 23500 66 3 3 0 = vL33_186) : Nodes.pack (L.drop 152) 23500 66 3 3 0 = vL33_152 :=
  Nodes.suffix (start := 152) (count := 3) (qL33_155 next) pL33_152

private noncomputable def vL33_149 : Nat :=
  fastBlock! L 23500 66 3 3 149 3 vL33_152

private theorem pL33_149 :
    Nodes.pack ((L.drop 149).take 3) 23500 66 3 3 vL33_152 = vL33_149 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_149 (next : Nodes.pack (L.drop 186) 23500 66 3 3 0 = vL33_186) : Nodes.pack (L.drop 149) 23500 66 3 3 0 = vL33_149 :=
  Nodes.suffix (start := 149) (count := 3) (qL33_152 next) pL33_149

private noncomputable def vL33_146 : Nat :=
  fastBlock! L 23500 66 3 3 146 3 vL33_149

private theorem pL33_146 :
    Nodes.pack ((L.drop 146).take 3) 23500 66 3 3 vL33_149 = vL33_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_146 (next : Nodes.pack (L.drop 186) 23500 66 3 3 0 = vL33_186) : Nodes.pack (L.drop 146) 23500 66 3 3 0 = vL33_146 :=
  Nodes.suffix (start := 146) (count := 3) (qL33_149 next) pL33_146

private noncomputable def vL33_143 : Nat :=
  fastBlock! L 23500 66 3 3 143 3 vL33_146

private theorem pL33_143 :
    Nodes.pack ((L.drop 143).take 3) 23500 66 3 3 vL33_146 = vL33_143 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_143 (next : Nodes.pack (L.drop 186) 23500 66 3 3 0 = vL33_186) : Nodes.pack (L.drop 143) 23500 66 3 3 0 = vL33_143 :=
  Nodes.suffix (start := 143) (count := 3) (qL33_146 next) pL33_143

private theorem pL33_140 :
    Nodes.pack ((L.drop 140).take 3) 23500 66 3 3 vL33_143 = vL33_140 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL33_140 (next : Nodes.pack (L.drop 186) 23500 66 3 3 0 = vL33_186) : Nodes.pack (L.drop 140) 23500 66 3 3 0 = vL33_140 :=
  Nodes.suffix (start := 140) (count := 3) (qL33_143 next) pL33_140

end Erdos699.Peaks.Eight.Ord0143.P232
