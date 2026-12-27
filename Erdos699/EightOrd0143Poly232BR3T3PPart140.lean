module

public import Erdos699.EightOrd0143Poly232BR3T3PEdges

/-!
# Rows 140 through 185 for form B, table P, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP33_185 : Nat :=
  fastBlock! P 23500 66 3 3 185 1 vP33_186

private theorem pP33_185 :
    Nodes.pack ((P.drop 185).take 1) 23500 66 3 3 vP33_186 = vP33_185 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_185 (next : Nodes.pack (P.drop 186) 23500 66 3 3 0 = vP33_186) : Nodes.pack (P.drop 185) 23500 66 3 3 0 = vP33_185 :=
  Nodes.suffix (start := 185) (count := 1) next pP33_185

private noncomputable def vP33_182 : Nat :=
  fastBlock! P 23500 66 3 3 182 3 vP33_185

private theorem pP33_182 :
    Nodes.pack ((P.drop 182).take 3) 23500 66 3 3 vP33_185 = vP33_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_182 (next : Nodes.pack (P.drop 186) 23500 66 3 3 0 = vP33_186) : Nodes.pack (P.drop 182) 23500 66 3 3 0 = vP33_182 :=
  Nodes.suffix (start := 182) (count := 3) (qP33_185 next) pP33_182

private noncomputable def vP33_179 : Nat :=
  fastBlock! P 23500 66 3 3 179 3 vP33_182

private theorem pP33_179 :
    Nodes.pack ((P.drop 179).take 3) 23500 66 3 3 vP33_182 = vP33_179 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_179 (next : Nodes.pack (P.drop 186) 23500 66 3 3 0 = vP33_186) : Nodes.pack (P.drop 179) 23500 66 3 3 0 = vP33_179 :=
  Nodes.suffix (start := 179) (count := 3) (qP33_182 next) pP33_179

private noncomputable def vP33_176 : Nat :=
  fastBlock! P 23500 66 3 3 176 3 vP33_179

private theorem pP33_176 :
    Nodes.pack ((P.drop 176).take 3) 23500 66 3 3 vP33_179 = vP33_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_176 (next : Nodes.pack (P.drop 186) 23500 66 3 3 0 = vP33_186) : Nodes.pack (P.drop 176) 23500 66 3 3 0 = vP33_176 :=
  Nodes.suffix (start := 176) (count := 3) (qP33_179 next) pP33_176

private noncomputable def vP33_173 : Nat :=
  fastBlock! P 23500 66 3 3 173 3 vP33_176

private theorem pP33_173 :
    Nodes.pack ((P.drop 173).take 3) 23500 66 3 3 vP33_176 = vP33_173 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_173 (next : Nodes.pack (P.drop 186) 23500 66 3 3 0 = vP33_186) : Nodes.pack (P.drop 173) 23500 66 3 3 0 = vP33_173 :=
  Nodes.suffix (start := 173) (count := 3) (qP33_176 next) pP33_173

private noncomputable def vP33_170 : Nat :=
  fastBlock! P 23500 66 3 3 170 3 vP33_173

private theorem pP33_170 :
    Nodes.pack ((P.drop 170).take 3) 23500 66 3 3 vP33_173 = vP33_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_170 (next : Nodes.pack (P.drop 186) 23500 66 3 3 0 = vP33_186) : Nodes.pack (P.drop 170) 23500 66 3 3 0 = vP33_170 :=
  Nodes.suffix (start := 170) (count := 3) (qP33_173 next) pP33_170

private noncomputable def vP33_167 : Nat :=
  fastBlock! P 23500 66 3 3 167 3 vP33_170

private theorem pP33_167 :
    Nodes.pack ((P.drop 167).take 3) 23500 66 3 3 vP33_170 = vP33_167 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_167 (next : Nodes.pack (P.drop 186) 23500 66 3 3 0 = vP33_186) : Nodes.pack (P.drop 167) 23500 66 3 3 0 = vP33_167 :=
  Nodes.suffix (start := 167) (count := 3) (qP33_170 next) pP33_167

private noncomputable def vP33_164 : Nat :=
  fastBlock! P 23500 66 3 3 164 3 vP33_167

private theorem pP33_164 :
    Nodes.pack ((P.drop 164).take 3) 23500 66 3 3 vP33_167 = vP33_164 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_164 (next : Nodes.pack (P.drop 186) 23500 66 3 3 0 = vP33_186) : Nodes.pack (P.drop 164) 23500 66 3 3 0 = vP33_164 :=
  Nodes.suffix (start := 164) (count := 3) (qP33_167 next) pP33_164

private noncomputable def vP33_161 : Nat :=
  fastBlock! P 23500 66 3 3 161 3 vP33_164

private theorem pP33_161 :
    Nodes.pack ((P.drop 161).take 3) 23500 66 3 3 vP33_164 = vP33_161 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_161 (next : Nodes.pack (P.drop 186) 23500 66 3 3 0 = vP33_186) : Nodes.pack (P.drop 161) 23500 66 3 3 0 = vP33_161 :=
  Nodes.suffix (start := 161) (count := 3) (qP33_164 next) pP33_161

private noncomputable def vP33_158 : Nat :=
  fastBlock! P 23500 66 3 3 158 3 vP33_161

private theorem pP33_158 :
    Nodes.pack ((P.drop 158).take 3) 23500 66 3 3 vP33_161 = vP33_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_158 (next : Nodes.pack (P.drop 186) 23500 66 3 3 0 = vP33_186) : Nodes.pack (P.drop 158) 23500 66 3 3 0 = vP33_158 :=
  Nodes.suffix (start := 158) (count := 3) (qP33_161 next) pP33_158

private noncomputable def vP33_155 : Nat :=
  fastBlock! P 23500 66 3 3 155 3 vP33_158

private theorem pP33_155 :
    Nodes.pack ((P.drop 155).take 3) 23500 66 3 3 vP33_158 = vP33_155 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_155 (next : Nodes.pack (P.drop 186) 23500 66 3 3 0 = vP33_186) : Nodes.pack (P.drop 155) 23500 66 3 3 0 = vP33_155 :=
  Nodes.suffix (start := 155) (count := 3) (qP33_158 next) pP33_155

private noncomputable def vP33_152 : Nat :=
  fastBlock! P 23500 66 3 3 152 3 vP33_155

private theorem pP33_152 :
    Nodes.pack ((P.drop 152).take 3) 23500 66 3 3 vP33_155 = vP33_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_152 (next : Nodes.pack (P.drop 186) 23500 66 3 3 0 = vP33_186) : Nodes.pack (P.drop 152) 23500 66 3 3 0 = vP33_152 :=
  Nodes.suffix (start := 152) (count := 3) (qP33_155 next) pP33_152

private noncomputable def vP33_149 : Nat :=
  fastBlock! P 23500 66 3 3 149 3 vP33_152

private theorem pP33_149 :
    Nodes.pack ((P.drop 149).take 3) 23500 66 3 3 vP33_152 = vP33_149 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_149 (next : Nodes.pack (P.drop 186) 23500 66 3 3 0 = vP33_186) : Nodes.pack (P.drop 149) 23500 66 3 3 0 = vP33_149 :=
  Nodes.suffix (start := 149) (count := 3) (qP33_152 next) pP33_149

private noncomputable def vP33_146 : Nat :=
  fastBlock! P 23500 66 3 3 146 3 vP33_149

private theorem pP33_146 :
    Nodes.pack ((P.drop 146).take 3) 23500 66 3 3 vP33_149 = vP33_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_146 (next : Nodes.pack (P.drop 186) 23500 66 3 3 0 = vP33_186) : Nodes.pack (P.drop 146) 23500 66 3 3 0 = vP33_146 :=
  Nodes.suffix (start := 146) (count := 3) (qP33_149 next) pP33_146

private noncomputable def vP33_143 : Nat :=
  fastBlock! P 23500 66 3 3 143 3 vP33_146

private theorem pP33_143 :
    Nodes.pack ((P.drop 143).take 3) 23500 66 3 3 vP33_146 = vP33_143 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_143 (next : Nodes.pack (P.drop 186) 23500 66 3 3 0 = vP33_186) : Nodes.pack (P.drop 143) 23500 66 3 3 0 = vP33_143 :=
  Nodes.suffix (start := 143) (count := 3) (qP33_146 next) pP33_143

private theorem pP33_140 :
    Nodes.pack ((P.drop 140).take 3) 23500 66 3 3 vP33_143 = vP33_140 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP33_140 (next : Nodes.pack (P.drop 186) 23500 66 3 3 0 = vP33_186) : Nodes.pack (P.drop 140) 23500 66 3 3 0 = vP33_140 :=
  Nodes.suffix (start := 140) (count := 3) (qP33_143 next) pP33_140

end Erdos699.Peaks.Eight.Ord0143.P232
