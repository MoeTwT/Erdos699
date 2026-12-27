module

public import Erdos699.EightOrd0143Poly232BR3T3QEdges

/-!
# Rows 140 through 185 for form B, table Q, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ33_185 : Nat :=
  fastBlock! Q 23500 66 3 3 185 1 vQ33_186

private theorem pQ33_185 :
    Nodes.pack ((Q.drop 185).take 1) 23500 66 3 3 vQ33_186 = vQ33_185 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_185 (next : Nodes.pack (Q.drop 186) 23500 66 3 3 0 = vQ33_186) : Nodes.pack (Q.drop 185) 23500 66 3 3 0 = vQ33_185 :=
  Nodes.suffix (start := 185) (count := 1) next pQ33_185

private noncomputable def vQ33_182 : Nat :=
  fastBlock! Q 23500 66 3 3 182 3 vQ33_185

private theorem pQ33_182 :
    Nodes.pack ((Q.drop 182).take 3) 23500 66 3 3 vQ33_185 = vQ33_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_182 (next : Nodes.pack (Q.drop 186) 23500 66 3 3 0 = vQ33_186) : Nodes.pack (Q.drop 182) 23500 66 3 3 0 = vQ33_182 :=
  Nodes.suffix (start := 182) (count := 3) (qQ33_185 next) pQ33_182

private noncomputable def vQ33_179 : Nat :=
  fastBlock! Q 23500 66 3 3 179 3 vQ33_182

private theorem pQ33_179 :
    Nodes.pack ((Q.drop 179).take 3) 23500 66 3 3 vQ33_182 = vQ33_179 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_179 (next : Nodes.pack (Q.drop 186) 23500 66 3 3 0 = vQ33_186) : Nodes.pack (Q.drop 179) 23500 66 3 3 0 = vQ33_179 :=
  Nodes.suffix (start := 179) (count := 3) (qQ33_182 next) pQ33_179

private noncomputable def vQ33_176 : Nat :=
  fastBlock! Q 23500 66 3 3 176 3 vQ33_179

private theorem pQ33_176 :
    Nodes.pack ((Q.drop 176).take 3) 23500 66 3 3 vQ33_179 = vQ33_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_176 (next : Nodes.pack (Q.drop 186) 23500 66 3 3 0 = vQ33_186) : Nodes.pack (Q.drop 176) 23500 66 3 3 0 = vQ33_176 :=
  Nodes.suffix (start := 176) (count := 3) (qQ33_179 next) pQ33_176

private noncomputable def vQ33_173 : Nat :=
  fastBlock! Q 23500 66 3 3 173 3 vQ33_176

private theorem pQ33_173 :
    Nodes.pack ((Q.drop 173).take 3) 23500 66 3 3 vQ33_176 = vQ33_173 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_173 (next : Nodes.pack (Q.drop 186) 23500 66 3 3 0 = vQ33_186) : Nodes.pack (Q.drop 173) 23500 66 3 3 0 = vQ33_173 :=
  Nodes.suffix (start := 173) (count := 3) (qQ33_176 next) pQ33_173

private noncomputable def vQ33_170 : Nat :=
  fastBlock! Q 23500 66 3 3 170 3 vQ33_173

private theorem pQ33_170 :
    Nodes.pack ((Q.drop 170).take 3) 23500 66 3 3 vQ33_173 = vQ33_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_170 (next : Nodes.pack (Q.drop 186) 23500 66 3 3 0 = vQ33_186) : Nodes.pack (Q.drop 170) 23500 66 3 3 0 = vQ33_170 :=
  Nodes.suffix (start := 170) (count := 3) (qQ33_173 next) pQ33_170

private noncomputable def vQ33_167 : Nat :=
  fastBlock! Q 23500 66 3 3 167 3 vQ33_170

private theorem pQ33_167 :
    Nodes.pack ((Q.drop 167).take 3) 23500 66 3 3 vQ33_170 = vQ33_167 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_167 (next : Nodes.pack (Q.drop 186) 23500 66 3 3 0 = vQ33_186) : Nodes.pack (Q.drop 167) 23500 66 3 3 0 = vQ33_167 :=
  Nodes.suffix (start := 167) (count := 3) (qQ33_170 next) pQ33_167

private noncomputable def vQ33_164 : Nat :=
  fastBlock! Q 23500 66 3 3 164 3 vQ33_167

private theorem pQ33_164 :
    Nodes.pack ((Q.drop 164).take 3) 23500 66 3 3 vQ33_167 = vQ33_164 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_164 (next : Nodes.pack (Q.drop 186) 23500 66 3 3 0 = vQ33_186) : Nodes.pack (Q.drop 164) 23500 66 3 3 0 = vQ33_164 :=
  Nodes.suffix (start := 164) (count := 3) (qQ33_167 next) pQ33_164

private noncomputable def vQ33_161 : Nat :=
  fastBlock! Q 23500 66 3 3 161 3 vQ33_164

private theorem pQ33_161 :
    Nodes.pack ((Q.drop 161).take 3) 23500 66 3 3 vQ33_164 = vQ33_161 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_161 (next : Nodes.pack (Q.drop 186) 23500 66 3 3 0 = vQ33_186) : Nodes.pack (Q.drop 161) 23500 66 3 3 0 = vQ33_161 :=
  Nodes.suffix (start := 161) (count := 3) (qQ33_164 next) pQ33_161

private noncomputable def vQ33_158 : Nat :=
  fastBlock! Q 23500 66 3 3 158 3 vQ33_161

private theorem pQ33_158 :
    Nodes.pack ((Q.drop 158).take 3) 23500 66 3 3 vQ33_161 = vQ33_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_158 (next : Nodes.pack (Q.drop 186) 23500 66 3 3 0 = vQ33_186) : Nodes.pack (Q.drop 158) 23500 66 3 3 0 = vQ33_158 :=
  Nodes.suffix (start := 158) (count := 3) (qQ33_161 next) pQ33_158

private noncomputable def vQ33_155 : Nat :=
  fastBlock! Q 23500 66 3 3 155 3 vQ33_158

private theorem pQ33_155 :
    Nodes.pack ((Q.drop 155).take 3) 23500 66 3 3 vQ33_158 = vQ33_155 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_155 (next : Nodes.pack (Q.drop 186) 23500 66 3 3 0 = vQ33_186) : Nodes.pack (Q.drop 155) 23500 66 3 3 0 = vQ33_155 :=
  Nodes.suffix (start := 155) (count := 3) (qQ33_158 next) pQ33_155

private noncomputable def vQ33_152 : Nat :=
  fastBlock! Q 23500 66 3 3 152 3 vQ33_155

private theorem pQ33_152 :
    Nodes.pack ((Q.drop 152).take 3) 23500 66 3 3 vQ33_155 = vQ33_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_152 (next : Nodes.pack (Q.drop 186) 23500 66 3 3 0 = vQ33_186) : Nodes.pack (Q.drop 152) 23500 66 3 3 0 = vQ33_152 :=
  Nodes.suffix (start := 152) (count := 3) (qQ33_155 next) pQ33_152

private noncomputable def vQ33_149 : Nat :=
  fastBlock! Q 23500 66 3 3 149 3 vQ33_152

private theorem pQ33_149 :
    Nodes.pack ((Q.drop 149).take 3) 23500 66 3 3 vQ33_152 = vQ33_149 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_149 (next : Nodes.pack (Q.drop 186) 23500 66 3 3 0 = vQ33_186) : Nodes.pack (Q.drop 149) 23500 66 3 3 0 = vQ33_149 :=
  Nodes.suffix (start := 149) (count := 3) (qQ33_152 next) pQ33_149

private noncomputable def vQ33_146 : Nat :=
  fastBlock! Q 23500 66 3 3 146 3 vQ33_149

private theorem pQ33_146 :
    Nodes.pack ((Q.drop 146).take 3) 23500 66 3 3 vQ33_149 = vQ33_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_146 (next : Nodes.pack (Q.drop 186) 23500 66 3 3 0 = vQ33_186) : Nodes.pack (Q.drop 146) 23500 66 3 3 0 = vQ33_146 :=
  Nodes.suffix (start := 146) (count := 3) (qQ33_149 next) pQ33_146

private noncomputable def vQ33_143 : Nat :=
  fastBlock! Q 23500 66 3 3 143 3 vQ33_146

private theorem pQ33_143 :
    Nodes.pack ((Q.drop 143).take 3) 23500 66 3 3 vQ33_146 = vQ33_143 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_143 (next : Nodes.pack (Q.drop 186) 23500 66 3 3 0 = vQ33_186) : Nodes.pack (Q.drop 143) 23500 66 3 3 0 = vQ33_143 :=
  Nodes.suffix (start := 143) (count := 3) (qQ33_146 next) pQ33_143

private theorem pQ33_140 :
    Nodes.pack ((Q.drop 140).take 3) 23500 66 3 3 vQ33_143 = vQ33_140 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ33_140 (next : Nodes.pack (Q.drop 186) 23500 66 3 3 0 = vQ33_186) : Nodes.pack (Q.drop 140) 23500 66 3 3 0 = vQ33_140 :=
  Nodes.suffix (start := 140) (count := 3) (qQ33_143 next) pQ33_140

end Erdos699.Peaks.Eight.Ord0143.P232
