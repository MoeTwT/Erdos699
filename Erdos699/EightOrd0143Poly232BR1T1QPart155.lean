module

public import Erdos699.EightOrd0143Poly232BR1T1QEdges

/-!
# Rows 155 through 193 for form B, table Q, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ11_191 : Nat :=
  fastBlock! Q 23500 76 1 1 191 3 vQ11_194

private theorem pQ11_191 :
    Nodes.pack ((Q.drop 191).take 3) 23500 76 1 1 vQ11_194 = vQ11_191 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_191 (next : Nodes.pack (Q.drop 194) 23500 76 1 1 0 = vQ11_194) : Nodes.pack (Q.drop 191) 23500 76 1 1 0 = vQ11_191 :=
  Nodes.suffix (start := 191) (count := 3) next pQ11_191

private noncomputable def vQ11_188 : Nat :=
  fastBlock! Q 23500 76 1 1 188 3 vQ11_191

private theorem pQ11_188 :
    Nodes.pack ((Q.drop 188).take 3) 23500 76 1 1 vQ11_191 = vQ11_188 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_188 (next : Nodes.pack (Q.drop 194) 23500 76 1 1 0 = vQ11_194) : Nodes.pack (Q.drop 188) 23500 76 1 1 0 = vQ11_188 :=
  Nodes.suffix (start := 188) (count := 3) (qQ11_191 next) pQ11_188

private noncomputable def vQ11_185 : Nat :=
  fastBlock! Q 23500 76 1 1 185 3 vQ11_188

private theorem pQ11_185 :
    Nodes.pack ((Q.drop 185).take 3) 23500 76 1 1 vQ11_188 = vQ11_185 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_185 (next : Nodes.pack (Q.drop 194) 23500 76 1 1 0 = vQ11_194) : Nodes.pack (Q.drop 185) 23500 76 1 1 0 = vQ11_185 :=
  Nodes.suffix (start := 185) (count := 3) (qQ11_188 next) pQ11_185

private noncomputable def vQ11_182 : Nat :=
  fastBlock! Q 23500 76 1 1 182 3 vQ11_185

private theorem pQ11_182 :
    Nodes.pack ((Q.drop 182).take 3) 23500 76 1 1 vQ11_185 = vQ11_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_182 (next : Nodes.pack (Q.drop 194) 23500 76 1 1 0 = vQ11_194) : Nodes.pack (Q.drop 182) 23500 76 1 1 0 = vQ11_182 :=
  Nodes.suffix (start := 182) (count := 3) (qQ11_185 next) pQ11_182

private noncomputable def vQ11_179 : Nat :=
  fastBlock! Q 23500 76 1 1 179 3 vQ11_182

private theorem pQ11_179 :
    Nodes.pack ((Q.drop 179).take 3) 23500 76 1 1 vQ11_182 = vQ11_179 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_179 (next : Nodes.pack (Q.drop 194) 23500 76 1 1 0 = vQ11_194) : Nodes.pack (Q.drop 179) 23500 76 1 1 0 = vQ11_179 :=
  Nodes.suffix (start := 179) (count := 3) (qQ11_182 next) pQ11_179

private noncomputable def vQ11_176 : Nat :=
  fastBlock! Q 23500 76 1 1 176 3 vQ11_179

private theorem pQ11_176 :
    Nodes.pack ((Q.drop 176).take 3) 23500 76 1 1 vQ11_179 = vQ11_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_176 (next : Nodes.pack (Q.drop 194) 23500 76 1 1 0 = vQ11_194) : Nodes.pack (Q.drop 176) 23500 76 1 1 0 = vQ11_176 :=
  Nodes.suffix (start := 176) (count := 3) (qQ11_179 next) pQ11_176

private noncomputable def vQ11_173 : Nat :=
  fastBlock! Q 23500 76 1 1 173 3 vQ11_176

private theorem pQ11_173 :
    Nodes.pack ((Q.drop 173).take 3) 23500 76 1 1 vQ11_176 = vQ11_173 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_173 (next : Nodes.pack (Q.drop 194) 23500 76 1 1 0 = vQ11_194) : Nodes.pack (Q.drop 173) 23500 76 1 1 0 = vQ11_173 :=
  Nodes.suffix (start := 173) (count := 3) (qQ11_176 next) pQ11_173

private noncomputable def vQ11_170 : Nat :=
  fastBlock! Q 23500 76 1 1 170 3 vQ11_173

private theorem pQ11_170 :
    Nodes.pack ((Q.drop 170).take 3) 23500 76 1 1 vQ11_173 = vQ11_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_170 (next : Nodes.pack (Q.drop 194) 23500 76 1 1 0 = vQ11_194) : Nodes.pack (Q.drop 170) 23500 76 1 1 0 = vQ11_170 :=
  Nodes.suffix (start := 170) (count := 3) (qQ11_173 next) pQ11_170

private noncomputable def vQ11_167 : Nat :=
  fastBlock! Q 23500 76 1 1 167 3 vQ11_170

private theorem pQ11_167 :
    Nodes.pack ((Q.drop 167).take 3) 23500 76 1 1 vQ11_170 = vQ11_167 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_167 (next : Nodes.pack (Q.drop 194) 23500 76 1 1 0 = vQ11_194) : Nodes.pack (Q.drop 167) 23500 76 1 1 0 = vQ11_167 :=
  Nodes.suffix (start := 167) (count := 3) (qQ11_170 next) pQ11_167

private noncomputable def vQ11_164 : Nat :=
  fastBlock! Q 23500 76 1 1 164 3 vQ11_167

private theorem pQ11_164 :
    Nodes.pack ((Q.drop 164).take 3) 23500 76 1 1 vQ11_167 = vQ11_164 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_164 (next : Nodes.pack (Q.drop 194) 23500 76 1 1 0 = vQ11_194) : Nodes.pack (Q.drop 164) 23500 76 1 1 0 = vQ11_164 :=
  Nodes.suffix (start := 164) (count := 3) (qQ11_167 next) pQ11_164

private noncomputable def vQ11_161 : Nat :=
  fastBlock! Q 23500 76 1 1 161 3 vQ11_164

private theorem pQ11_161 :
    Nodes.pack ((Q.drop 161).take 3) 23500 76 1 1 vQ11_164 = vQ11_161 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_161 (next : Nodes.pack (Q.drop 194) 23500 76 1 1 0 = vQ11_194) : Nodes.pack (Q.drop 161) 23500 76 1 1 0 = vQ11_161 :=
  Nodes.suffix (start := 161) (count := 3) (qQ11_164 next) pQ11_161

private noncomputable def vQ11_158 : Nat :=
  fastBlock! Q 23500 76 1 1 158 3 vQ11_161

private theorem pQ11_158 :
    Nodes.pack ((Q.drop 158).take 3) 23500 76 1 1 vQ11_161 = vQ11_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_158 (next : Nodes.pack (Q.drop 194) 23500 76 1 1 0 = vQ11_194) : Nodes.pack (Q.drop 158) 23500 76 1 1 0 = vQ11_158 :=
  Nodes.suffix (start := 158) (count := 3) (qQ11_161 next) pQ11_158

private theorem pQ11_155 :
    Nodes.pack ((Q.drop 155).take 3) 23500 76 1 1 vQ11_158 = vQ11_155 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ11_155 (next : Nodes.pack (Q.drop 194) 23500 76 1 1 0 = vQ11_194) : Nodes.pack (Q.drop 155) 23500 76 1 1 0 = vQ11_155 :=
  Nodes.suffix (start := 155) (count := 3) (qQ11_158 next) pQ11_155

end Erdos699.Peaks.Eight.Ord0143.P232
