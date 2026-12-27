module

public import Erdos699.EightOrd0143Poly232BR0T2QEdges

/-!
# Rows 155 through 193 for form B, table Q, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ02_191 : Nat :=
  fastBlock! Q 23500 78 0 2 191 3 vQ02_194

private theorem pQ02_191 :
    Nodes.pack ((Q.drop 191).take 3) 23500 78 0 2 vQ02_194 = vQ02_191 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_191 (next : Nodes.pack (Q.drop 194) 23500 78 0 2 0 = vQ02_194) : Nodes.pack (Q.drop 191) 23500 78 0 2 0 = vQ02_191 :=
  Nodes.suffix (start := 191) (count := 3) next pQ02_191

private noncomputable def vQ02_188 : Nat :=
  fastBlock! Q 23500 78 0 2 188 3 vQ02_191

private theorem pQ02_188 :
    Nodes.pack ((Q.drop 188).take 3) 23500 78 0 2 vQ02_191 = vQ02_188 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_188 (next : Nodes.pack (Q.drop 194) 23500 78 0 2 0 = vQ02_194) : Nodes.pack (Q.drop 188) 23500 78 0 2 0 = vQ02_188 :=
  Nodes.suffix (start := 188) (count := 3) (qQ02_191 next) pQ02_188

private noncomputable def vQ02_185 : Nat :=
  fastBlock! Q 23500 78 0 2 185 3 vQ02_188

private theorem pQ02_185 :
    Nodes.pack ((Q.drop 185).take 3) 23500 78 0 2 vQ02_188 = vQ02_185 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_185 (next : Nodes.pack (Q.drop 194) 23500 78 0 2 0 = vQ02_194) : Nodes.pack (Q.drop 185) 23500 78 0 2 0 = vQ02_185 :=
  Nodes.suffix (start := 185) (count := 3) (qQ02_188 next) pQ02_185

private noncomputable def vQ02_182 : Nat :=
  fastBlock! Q 23500 78 0 2 182 3 vQ02_185

private theorem pQ02_182 :
    Nodes.pack ((Q.drop 182).take 3) 23500 78 0 2 vQ02_185 = vQ02_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_182 (next : Nodes.pack (Q.drop 194) 23500 78 0 2 0 = vQ02_194) : Nodes.pack (Q.drop 182) 23500 78 0 2 0 = vQ02_182 :=
  Nodes.suffix (start := 182) (count := 3) (qQ02_185 next) pQ02_182

private noncomputable def vQ02_179 : Nat :=
  fastBlock! Q 23500 78 0 2 179 3 vQ02_182

private theorem pQ02_179 :
    Nodes.pack ((Q.drop 179).take 3) 23500 78 0 2 vQ02_182 = vQ02_179 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_179 (next : Nodes.pack (Q.drop 194) 23500 78 0 2 0 = vQ02_194) : Nodes.pack (Q.drop 179) 23500 78 0 2 0 = vQ02_179 :=
  Nodes.suffix (start := 179) (count := 3) (qQ02_182 next) pQ02_179

private noncomputable def vQ02_176 : Nat :=
  fastBlock! Q 23500 78 0 2 176 3 vQ02_179

private theorem pQ02_176 :
    Nodes.pack ((Q.drop 176).take 3) 23500 78 0 2 vQ02_179 = vQ02_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_176 (next : Nodes.pack (Q.drop 194) 23500 78 0 2 0 = vQ02_194) : Nodes.pack (Q.drop 176) 23500 78 0 2 0 = vQ02_176 :=
  Nodes.suffix (start := 176) (count := 3) (qQ02_179 next) pQ02_176

private noncomputable def vQ02_173 : Nat :=
  fastBlock! Q 23500 78 0 2 173 3 vQ02_176

private theorem pQ02_173 :
    Nodes.pack ((Q.drop 173).take 3) 23500 78 0 2 vQ02_176 = vQ02_173 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_173 (next : Nodes.pack (Q.drop 194) 23500 78 0 2 0 = vQ02_194) : Nodes.pack (Q.drop 173) 23500 78 0 2 0 = vQ02_173 :=
  Nodes.suffix (start := 173) (count := 3) (qQ02_176 next) pQ02_173

private noncomputable def vQ02_170 : Nat :=
  fastBlock! Q 23500 78 0 2 170 3 vQ02_173

private theorem pQ02_170 :
    Nodes.pack ((Q.drop 170).take 3) 23500 78 0 2 vQ02_173 = vQ02_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_170 (next : Nodes.pack (Q.drop 194) 23500 78 0 2 0 = vQ02_194) : Nodes.pack (Q.drop 170) 23500 78 0 2 0 = vQ02_170 :=
  Nodes.suffix (start := 170) (count := 3) (qQ02_173 next) pQ02_170

private noncomputable def vQ02_167 : Nat :=
  fastBlock! Q 23500 78 0 2 167 3 vQ02_170

private theorem pQ02_167 :
    Nodes.pack ((Q.drop 167).take 3) 23500 78 0 2 vQ02_170 = vQ02_167 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_167 (next : Nodes.pack (Q.drop 194) 23500 78 0 2 0 = vQ02_194) : Nodes.pack (Q.drop 167) 23500 78 0 2 0 = vQ02_167 :=
  Nodes.suffix (start := 167) (count := 3) (qQ02_170 next) pQ02_167

private noncomputable def vQ02_164 : Nat :=
  fastBlock! Q 23500 78 0 2 164 3 vQ02_167

private theorem pQ02_164 :
    Nodes.pack ((Q.drop 164).take 3) 23500 78 0 2 vQ02_167 = vQ02_164 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_164 (next : Nodes.pack (Q.drop 194) 23500 78 0 2 0 = vQ02_194) : Nodes.pack (Q.drop 164) 23500 78 0 2 0 = vQ02_164 :=
  Nodes.suffix (start := 164) (count := 3) (qQ02_167 next) pQ02_164

private noncomputable def vQ02_161 : Nat :=
  fastBlock! Q 23500 78 0 2 161 3 vQ02_164

private theorem pQ02_161 :
    Nodes.pack ((Q.drop 161).take 3) 23500 78 0 2 vQ02_164 = vQ02_161 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_161 (next : Nodes.pack (Q.drop 194) 23500 78 0 2 0 = vQ02_194) : Nodes.pack (Q.drop 161) 23500 78 0 2 0 = vQ02_161 :=
  Nodes.suffix (start := 161) (count := 3) (qQ02_164 next) pQ02_161

private noncomputable def vQ02_158 : Nat :=
  fastBlock! Q 23500 78 0 2 158 3 vQ02_161

private theorem pQ02_158 :
    Nodes.pack ((Q.drop 158).take 3) 23500 78 0 2 vQ02_161 = vQ02_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_158 (next : Nodes.pack (Q.drop 194) 23500 78 0 2 0 = vQ02_194) : Nodes.pack (Q.drop 158) 23500 78 0 2 0 = vQ02_158 :=
  Nodes.suffix (start := 158) (count := 3) (qQ02_161 next) pQ02_158

private theorem pQ02_155 :
    Nodes.pack ((Q.drop 155).take 3) 23500 78 0 2 vQ02_158 = vQ02_155 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ02_155 (next : Nodes.pack (Q.drop 194) 23500 78 0 2 0 = vQ02_194) : Nodes.pack (Q.drop 155) 23500 78 0 2 0 = vQ02_155 :=
  Nodes.suffix (start := 155) (count := 3) (qQ02_158 next) pQ02_155

end Erdos699.Peaks.Eight.Ord0143.P232
