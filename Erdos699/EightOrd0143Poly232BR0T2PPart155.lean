module

public import Erdos699.EightOrd0143Poly232BR0T2PEdges

/-!
# Rows 155 through 193 for form B, table P, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP02_191 : Nat :=
  fastBlock! P 23500 78 0 2 191 3 vP02_194

private theorem pP02_191 :
    Nodes.pack ((P.drop 191).take 3) 23500 78 0 2 vP02_194 = vP02_191 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_191 (next : Nodes.pack (P.drop 194) 23500 78 0 2 0 = vP02_194) : Nodes.pack (P.drop 191) 23500 78 0 2 0 = vP02_191 :=
  Nodes.suffix (start := 191) (count := 3) next pP02_191

private noncomputable def vP02_188 : Nat :=
  fastBlock! P 23500 78 0 2 188 3 vP02_191

private theorem pP02_188 :
    Nodes.pack ((P.drop 188).take 3) 23500 78 0 2 vP02_191 = vP02_188 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_188 (next : Nodes.pack (P.drop 194) 23500 78 0 2 0 = vP02_194) : Nodes.pack (P.drop 188) 23500 78 0 2 0 = vP02_188 :=
  Nodes.suffix (start := 188) (count := 3) (qP02_191 next) pP02_188

private noncomputable def vP02_185 : Nat :=
  fastBlock! P 23500 78 0 2 185 3 vP02_188

private theorem pP02_185 :
    Nodes.pack ((P.drop 185).take 3) 23500 78 0 2 vP02_188 = vP02_185 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_185 (next : Nodes.pack (P.drop 194) 23500 78 0 2 0 = vP02_194) : Nodes.pack (P.drop 185) 23500 78 0 2 0 = vP02_185 :=
  Nodes.suffix (start := 185) (count := 3) (qP02_188 next) pP02_185

private noncomputable def vP02_182 : Nat :=
  fastBlock! P 23500 78 0 2 182 3 vP02_185

private theorem pP02_182 :
    Nodes.pack ((P.drop 182).take 3) 23500 78 0 2 vP02_185 = vP02_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_182 (next : Nodes.pack (P.drop 194) 23500 78 0 2 0 = vP02_194) : Nodes.pack (P.drop 182) 23500 78 0 2 0 = vP02_182 :=
  Nodes.suffix (start := 182) (count := 3) (qP02_185 next) pP02_182

private noncomputable def vP02_179 : Nat :=
  fastBlock! P 23500 78 0 2 179 3 vP02_182

private theorem pP02_179 :
    Nodes.pack ((P.drop 179).take 3) 23500 78 0 2 vP02_182 = vP02_179 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_179 (next : Nodes.pack (P.drop 194) 23500 78 0 2 0 = vP02_194) : Nodes.pack (P.drop 179) 23500 78 0 2 0 = vP02_179 :=
  Nodes.suffix (start := 179) (count := 3) (qP02_182 next) pP02_179

private noncomputable def vP02_176 : Nat :=
  fastBlock! P 23500 78 0 2 176 3 vP02_179

private theorem pP02_176 :
    Nodes.pack ((P.drop 176).take 3) 23500 78 0 2 vP02_179 = vP02_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_176 (next : Nodes.pack (P.drop 194) 23500 78 0 2 0 = vP02_194) : Nodes.pack (P.drop 176) 23500 78 0 2 0 = vP02_176 :=
  Nodes.suffix (start := 176) (count := 3) (qP02_179 next) pP02_176

private noncomputable def vP02_173 : Nat :=
  fastBlock! P 23500 78 0 2 173 3 vP02_176

private theorem pP02_173 :
    Nodes.pack ((P.drop 173).take 3) 23500 78 0 2 vP02_176 = vP02_173 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_173 (next : Nodes.pack (P.drop 194) 23500 78 0 2 0 = vP02_194) : Nodes.pack (P.drop 173) 23500 78 0 2 0 = vP02_173 :=
  Nodes.suffix (start := 173) (count := 3) (qP02_176 next) pP02_173

private noncomputable def vP02_170 : Nat :=
  fastBlock! P 23500 78 0 2 170 3 vP02_173

private theorem pP02_170 :
    Nodes.pack ((P.drop 170).take 3) 23500 78 0 2 vP02_173 = vP02_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_170 (next : Nodes.pack (P.drop 194) 23500 78 0 2 0 = vP02_194) : Nodes.pack (P.drop 170) 23500 78 0 2 0 = vP02_170 :=
  Nodes.suffix (start := 170) (count := 3) (qP02_173 next) pP02_170

private noncomputable def vP02_167 : Nat :=
  fastBlock! P 23500 78 0 2 167 3 vP02_170

private theorem pP02_167 :
    Nodes.pack ((P.drop 167).take 3) 23500 78 0 2 vP02_170 = vP02_167 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_167 (next : Nodes.pack (P.drop 194) 23500 78 0 2 0 = vP02_194) : Nodes.pack (P.drop 167) 23500 78 0 2 0 = vP02_167 :=
  Nodes.suffix (start := 167) (count := 3) (qP02_170 next) pP02_167

private noncomputable def vP02_164 : Nat :=
  fastBlock! P 23500 78 0 2 164 3 vP02_167

private theorem pP02_164 :
    Nodes.pack ((P.drop 164).take 3) 23500 78 0 2 vP02_167 = vP02_164 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_164 (next : Nodes.pack (P.drop 194) 23500 78 0 2 0 = vP02_194) : Nodes.pack (P.drop 164) 23500 78 0 2 0 = vP02_164 :=
  Nodes.suffix (start := 164) (count := 3) (qP02_167 next) pP02_164

private noncomputable def vP02_161 : Nat :=
  fastBlock! P 23500 78 0 2 161 3 vP02_164

private theorem pP02_161 :
    Nodes.pack ((P.drop 161).take 3) 23500 78 0 2 vP02_164 = vP02_161 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_161 (next : Nodes.pack (P.drop 194) 23500 78 0 2 0 = vP02_194) : Nodes.pack (P.drop 161) 23500 78 0 2 0 = vP02_161 :=
  Nodes.suffix (start := 161) (count := 3) (qP02_164 next) pP02_161

private noncomputable def vP02_158 : Nat :=
  fastBlock! P 23500 78 0 2 158 3 vP02_161

private theorem pP02_158 :
    Nodes.pack ((P.drop 158).take 3) 23500 78 0 2 vP02_161 = vP02_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_158 (next : Nodes.pack (P.drop 194) 23500 78 0 2 0 = vP02_194) : Nodes.pack (P.drop 158) 23500 78 0 2 0 = vP02_158 :=
  Nodes.suffix (start := 158) (count := 3) (qP02_161 next) pP02_158

private theorem pP02_155 :
    Nodes.pack ((P.drop 155).take 3) 23500 78 0 2 vP02_158 = vP02_155 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP02_155 (next : Nodes.pack (P.drop 194) 23500 78 0 2 0 = vP02_194) : Nodes.pack (P.drop 155) 23500 78 0 2 0 = vP02_155 :=
  Nodes.suffix (start := 155) (count := 3) (qP02_158 next) pP02_155

end Erdos699.Peaks.Eight.Ord0143.P232
