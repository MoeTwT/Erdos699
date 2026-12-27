module

public import Erdos699.EightOrd0143Poly232BR1T1PEdges

/-!
# Rows 155 through 193 for form B, table P, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP11_191 : Nat :=
  fastBlock! P 23500 76 1 1 191 3 vP11_194

private theorem pP11_191 :
    Nodes.pack ((P.drop 191).take 3) 23500 76 1 1 vP11_194 = vP11_191 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_191 (next : Nodes.pack (P.drop 194) 23500 76 1 1 0 = vP11_194) : Nodes.pack (P.drop 191) 23500 76 1 1 0 = vP11_191 :=
  Nodes.suffix (start := 191) (count := 3) next pP11_191

private noncomputable def vP11_188 : Nat :=
  fastBlock! P 23500 76 1 1 188 3 vP11_191

private theorem pP11_188 :
    Nodes.pack ((P.drop 188).take 3) 23500 76 1 1 vP11_191 = vP11_188 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_188 (next : Nodes.pack (P.drop 194) 23500 76 1 1 0 = vP11_194) : Nodes.pack (P.drop 188) 23500 76 1 1 0 = vP11_188 :=
  Nodes.suffix (start := 188) (count := 3) (qP11_191 next) pP11_188

private noncomputable def vP11_185 : Nat :=
  fastBlock! P 23500 76 1 1 185 3 vP11_188

private theorem pP11_185 :
    Nodes.pack ((P.drop 185).take 3) 23500 76 1 1 vP11_188 = vP11_185 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_185 (next : Nodes.pack (P.drop 194) 23500 76 1 1 0 = vP11_194) : Nodes.pack (P.drop 185) 23500 76 1 1 0 = vP11_185 :=
  Nodes.suffix (start := 185) (count := 3) (qP11_188 next) pP11_185

private noncomputable def vP11_182 : Nat :=
  fastBlock! P 23500 76 1 1 182 3 vP11_185

private theorem pP11_182 :
    Nodes.pack ((P.drop 182).take 3) 23500 76 1 1 vP11_185 = vP11_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_182 (next : Nodes.pack (P.drop 194) 23500 76 1 1 0 = vP11_194) : Nodes.pack (P.drop 182) 23500 76 1 1 0 = vP11_182 :=
  Nodes.suffix (start := 182) (count := 3) (qP11_185 next) pP11_182

private noncomputable def vP11_179 : Nat :=
  fastBlock! P 23500 76 1 1 179 3 vP11_182

private theorem pP11_179 :
    Nodes.pack ((P.drop 179).take 3) 23500 76 1 1 vP11_182 = vP11_179 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_179 (next : Nodes.pack (P.drop 194) 23500 76 1 1 0 = vP11_194) : Nodes.pack (P.drop 179) 23500 76 1 1 0 = vP11_179 :=
  Nodes.suffix (start := 179) (count := 3) (qP11_182 next) pP11_179

private noncomputable def vP11_176 : Nat :=
  fastBlock! P 23500 76 1 1 176 3 vP11_179

private theorem pP11_176 :
    Nodes.pack ((P.drop 176).take 3) 23500 76 1 1 vP11_179 = vP11_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_176 (next : Nodes.pack (P.drop 194) 23500 76 1 1 0 = vP11_194) : Nodes.pack (P.drop 176) 23500 76 1 1 0 = vP11_176 :=
  Nodes.suffix (start := 176) (count := 3) (qP11_179 next) pP11_176

private noncomputable def vP11_173 : Nat :=
  fastBlock! P 23500 76 1 1 173 3 vP11_176

private theorem pP11_173 :
    Nodes.pack ((P.drop 173).take 3) 23500 76 1 1 vP11_176 = vP11_173 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_173 (next : Nodes.pack (P.drop 194) 23500 76 1 1 0 = vP11_194) : Nodes.pack (P.drop 173) 23500 76 1 1 0 = vP11_173 :=
  Nodes.suffix (start := 173) (count := 3) (qP11_176 next) pP11_173

private noncomputable def vP11_170 : Nat :=
  fastBlock! P 23500 76 1 1 170 3 vP11_173

private theorem pP11_170 :
    Nodes.pack ((P.drop 170).take 3) 23500 76 1 1 vP11_173 = vP11_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_170 (next : Nodes.pack (P.drop 194) 23500 76 1 1 0 = vP11_194) : Nodes.pack (P.drop 170) 23500 76 1 1 0 = vP11_170 :=
  Nodes.suffix (start := 170) (count := 3) (qP11_173 next) pP11_170

private noncomputable def vP11_167 : Nat :=
  fastBlock! P 23500 76 1 1 167 3 vP11_170

private theorem pP11_167 :
    Nodes.pack ((P.drop 167).take 3) 23500 76 1 1 vP11_170 = vP11_167 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_167 (next : Nodes.pack (P.drop 194) 23500 76 1 1 0 = vP11_194) : Nodes.pack (P.drop 167) 23500 76 1 1 0 = vP11_167 :=
  Nodes.suffix (start := 167) (count := 3) (qP11_170 next) pP11_167

private noncomputable def vP11_164 : Nat :=
  fastBlock! P 23500 76 1 1 164 3 vP11_167

private theorem pP11_164 :
    Nodes.pack ((P.drop 164).take 3) 23500 76 1 1 vP11_167 = vP11_164 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_164 (next : Nodes.pack (P.drop 194) 23500 76 1 1 0 = vP11_194) : Nodes.pack (P.drop 164) 23500 76 1 1 0 = vP11_164 :=
  Nodes.suffix (start := 164) (count := 3) (qP11_167 next) pP11_164

private noncomputable def vP11_161 : Nat :=
  fastBlock! P 23500 76 1 1 161 3 vP11_164

private theorem pP11_161 :
    Nodes.pack ((P.drop 161).take 3) 23500 76 1 1 vP11_164 = vP11_161 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_161 (next : Nodes.pack (P.drop 194) 23500 76 1 1 0 = vP11_194) : Nodes.pack (P.drop 161) 23500 76 1 1 0 = vP11_161 :=
  Nodes.suffix (start := 161) (count := 3) (qP11_164 next) pP11_161

private noncomputable def vP11_158 : Nat :=
  fastBlock! P 23500 76 1 1 158 3 vP11_161

private theorem pP11_158 :
    Nodes.pack ((P.drop 158).take 3) 23500 76 1 1 vP11_161 = vP11_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_158 (next : Nodes.pack (P.drop 194) 23500 76 1 1 0 = vP11_194) : Nodes.pack (P.drop 158) 23500 76 1 1 0 = vP11_158 :=
  Nodes.suffix (start := 158) (count := 3) (qP11_161 next) pP11_158

private theorem pP11_155 :
    Nodes.pack ((P.drop 155).take 3) 23500 76 1 1 vP11_158 = vP11_155 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP11_155 (next : Nodes.pack (P.drop 194) 23500 76 1 1 0 = vP11_194) : Nodes.pack (P.drop 155) 23500 76 1 1 0 = vP11_155 :=
  Nodes.suffix (start := 155) (count := 3) (qP11_158 next) pP11_155

end Erdos699.Peaks.Eight.Ord0143.P232
