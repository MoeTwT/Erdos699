module

public import Erdos699.EightOrd0143Poly232AR1T1LEdges

/-!
# Rows 155 through 193 for form A, table L, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL11_191 : Nat :=
  fastBlock! L 23500 76 1 1 191 3 vL11_194

private theorem pL11_191 :
    Nodes.pack ((L.drop 191).take 3) 23500 76 1 1 vL11_194 = vL11_191 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_191 (next : Nodes.pack (L.drop 194) 23500 76 1 1 0 = vL11_194) : Nodes.pack (L.drop 191) 23500 76 1 1 0 = vL11_191 :=
  Nodes.suffix (start := 191) (count := 3) next pL11_191

private noncomputable def vL11_188 : Nat :=
  fastBlock! L 23500 76 1 1 188 3 vL11_191

private theorem pL11_188 :
    Nodes.pack ((L.drop 188).take 3) 23500 76 1 1 vL11_191 = vL11_188 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_188 (next : Nodes.pack (L.drop 194) 23500 76 1 1 0 = vL11_194) : Nodes.pack (L.drop 188) 23500 76 1 1 0 = vL11_188 :=
  Nodes.suffix (start := 188) (count := 3) (qL11_191 next) pL11_188

private noncomputable def vL11_185 : Nat :=
  fastBlock! L 23500 76 1 1 185 3 vL11_188

private theorem pL11_185 :
    Nodes.pack ((L.drop 185).take 3) 23500 76 1 1 vL11_188 = vL11_185 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_185 (next : Nodes.pack (L.drop 194) 23500 76 1 1 0 = vL11_194) : Nodes.pack (L.drop 185) 23500 76 1 1 0 = vL11_185 :=
  Nodes.suffix (start := 185) (count := 3) (qL11_188 next) pL11_185

private noncomputable def vL11_182 : Nat :=
  fastBlock! L 23500 76 1 1 182 3 vL11_185

private theorem pL11_182 :
    Nodes.pack ((L.drop 182).take 3) 23500 76 1 1 vL11_185 = vL11_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_182 (next : Nodes.pack (L.drop 194) 23500 76 1 1 0 = vL11_194) : Nodes.pack (L.drop 182) 23500 76 1 1 0 = vL11_182 :=
  Nodes.suffix (start := 182) (count := 3) (qL11_185 next) pL11_182

private noncomputable def vL11_179 : Nat :=
  fastBlock! L 23500 76 1 1 179 3 vL11_182

private theorem pL11_179 :
    Nodes.pack ((L.drop 179).take 3) 23500 76 1 1 vL11_182 = vL11_179 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_179 (next : Nodes.pack (L.drop 194) 23500 76 1 1 0 = vL11_194) : Nodes.pack (L.drop 179) 23500 76 1 1 0 = vL11_179 :=
  Nodes.suffix (start := 179) (count := 3) (qL11_182 next) pL11_179

private noncomputable def vL11_176 : Nat :=
  fastBlock! L 23500 76 1 1 176 3 vL11_179

private theorem pL11_176 :
    Nodes.pack ((L.drop 176).take 3) 23500 76 1 1 vL11_179 = vL11_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_176 (next : Nodes.pack (L.drop 194) 23500 76 1 1 0 = vL11_194) : Nodes.pack (L.drop 176) 23500 76 1 1 0 = vL11_176 :=
  Nodes.suffix (start := 176) (count := 3) (qL11_179 next) pL11_176

private noncomputable def vL11_173 : Nat :=
  fastBlock! L 23500 76 1 1 173 3 vL11_176

private theorem pL11_173 :
    Nodes.pack ((L.drop 173).take 3) 23500 76 1 1 vL11_176 = vL11_173 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_173 (next : Nodes.pack (L.drop 194) 23500 76 1 1 0 = vL11_194) : Nodes.pack (L.drop 173) 23500 76 1 1 0 = vL11_173 :=
  Nodes.suffix (start := 173) (count := 3) (qL11_176 next) pL11_173

private noncomputable def vL11_170 : Nat :=
  fastBlock! L 23500 76 1 1 170 3 vL11_173

private theorem pL11_170 :
    Nodes.pack ((L.drop 170).take 3) 23500 76 1 1 vL11_173 = vL11_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_170 (next : Nodes.pack (L.drop 194) 23500 76 1 1 0 = vL11_194) : Nodes.pack (L.drop 170) 23500 76 1 1 0 = vL11_170 :=
  Nodes.suffix (start := 170) (count := 3) (qL11_173 next) pL11_170

private noncomputable def vL11_167 : Nat :=
  fastBlock! L 23500 76 1 1 167 3 vL11_170

private theorem pL11_167 :
    Nodes.pack ((L.drop 167).take 3) 23500 76 1 1 vL11_170 = vL11_167 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_167 (next : Nodes.pack (L.drop 194) 23500 76 1 1 0 = vL11_194) : Nodes.pack (L.drop 167) 23500 76 1 1 0 = vL11_167 :=
  Nodes.suffix (start := 167) (count := 3) (qL11_170 next) pL11_167

private noncomputable def vL11_164 : Nat :=
  fastBlock! L 23500 76 1 1 164 3 vL11_167

private theorem pL11_164 :
    Nodes.pack ((L.drop 164).take 3) 23500 76 1 1 vL11_167 = vL11_164 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_164 (next : Nodes.pack (L.drop 194) 23500 76 1 1 0 = vL11_194) : Nodes.pack (L.drop 164) 23500 76 1 1 0 = vL11_164 :=
  Nodes.suffix (start := 164) (count := 3) (qL11_167 next) pL11_164

private noncomputable def vL11_161 : Nat :=
  fastBlock! L 23500 76 1 1 161 3 vL11_164

private theorem pL11_161 :
    Nodes.pack ((L.drop 161).take 3) 23500 76 1 1 vL11_164 = vL11_161 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_161 (next : Nodes.pack (L.drop 194) 23500 76 1 1 0 = vL11_194) : Nodes.pack (L.drop 161) 23500 76 1 1 0 = vL11_161 :=
  Nodes.suffix (start := 161) (count := 3) (qL11_164 next) pL11_161

private noncomputable def vL11_158 : Nat :=
  fastBlock! L 23500 76 1 1 158 3 vL11_161

private theorem pL11_158 :
    Nodes.pack ((L.drop 158).take 3) 23500 76 1 1 vL11_161 = vL11_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_158 (next : Nodes.pack (L.drop 194) 23500 76 1 1 0 = vL11_194) : Nodes.pack (L.drop 158) 23500 76 1 1 0 = vL11_158 :=
  Nodes.suffix (start := 158) (count := 3) (qL11_161 next) pL11_158

private theorem pL11_155 :
    Nodes.pack ((L.drop 155).take 3) 23500 76 1 1 vL11_158 = vL11_155 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL11_155 (next : Nodes.pack (L.drop 194) 23500 76 1 1 0 = vL11_194) : Nodes.pack (L.drop 155) 23500 76 1 1 0 = vL11_155 :=
  Nodes.suffix (start := 155) (count := 3) (qL11_158 next) pL11_155

end Erdos699.Peaks.Eight.Ord0143.P232
