module

public import Erdos699.EightOrd0143Poly232AR0T2LEdges

/-!
# Rows 155 through 193 for form A, table L, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL02_191 : Nat :=
  fastBlock! L 23500 78 0 2 191 3 vL02_194

private theorem pL02_191 :
    Nodes.pack ((L.drop 191).take 3) 23500 78 0 2 vL02_194 = vL02_191 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_191 (next : Nodes.pack (L.drop 194) 23500 78 0 2 0 = vL02_194) : Nodes.pack (L.drop 191) 23500 78 0 2 0 = vL02_191 :=
  Nodes.suffix (start := 191) (count := 3) next pL02_191

private noncomputable def vL02_188 : Nat :=
  fastBlock! L 23500 78 0 2 188 3 vL02_191

private theorem pL02_188 :
    Nodes.pack ((L.drop 188).take 3) 23500 78 0 2 vL02_191 = vL02_188 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_188 (next : Nodes.pack (L.drop 194) 23500 78 0 2 0 = vL02_194) : Nodes.pack (L.drop 188) 23500 78 0 2 0 = vL02_188 :=
  Nodes.suffix (start := 188) (count := 3) (qL02_191 next) pL02_188

private noncomputable def vL02_185 : Nat :=
  fastBlock! L 23500 78 0 2 185 3 vL02_188

private theorem pL02_185 :
    Nodes.pack ((L.drop 185).take 3) 23500 78 0 2 vL02_188 = vL02_185 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_185 (next : Nodes.pack (L.drop 194) 23500 78 0 2 0 = vL02_194) : Nodes.pack (L.drop 185) 23500 78 0 2 0 = vL02_185 :=
  Nodes.suffix (start := 185) (count := 3) (qL02_188 next) pL02_185

private noncomputable def vL02_182 : Nat :=
  fastBlock! L 23500 78 0 2 182 3 vL02_185

private theorem pL02_182 :
    Nodes.pack ((L.drop 182).take 3) 23500 78 0 2 vL02_185 = vL02_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_182 (next : Nodes.pack (L.drop 194) 23500 78 0 2 0 = vL02_194) : Nodes.pack (L.drop 182) 23500 78 0 2 0 = vL02_182 :=
  Nodes.suffix (start := 182) (count := 3) (qL02_185 next) pL02_182

private noncomputable def vL02_179 : Nat :=
  fastBlock! L 23500 78 0 2 179 3 vL02_182

private theorem pL02_179 :
    Nodes.pack ((L.drop 179).take 3) 23500 78 0 2 vL02_182 = vL02_179 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_179 (next : Nodes.pack (L.drop 194) 23500 78 0 2 0 = vL02_194) : Nodes.pack (L.drop 179) 23500 78 0 2 0 = vL02_179 :=
  Nodes.suffix (start := 179) (count := 3) (qL02_182 next) pL02_179

private noncomputable def vL02_176 : Nat :=
  fastBlock! L 23500 78 0 2 176 3 vL02_179

private theorem pL02_176 :
    Nodes.pack ((L.drop 176).take 3) 23500 78 0 2 vL02_179 = vL02_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_176 (next : Nodes.pack (L.drop 194) 23500 78 0 2 0 = vL02_194) : Nodes.pack (L.drop 176) 23500 78 0 2 0 = vL02_176 :=
  Nodes.suffix (start := 176) (count := 3) (qL02_179 next) pL02_176

private noncomputable def vL02_173 : Nat :=
  fastBlock! L 23500 78 0 2 173 3 vL02_176

private theorem pL02_173 :
    Nodes.pack ((L.drop 173).take 3) 23500 78 0 2 vL02_176 = vL02_173 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_173 (next : Nodes.pack (L.drop 194) 23500 78 0 2 0 = vL02_194) : Nodes.pack (L.drop 173) 23500 78 0 2 0 = vL02_173 :=
  Nodes.suffix (start := 173) (count := 3) (qL02_176 next) pL02_173

private noncomputable def vL02_170 : Nat :=
  fastBlock! L 23500 78 0 2 170 3 vL02_173

private theorem pL02_170 :
    Nodes.pack ((L.drop 170).take 3) 23500 78 0 2 vL02_173 = vL02_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_170 (next : Nodes.pack (L.drop 194) 23500 78 0 2 0 = vL02_194) : Nodes.pack (L.drop 170) 23500 78 0 2 0 = vL02_170 :=
  Nodes.suffix (start := 170) (count := 3) (qL02_173 next) pL02_170

private noncomputable def vL02_167 : Nat :=
  fastBlock! L 23500 78 0 2 167 3 vL02_170

private theorem pL02_167 :
    Nodes.pack ((L.drop 167).take 3) 23500 78 0 2 vL02_170 = vL02_167 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_167 (next : Nodes.pack (L.drop 194) 23500 78 0 2 0 = vL02_194) : Nodes.pack (L.drop 167) 23500 78 0 2 0 = vL02_167 :=
  Nodes.suffix (start := 167) (count := 3) (qL02_170 next) pL02_167

private noncomputable def vL02_164 : Nat :=
  fastBlock! L 23500 78 0 2 164 3 vL02_167

private theorem pL02_164 :
    Nodes.pack ((L.drop 164).take 3) 23500 78 0 2 vL02_167 = vL02_164 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_164 (next : Nodes.pack (L.drop 194) 23500 78 0 2 0 = vL02_194) : Nodes.pack (L.drop 164) 23500 78 0 2 0 = vL02_164 :=
  Nodes.suffix (start := 164) (count := 3) (qL02_167 next) pL02_164

private noncomputable def vL02_161 : Nat :=
  fastBlock! L 23500 78 0 2 161 3 vL02_164

private theorem pL02_161 :
    Nodes.pack ((L.drop 161).take 3) 23500 78 0 2 vL02_164 = vL02_161 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_161 (next : Nodes.pack (L.drop 194) 23500 78 0 2 0 = vL02_194) : Nodes.pack (L.drop 161) 23500 78 0 2 0 = vL02_161 :=
  Nodes.suffix (start := 161) (count := 3) (qL02_164 next) pL02_161

private noncomputable def vL02_158 : Nat :=
  fastBlock! L 23500 78 0 2 158 3 vL02_161

private theorem pL02_158 :
    Nodes.pack ((L.drop 158).take 3) 23500 78 0 2 vL02_161 = vL02_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_158 (next : Nodes.pack (L.drop 194) 23500 78 0 2 0 = vL02_194) : Nodes.pack (L.drop 158) 23500 78 0 2 0 = vL02_158 :=
  Nodes.suffix (start := 158) (count := 3) (qL02_161 next) pL02_158

private theorem pL02_155 :
    Nodes.pack ((L.drop 155).take 3) 23500 78 0 2 vL02_158 = vL02_155 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL02_155 (next : Nodes.pack (L.drop 194) 23500 78 0 2 0 = vL02_194) : Nodes.pack (L.drop 155) 23500 78 0 2 0 = vL02_155 :=
  Nodes.suffix (start := 155) (count := 3) (qL02_158 next) pL02_155

end Erdos699.Peaks.Eight.Ord0143.P232
