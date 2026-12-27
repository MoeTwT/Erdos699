module

public import Erdos699.EightOrd0143Poly232AR0T2REdges

/-!
# Rows 155 through 193 for form A, table R, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR02_191 : Nat :=
  fastBlock! R 23500 78 0 2 191 3 vR02_194

private theorem pR02_191 :
    Nodes.pack ((R.drop 191).take 3) 23500 78 0 2 vR02_194 = vR02_191 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_191 (next : Nodes.pack (R.drop 194) 23500 78 0 2 0 = vR02_194) : Nodes.pack (R.drop 191) 23500 78 0 2 0 = vR02_191 :=
  Nodes.suffix (start := 191) (count := 3) next pR02_191

private noncomputable def vR02_188 : Nat :=
  fastBlock! R 23500 78 0 2 188 3 vR02_191

private theorem pR02_188 :
    Nodes.pack ((R.drop 188).take 3) 23500 78 0 2 vR02_191 = vR02_188 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_188 (next : Nodes.pack (R.drop 194) 23500 78 0 2 0 = vR02_194) : Nodes.pack (R.drop 188) 23500 78 0 2 0 = vR02_188 :=
  Nodes.suffix (start := 188) (count := 3) (qR02_191 next) pR02_188

private noncomputable def vR02_185 : Nat :=
  fastBlock! R 23500 78 0 2 185 3 vR02_188

private theorem pR02_185 :
    Nodes.pack ((R.drop 185).take 3) 23500 78 0 2 vR02_188 = vR02_185 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_185 (next : Nodes.pack (R.drop 194) 23500 78 0 2 0 = vR02_194) : Nodes.pack (R.drop 185) 23500 78 0 2 0 = vR02_185 :=
  Nodes.suffix (start := 185) (count := 3) (qR02_188 next) pR02_185

private noncomputable def vR02_182 : Nat :=
  fastBlock! R 23500 78 0 2 182 3 vR02_185

private theorem pR02_182 :
    Nodes.pack ((R.drop 182).take 3) 23500 78 0 2 vR02_185 = vR02_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_182 (next : Nodes.pack (R.drop 194) 23500 78 0 2 0 = vR02_194) : Nodes.pack (R.drop 182) 23500 78 0 2 0 = vR02_182 :=
  Nodes.suffix (start := 182) (count := 3) (qR02_185 next) pR02_182

private noncomputable def vR02_179 : Nat :=
  fastBlock! R 23500 78 0 2 179 3 vR02_182

private theorem pR02_179 :
    Nodes.pack ((R.drop 179).take 3) 23500 78 0 2 vR02_182 = vR02_179 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_179 (next : Nodes.pack (R.drop 194) 23500 78 0 2 0 = vR02_194) : Nodes.pack (R.drop 179) 23500 78 0 2 0 = vR02_179 :=
  Nodes.suffix (start := 179) (count := 3) (qR02_182 next) pR02_179

private noncomputable def vR02_176 : Nat :=
  fastBlock! R 23500 78 0 2 176 3 vR02_179

private theorem pR02_176 :
    Nodes.pack ((R.drop 176).take 3) 23500 78 0 2 vR02_179 = vR02_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_176 (next : Nodes.pack (R.drop 194) 23500 78 0 2 0 = vR02_194) : Nodes.pack (R.drop 176) 23500 78 0 2 0 = vR02_176 :=
  Nodes.suffix (start := 176) (count := 3) (qR02_179 next) pR02_176

private noncomputable def vR02_173 : Nat :=
  fastBlock! R 23500 78 0 2 173 3 vR02_176

private theorem pR02_173 :
    Nodes.pack ((R.drop 173).take 3) 23500 78 0 2 vR02_176 = vR02_173 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_173 (next : Nodes.pack (R.drop 194) 23500 78 0 2 0 = vR02_194) : Nodes.pack (R.drop 173) 23500 78 0 2 0 = vR02_173 :=
  Nodes.suffix (start := 173) (count := 3) (qR02_176 next) pR02_173

private noncomputable def vR02_170 : Nat :=
  fastBlock! R 23500 78 0 2 170 3 vR02_173

private theorem pR02_170 :
    Nodes.pack ((R.drop 170).take 3) 23500 78 0 2 vR02_173 = vR02_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_170 (next : Nodes.pack (R.drop 194) 23500 78 0 2 0 = vR02_194) : Nodes.pack (R.drop 170) 23500 78 0 2 0 = vR02_170 :=
  Nodes.suffix (start := 170) (count := 3) (qR02_173 next) pR02_170

private noncomputable def vR02_167 : Nat :=
  fastBlock! R 23500 78 0 2 167 3 vR02_170

private theorem pR02_167 :
    Nodes.pack ((R.drop 167).take 3) 23500 78 0 2 vR02_170 = vR02_167 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_167 (next : Nodes.pack (R.drop 194) 23500 78 0 2 0 = vR02_194) : Nodes.pack (R.drop 167) 23500 78 0 2 0 = vR02_167 :=
  Nodes.suffix (start := 167) (count := 3) (qR02_170 next) pR02_167

private noncomputable def vR02_164 : Nat :=
  fastBlock! R 23500 78 0 2 164 3 vR02_167

private theorem pR02_164 :
    Nodes.pack ((R.drop 164).take 3) 23500 78 0 2 vR02_167 = vR02_164 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_164 (next : Nodes.pack (R.drop 194) 23500 78 0 2 0 = vR02_194) : Nodes.pack (R.drop 164) 23500 78 0 2 0 = vR02_164 :=
  Nodes.suffix (start := 164) (count := 3) (qR02_167 next) pR02_164

private noncomputable def vR02_161 : Nat :=
  fastBlock! R 23500 78 0 2 161 3 vR02_164

private theorem pR02_161 :
    Nodes.pack ((R.drop 161).take 3) 23500 78 0 2 vR02_164 = vR02_161 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_161 (next : Nodes.pack (R.drop 194) 23500 78 0 2 0 = vR02_194) : Nodes.pack (R.drop 161) 23500 78 0 2 0 = vR02_161 :=
  Nodes.suffix (start := 161) (count := 3) (qR02_164 next) pR02_161

private noncomputable def vR02_158 : Nat :=
  fastBlock! R 23500 78 0 2 158 3 vR02_161

private theorem pR02_158 :
    Nodes.pack ((R.drop 158).take 3) 23500 78 0 2 vR02_161 = vR02_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_158 (next : Nodes.pack (R.drop 194) 23500 78 0 2 0 = vR02_194) : Nodes.pack (R.drop 158) 23500 78 0 2 0 = vR02_158 :=
  Nodes.suffix (start := 158) (count := 3) (qR02_161 next) pR02_158

private theorem pR02_155 :
    Nodes.pack ((R.drop 155).take 3) 23500 78 0 2 vR02_158 = vR02_155 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR02_155 (next : Nodes.pack (R.drop 194) 23500 78 0 2 0 = vR02_194) : Nodes.pack (R.drop 155) 23500 78 0 2 0 = vR02_155 :=
  Nodes.suffix (start := 155) (count := 3) (qR02_158 next) pR02_155

end Erdos699.Peaks.Eight.Ord0143.P232
