module

public import Erdos699.EightOrd0143Poly232AR1T1REdges

/-!
# Rows 155 through 193 for form A, table R, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR11_191 : Nat :=
  fastBlock! R 23500 76 1 1 191 3 vR11_194

private theorem pR11_191 :
    Nodes.pack ((R.drop 191).take 3) 23500 76 1 1 vR11_194 = vR11_191 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_191 (next : Nodes.pack (R.drop 194) 23500 76 1 1 0 = vR11_194) : Nodes.pack (R.drop 191) 23500 76 1 1 0 = vR11_191 :=
  Nodes.suffix (start := 191) (count := 3) next pR11_191

private noncomputable def vR11_188 : Nat :=
  fastBlock! R 23500 76 1 1 188 3 vR11_191

private theorem pR11_188 :
    Nodes.pack ((R.drop 188).take 3) 23500 76 1 1 vR11_191 = vR11_188 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_188 (next : Nodes.pack (R.drop 194) 23500 76 1 1 0 = vR11_194) : Nodes.pack (R.drop 188) 23500 76 1 1 0 = vR11_188 :=
  Nodes.suffix (start := 188) (count := 3) (qR11_191 next) pR11_188

private noncomputable def vR11_185 : Nat :=
  fastBlock! R 23500 76 1 1 185 3 vR11_188

private theorem pR11_185 :
    Nodes.pack ((R.drop 185).take 3) 23500 76 1 1 vR11_188 = vR11_185 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_185 (next : Nodes.pack (R.drop 194) 23500 76 1 1 0 = vR11_194) : Nodes.pack (R.drop 185) 23500 76 1 1 0 = vR11_185 :=
  Nodes.suffix (start := 185) (count := 3) (qR11_188 next) pR11_185

private noncomputable def vR11_182 : Nat :=
  fastBlock! R 23500 76 1 1 182 3 vR11_185

private theorem pR11_182 :
    Nodes.pack ((R.drop 182).take 3) 23500 76 1 1 vR11_185 = vR11_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_182 (next : Nodes.pack (R.drop 194) 23500 76 1 1 0 = vR11_194) : Nodes.pack (R.drop 182) 23500 76 1 1 0 = vR11_182 :=
  Nodes.suffix (start := 182) (count := 3) (qR11_185 next) pR11_182

private noncomputable def vR11_179 : Nat :=
  fastBlock! R 23500 76 1 1 179 3 vR11_182

private theorem pR11_179 :
    Nodes.pack ((R.drop 179).take 3) 23500 76 1 1 vR11_182 = vR11_179 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_179 (next : Nodes.pack (R.drop 194) 23500 76 1 1 0 = vR11_194) : Nodes.pack (R.drop 179) 23500 76 1 1 0 = vR11_179 :=
  Nodes.suffix (start := 179) (count := 3) (qR11_182 next) pR11_179

private noncomputable def vR11_176 : Nat :=
  fastBlock! R 23500 76 1 1 176 3 vR11_179

private theorem pR11_176 :
    Nodes.pack ((R.drop 176).take 3) 23500 76 1 1 vR11_179 = vR11_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_176 (next : Nodes.pack (R.drop 194) 23500 76 1 1 0 = vR11_194) : Nodes.pack (R.drop 176) 23500 76 1 1 0 = vR11_176 :=
  Nodes.suffix (start := 176) (count := 3) (qR11_179 next) pR11_176

private noncomputable def vR11_173 : Nat :=
  fastBlock! R 23500 76 1 1 173 3 vR11_176

private theorem pR11_173 :
    Nodes.pack ((R.drop 173).take 3) 23500 76 1 1 vR11_176 = vR11_173 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_173 (next : Nodes.pack (R.drop 194) 23500 76 1 1 0 = vR11_194) : Nodes.pack (R.drop 173) 23500 76 1 1 0 = vR11_173 :=
  Nodes.suffix (start := 173) (count := 3) (qR11_176 next) pR11_173

private noncomputable def vR11_170 : Nat :=
  fastBlock! R 23500 76 1 1 170 3 vR11_173

private theorem pR11_170 :
    Nodes.pack ((R.drop 170).take 3) 23500 76 1 1 vR11_173 = vR11_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_170 (next : Nodes.pack (R.drop 194) 23500 76 1 1 0 = vR11_194) : Nodes.pack (R.drop 170) 23500 76 1 1 0 = vR11_170 :=
  Nodes.suffix (start := 170) (count := 3) (qR11_173 next) pR11_170

private noncomputable def vR11_167 : Nat :=
  fastBlock! R 23500 76 1 1 167 3 vR11_170

private theorem pR11_167 :
    Nodes.pack ((R.drop 167).take 3) 23500 76 1 1 vR11_170 = vR11_167 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_167 (next : Nodes.pack (R.drop 194) 23500 76 1 1 0 = vR11_194) : Nodes.pack (R.drop 167) 23500 76 1 1 0 = vR11_167 :=
  Nodes.suffix (start := 167) (count := 3) (qR11_170 next) pR11_167

private noncomputable def vR11_164 : Nat :=
  fastBlock! R 23500 76 1 1 164 3 vR11_167

private theorem pR11_164 :
    Nodes.pack ((R.drop 164).take 3) 23500 76 1 1 vR11_167 = vR11_164 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_164 (next : Nodes.pack (R.drop 194) 23500 76 1 1 0 = vR11_194) : Nodes.pack (R.drop 164) 23500 76 1 1 0 = vR11_164 :=
  Nodes.suffix (start := 164) (count := 3) (qR11_167 next) pR11_164

private noncomputable def vR11_161 : Nat :=
  fastBlock! R 23500 76 1 1 161 3 vR11_164

private theorem pR11_161 :
    Nodes.pack ((R.drop 161).take 3) 23500 76 1 1 vR11_164 = vR11_161 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_161 (next : Nodes.pack (R.drop 194) 23500 76 1 1 0 = vR11_194) : Nodes.pack (R.drop 161) 23500 76 1 1 0 = vR11_161 :=
  Nodes.suffix (start := 161) (count := 3) (qR11_164 next) pR11_161

private noncomputable def vR11_158 : Nat :=
  fastBlock! R 23500 76 1 1 158 3 vR11_161

private theorem pR11_158 :
    Nodes.pack ((R.drop 158).take 3) 23500 76 1 1 vR11_161 = vR11_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_158 (next : Nodes.pack (R.drop 194) 23500 76 1 1 0 = vR11_194) : Nodes.pack (R.drop 158) 23500 76 1 1 0 = vR11_158 :=
  Nodes.suffix (start := 158) (count := 3) (qR11_161 next) pR11_158

private theorem pR11_155 :
    Nodes.pack ((R.drop 155).take 3) 23500 76 1 1 vR11_158 = vR11_155 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR11_155 (next : Nodes.pack (R.drop 194) 23500 76 1 1 0 = vR11_194) : Nodes.pack (R.drop 155) 23500 76 1 1 0 = vR11_155 :=
  Nodes.suffix (start := 155) (count := 3) (qR11_158 next) pR11_155

end Erdos699.Peaks.Eight.Ord0143.P232
