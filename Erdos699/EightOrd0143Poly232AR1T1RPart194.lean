module

public import Erdos699.EightOrd0143Poly232AR1T1REdges

/-!
# Rows 194 through 232 for form A, table R, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR11_230 : Nat :=
  fastBlock! R 23500 76 1 1 230 3 0

private theorem qR11_230 : Nodes.pack (R.drop 230) 23500 76 1 1 0 = vR11_230 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR11_227 : Nat :=
  fastBlock! R 23500 76 1 1 227 3 vR11_230

private theorem pR11_227 :
    Nodes.pack ((R.drop 227).take 3) 23500 76 1 1 vR11_230 = vR11_227 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_227 : Nodes.pack (R.drop 227) 23500 76 1 1 0 = vR11_227 :=
  Nodes.suffix (start := 227) (count := 3) qR11_230 pR11_227

private noncomputable def vR11_224 : Nat :=
  fastBlock! R 23500 76 1 1 224 3 vR11_227

private theorem pR11_224 :
    Nodes.pack ((R.drop 224).take 3) 23500 76 1 1 vR11_227 = vR11_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_224 : Nodes.pack (R.drop 224) 23500 76 1 1 0 = vR11_224 :=
  Nodes.suffix (start := 224) (count := 3) qR11_227 pR11_224

private noncomputable def vR11_221 : Nat :=
  fastBlock! R 23500 76 1 1 221 3 vR11_224

private theorem pR11_221 :
    Nodes.pack ((R.drop 221).take 3) 23500 76 1 1 vR11_224 = vR11_221 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_221 : Nodes.pack (R.drop 221) 23500 76 1 1 0 = vR11_221 :=
  Nodes.suffix (start := 221) (count := 3) qR11_224 pR11_221

private noncomputable def vR11_218 : Nat :=
  fastBlock! R 23500 76 1 1 218 3 vR11_221

private theorem pR11_218 :
    Nodes.pack ((R.drop 218).take 3) 23500 76 1 1 vR11_221 = vR11_218 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_218 : Nodes.pack (R.drop 218) 23500 76 1 1 0 = vR11_218 :=
  Nodes.suffix (start := 218) (count := 3) qR11_221 pR11_218

private noncomputable def vR11_215 : Nat :=
  fastBlock! R 23500 76 1 1 215 3 vR11_218

private theorem pR11_215 :
    Nodes.pack ((R.drop 215).take 3) 23500 76 1 1 vR11_218 = vR11_215 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_215 : Nodes.pack (R.drop 215) 23500 76 1 1 0 = vR11_215 :=
  Nodes.suffix (start := 215) (count := 3) qR11_218 pR11_215

private noncomputable def vR11_212 : Nat :=
  fastBlock! R 23500 76 1 1 212 3 vR11_215

private theorem pR11_212 :
    Nodes.pack ((R.drop 212).take 3) 23500 76 1 1 vR11_215 = vR11_212 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_212 : Nodes.pack (R.drop 212) 23500 76 1 1 0 = vR11_212 :=
  Nodes.suffix (start := 212) (count := 3) qR11_215 pR11_212

private noncomputable def vR11_209 : Nat :=
  fastBlock! R 23500 76 1 1 209 3 vR11_212

private theorem pR11_209 :
    Nodes.pack ((R.drop 209).take 3) 23500 76 1 1 vR11_212 = vR11_209 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_209 : Nodes.pack (R.drop 209) 23500 76 1 1 0 = vR11_209 :=
  Nodes.suffix (start := 209) (count := 3) qR11_212 pR11_209

private noncomputable def vR11_206 : Nat :=
  fastBlock! R 23500 76 1 1 206 3 vR11_209

private theorem pR11_206 :
    Nodes.pack ((R.drop 206).take 3) 23500 76 1 1 vR11_209 = vR11_206 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_206 : Nodes.pack (R.drop 206) 23500 76 1 1 0 = vR11_206 :=
  Nodes.suffix (start := 206) (count := 3) qR11_209 pR11_206

private noncomputable def vR11_203 : Nat :=
  fastBlock! R 23500 76 1 1 203 3 vR11_206

private theorem pR11_203 :
    Nodes.pack ((R.drop 203).take 3) 23500 76 1 1 vR11_206 = vR11_203 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_203 : Nodes.pack (R.drop 203) 23500 76 1 1 0 = vR11_203 :=
  Nodes.suffix (start := 203) (count := 3) qR11_206 pR11_203

private noncomputable def vR11_200 : Nat :=
  fastBlock! R 23500 76 1 1 200 3 vR11_203

private theorem pR11_200 :
    Nodes.pack ((R.drop 200).take 3) 23500 76 1 1 vR11_203 = vR11_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_200 : Nodes.pack (R.drop 200) 23500 76 1 1 0 = vR11_200 :=
  Nodes.suffix (start := 200) (count := 3) qR11_203 pR11_200

private noncomputable def vR11_197 : Nat :=
  fastBlock! R 23500 76 1 1 197 3 vR11_200

private theorem pR11_197 :
    Nodes.pack ((R.drop 197).take 3) 23500 76 1 1 vR11_200 = vR11_197 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_197 : Nodes.pack (R.drop 197) 23500 76 1 1 0 = vR11_197 :=
  Nodes.suffix (start := 197) (count := 3) qR11_200 pR11_197

private theorem pR11_194 :
    Nodes.pack ((R.drop 194).take 3) 23500 76 1 1 vR11_197 = vR11_194 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR11_194 : Nodes.pack (R.drop 194) 23500 76 1 1 0 = vR11_194 :=
  Nodes.suffix (start := 194) (count := 3) qR11_197 pR11_194

end Erdos699.Peaks.Eight.Ord0143.P232
