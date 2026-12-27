module

public import Erdos699.EightOrd0143Poly232AR0T2REdges

/-!
# Rows 194 through 232 for form A, table R, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR02_230 : Nat :=
  fastBlock! R 23500 78 0 2 230 3 0

private theorem qR02_230 : Nodes.pack (R.drop 230) 23500 78 0 2 0 = vR02_230 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR02_227 : Nat :=
  fastBlock! R 23500 78 0 2 227 3 vR02_230

private theorem pR02_227 :
    Nodes.pack ((R.drop 227).take 3) 23500 78 0 2 vR02_230 = vR02_227 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_227 : Nodes.pack (R.drop 227) 23500 78 0 2 0 = vR02_227 :=
  Nodes.suffix (start := 227) (count := 3) qR02_230 pR02_227

private noncomputable def vR02_224 : Nat :=
  fastBlock! R 23500 78 0 2 224 3 vR02_227

private theorem pR02_224 :
    Nodes.pack ((R.drop 224).take 3) 23500 78 0 2 vR02_227 = vR02_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_224 : Nodes.pack (R.drop 224) 23500 78 0 2 0 = vR02_224 :=
  Nodes.suffix (start := 224) (count := 3) qR02_227 pR02_224

private noncomputable def vR02_221 : Nat :=
  fastBlock! R 23500 78 0 2 221 3 vR02_224

private theorem pR02_221 :
    Nodes.pack ((R.drop 221).take 3) 23500 78 0 2 vR02_224 = vR02_221 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_221 : Nodes.pack (R.drop 221) 23500 78 0 2 0 = vR02_221 :=
  Nodes.suffix (start := 221) (count := 3) qR02_224 pR02_221

private noncomputable def vR02_218 : Nat :=
  fastBlock! R 23500 78 0 2 218 3 vR02_221

private theorem pR02_218 :
    Nodes.pack ((R.drop 218).take 3) 23500 78 0 2 vR02_221 = vR02_218 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_218 : Nodes.pack (R.drop 218) 23500 78 0 2 0 = vR02_218 :=
  Nodes.suffix (start := 218) (count := 3) qR02_221 pR02_218

private noncomputable def vR02_215 : Nat :=
  fastBlock! R 23500 78 0 2 215 3 vR02_218

private theorem pR02_215 :
    Nodes.pack ((R.drop 215).take 3) 23500 78 0 2 vR02_218 = vR02_215 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_215 : Nodes.pack (R.drop 215) 23500 78 0 2 0 = vR02_215 :=
  Nodes.suffix (start := 215) (count := 3) qR02_218 pR02_215

private noncomputable def vR02_212 : Nat :=
  fastBlock! R 23500 78 0 2 212 3 vR02_215

private theorem pR02_212 :
    Nodes.pack ((R.drop 212).take 3) 23500 78 0 2 vR02_215 = vR02_212 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_212 : Nodes.pack (R.drop 212) 23500 78 0 2 0 = vR02_212 :=
  Nodes.suffix (start := 212) (count := 3) qR02_215 pR02_212

private noncomputable def vR02_209 : Nat :=
  fastBlock! R 23500 78 0 2 209 3 vR02_212

private theorem pR02_209 :
    Nodes.pack ((R.drop 209).take 3) 23500 78 0 2 vR02_212 = vR02_209 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_209 : Nodes.pack (R.drop 209) 23500 78 0 2 0 = vR02_209 :=
  Nodes.suffix (start := 209) (count := 3) qR02_212 pR02_209

private noncomputable def vR02_206 : Nat :=
  fastBlock! R 23500 78 0 2 206 3 vR02_209

private theorem pR02_206 :
    Nodes.pack ((R.drop 206).take 3) 23500 78 0 2 vR02_209 = vR02_206 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_206 : Nodes.pack (R.drop 206) 23500 78 0 2 0 = vR02_206 :=
  Nodes.suffix (start := 206) (count := 3) qR02_209 pR02_206

private noncomputable def vR02_203 : Nat :=
  fastBlock! R 23500 78 0 2 203 3 vR02_206

private theorem pR02_203 :
    Nodes.pack ((R.drop 203).take 3) 23500 78 0 2 vR02_206 = vR02_203 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_203 : Nodes.pack (R.drop 203) 23500 78 0 2 0 = vR02_203 :=
  Nodes.suffix (start := 203) (count := 3) qR02_206 pR02_203

private noncomputable def vR02_200 : Nat :=
  fastBlock! R 23500 78 0 2 200 3 vR02_203

private theorem pR02_200 :
    Nodes.pack ((R.drop 200).take 3) 23500 78 0 2 vR02_203 = vR02_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_200 : Nodes.pack (R.drop 200) 23500 78 0 2 0 = vR02_200 :=
  Nodes.suffix (start := 200) (count := 3) qR02_203 pR02_200

private noncomputable def vR02_197 : Nat :=
  fastBlock! R 23500 78 0 2 197 3 vR02_200

private theorem pR02_197 :
    Nodes.pack ((R.drop 197).take 3) 23500 78 0 2 vR02_200 = vR02_197 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_197 : Nodes.pack (R.drop 197) 23500 78 0 2 0 = vR02_197 :=
  Nodes.suffix (start := 197) (count := 3) qR02_200 pR02_197

private theorem pR02_194 :
    Nodes.pack ((R.drop 194).take 3) 23500 78 0 2 vR02_197 = vR02_194 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR02_194 : Nodes.pack (R.drop 194) 23500 78 0 2 0 = vR02_194 :=
  Nodes.suffix (start := 194) (count := 3) qR02_197 pR02_194

end Erdos699.Peaks.Eight.Ord0143.P232
