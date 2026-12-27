module

public import Erdos699.EightOrd0143Poly232AR1T1LEdges

/-!
# Rows 194 through 232 for form A, table L, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL11_230 : Nat :=
  fastBlock! L 23500 76 1 1 230 3 0

private theorem qL11_230 : Nodes.pack (L.drop 230) 23500 76 1 1 0 = vL11_230 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL11_227 : Nat :=
  fastBlock! L 23500 76 1 1 227 3 vL11_230

private theorem pL11_227 :
    Nodes.pack ((L.drop 227).take 3) 23500 76 1 1 vL11_230 = vL11_227 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_227 : Nodes.pack (L.drop 227) 23500 76 1 1 0 = vL11_227 :=
  Nodes.suffix (start := 227) (count := 3) qL11_230 pL11_227

private noncomputable def vL11_224 : Nat :=
  fastBlock! L 23500 76 1 1 224 3 vL11_227

private theorem pL11_224 :
    Nodes.pack ((L.drop 224).take 3) 23500 76 1 1 vL11_227 = vL11_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_224 : Nodes.pack (L.drop 224) 23500 76 1 1 0 = vL11_224 :=
  Nodes.suffix (start := 224) (count := 3) qL11_227 pL11_224

private noncomputable def vL11_221 : Nat :=
  fastBlock! L 23500 76 1 1 221 3 vL11_224

private theorem pL11_221 :
    Nodes.pack ((L.drop 221).take 3) 23500 76 1 1 vL11_224 = vL11_221 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_221 : Nodes.pack (L.drop 221) 23500 76 1 1 0 = vL11_221 :=
  Nodes.suffix (start := 221) (count := 3) qL11_224 pL11_221

private noncomputable def vL11_218 : Nat :=
  fastBlock! L 23500 76 1 1 218 3 vL11_221

private theorem pL11_218 :
    Nodes.pack ((L.drop 218).take 3) 23500 76 1 1 vL11_221 = vL11_218 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_218 : Nodes.pack (L.drop 218) 23500 76 1 1 0 = vL11_218 :=
  Nodes.suffix (start := 218) (count := 3) qL11_221 pL11_218

private noncomputable def vL11_215 : Nat :=
  fastBlock! L 23500 76 1 1 215 3 vL11_218

private theorem pL11_215 :
    Nodes.pack ((L.drop 215).take 3) 23500 76 1 1 vL11_218 = vL11_215 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_215 : Nodes.pack (L.drop 215) 23500 76 1 1 0 = vL11_215 :=
  Nodes.suffix (start := 215) (count := 3) qL11_218 pL11_215

private noncomputable def vL11_212 : Nat :=
  fastBlock! L 23500 76 1 1 212 3 vL11_215

private theorem pL11_212 :
    Nodes.pack ((L.drop 212).take 3) 23500 76 1 1 vL11_215 = vL11_212 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_212 : Nodes.pack (L.drop 212) 23500 76 1 1 0 = vL11_212 :=
  Nodes.suffix (start := 212) (count := 3) qL11_215 pL11_212

private noncomputable def vL11_209 : Nat :=
  fastBlock! L 23500 76 1 1 209 3 vL11_212

private theorem pL11_209 :
    Nodes.pack ((L.drop 209).take 3) 23500 76 1 1 vL11_212 = vL11_209 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_209 : Nodes.pack (L.drop 209) 23500 76 1 1 0 = vL11_209 :=
  Nodes.suffix (start := 209) (count := 3) qL11_212 pL11_209

private noncomputable def vL11_206 : Nat :=
  fastBlock! L 23500 76 1 1 206 3 vL11_209

private theorem pL11_206 :
    Nodes.pack ((L.drop 206).take 3) 23500 76 1 1 vL11_209 = vL11_206 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_206 : Nodes.pack (L.drop 206) 23500 76 1 1 0 = vL11_206 :=
  Nodes.suffix (start := 206) (count := 3) qL11_209 pL11_206

private noncomputable def vL11_203 : Nat :=
  fastBlock! L 23500 76 1 1 203 3 vL11_206

private theorem pL11_203 :
    Nodes.pack ((L.drop 203).take 3) 23500 76 1 1 vL11_206 = vL11_203 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_203 : Nodes.pack (L.drop 203) 23500 76 1 1 0 = vL11_203 :=
  Nodes.suffix (start := 203) (count := 3) qL11_206 pL11_203

private noncomputable def vL11_200 : Nat :=
  fastBlock! L 23500 76 1 1 200 3 vL11_203

private theorem pL11_200 :
    Nodes.pack ((L.drop 200).take 3) 23500 76 1 1 vL11_203 = vL11_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_200 : Nodes.pack (L.drop 200) 23500 76 1 1 0 = vL11_200 :=
  Nodes.suffix (start := 200) (count := 3) qL11_203 pL11_200

private noncomputable def vL11_197 : Nat :=
  fastBlock! L 23500 76 1 1 197 3 vL11_200

private theorem pL11_197 :
    Nodes.pack ((L.drop 197).take 3) 23500 76 1 1 vL11_200 = vL11_197 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_197 : Nodes.pack (L.drop 197) 23500 76 1 1 0 = vL11_197 :=
  Nodes.suffix (start := 197) (count := 3) qL11_200 pL11_197

private theorem pL11_194 :
    Nodes.pack ((L.drop 194).take 3) 23500 76 1 1 vL11_197 = vL11_194 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL11_194 : Nodes.pack (L.drop 194) 23500 76 1 1 0 = vL11_194 :=
  Nodes.suffix (start := 194) (count := 3) qL11_197 pL11_194

end Erdos699.Peaks.Eight.Ord0143.P232
