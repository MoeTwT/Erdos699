module

public import Erdos699.EightOrd0143Poly232AR0T2LEdges

/-!
# Rows 194 through 232 for form A, table L, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL02_230 : Nat :=
  fastBlock! L 23500 78 0 2 230 3 0

private theorem qL02_230 : Nodes.pack (L.drop 230) 23500 78 0 2 0 = vL02_230 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL02_227 : Nat :=
  fastBlock! L 23500 78 0 2 227 3 vL02_230

private theorem pL02_227 :
    Nodes.pack ((L.drop 227).take 3) 23500 78 0 2 vL02_230 = vL02_227 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_227 : Nodes.pack (L.drop 227) 23500 78 0 2 0 = vL02_227 :=
  Nodes.suffix (start := 227) (count := 3) qL02_230 pL02_227

private noncomputable def vL02_224 : Nat :=
  fastBlock! L 23500 78 0 2 224 3 vL02_227

private theorem pL02_224 :
    Nodes.pack ((L.drop 224).take 3) 23500 78 0 2 vL02_227 = vL02_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_224 : Nodes.pack (L.drop 224) 23500 78 0 2 0 = vL02_224 :=
  Nodes.suffix (start := 224) (count := 3) qL02_227 pL02_224

private noncomputable def vL02_221 : Nat :=
  fastBlock! L 23500 78 0 2 221 3 vL02_224

private theorem pL02_221 :
    Nodes.pack ((L.drop 221).take 3) 23500 78 0 2 vL02_224 = vL02_221 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_221 : Nodes.pack (L.drop 221) 23500 78 0 2 0 = vL02_221 :=
  Nodes.suffix (start := 221) (count := 3) qL02_224 pL02_221

private noncomputable def vL02_218 : Nat :=
  fastBlock! L 23500 78 0 2 218 3 vL02_221

private theorem pL02_218 :
    Nodes.pack ((L.drop 218).take 3) 23500 78 0 2 vL02_221 = vL02_218 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_218 : Nodes.pack (L.drop 218) 23500 78 0 2 0 = vL02_218 :=
  Nodes.suffix (start := 218) (count := 3) qL02_221 pL02_218

private noncomputable def vL02_215 : Nat :=
  fastBlock! L 23500 78 0 2 215 3 vL02_218

private theorem pL02_215 :
    Nodes.pack ((L.drop 215).take 3) 23500 78 0 2 vL02_218 = vL02_215 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_215 : Nodes.pack (L.drop 215) 23500 78 0 2 0 = vL02_215 :=
  Nodes.suffix (start := 215) (count := 3) qL02_218 pL02_215

private noncomputable def vL02_212 : Nat :=
  fastBlock! L 23500 78 0 2 212 3 vL02_215

private theorem pL02_212 :
    Nodes.pack ((L.drop 212).take 3) 23500 78 0 2 vL02_215 = vL02_212 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_212 : Nodes.pack (L.drop 212) 23500 78 0 2 0 = vL02_212 :=
  Nodes.suffix (start := 212) (count := 3) qL02_215 pL02_212

private noncomputable def vL02_209 : Nat :=
  fastBlock! L 23500 78 0 2 209 3 vL02_212

private theorem pL02_209 :
    Nodes.pack ((L.drop 209).take 3) 23500 78 0 2 vL02_212 = vL02_209 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_209 : Nodes.pack (L.drop 209) 23500 78 0 2 0 = vL02_209 :=
  Nodes.suffix (start := 209) (count := 3) qL02_212 pL02_209

private noncomputable def vL02_206 : Nat :=
  fastBlock! L 23500 78 0 2 206 3 vL02_209

private theorem pL02_206 :
    Nodes.pack ((L.drop 206).take 3) 23500 78 0 2 vL02_209 = vL02_206 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_206 : Nodes.pack (L.drop 206) 23500 78 0 2 0 = vL02_206 :=
  Nodes.suffix (start := 206) (count := 3) qL02_209 pL02_206

private noncomputable def vL02_203 : Nat :=
  fastBlock! L 23500 78 0 2 203 3 vL02_206

private theorem pL02_203 :
    Nodes.pack ((L.drop 203).take 3) 23500 78 0 2 vL02_206 = vL02_203 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_203 : Nodes.pack (L.drop 203) 23500 78 0 2 0 = vL02_203 :=
  Nodes.suffix (start := 203) (count := 3) qL02_206 pL02_203

private noncomputable def vL02_200 : Nat :=
  fastBlock! L 23500 78 0 2 200 3 vL02_203

private theorem pL02_200 :
    Nodes.pack ((L.drop 200).take 3) 23500 78 0 2 vL02_203 = vL02_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_200 : Nodes.pack (L.drop 200) 23500 78 0 2 0 = vL02_200 :=
  Nodes.suffix (start := 200) (count := 3) qL02_203 pL02_200

private noncomputable def vL02_197 : Nat :=
  fastBlock! L 23500 78 0 2 197 3 vL02_200

private theorem pL02_197 :
    Nodes.pack ((L.drop 197).take 3) 23500 78 0 2 vL02_200 = vL02_197 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_197 : Nodes.pack (L.drop 197) 23500 78 0 2 0 = vL02_197 :=
  Nodes.suffix (start := 197) (count := 3) qL02_200 pL02_197

private theorem pL02_194 :
    Nodes.pack ((L.drop 194).take 3) 23500 78 0 2 vL02_197 = vL02_194 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL02_194 : Nodes.pack (L.drop 194) 23500 78 0 2 0 = vL02_194 :=
  Nodes.suffix (start := 194) (count := 3) qL02_197 pL02_194

end Erdos699.Peaks.Eight.Ord0143.P232
