module

public import Erdos699.EightOrd0143Poly232BR1T1PEdges

/-!
# Rows 194 through 232 for form B, table P, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP11_230 : Nat :=
  fastBlock! P 23500 76 1 1 230 3 0

private theorem qP11_230 : Nodes.pack (P.drop 230) 23500 76 1 1 0 = vP11_230 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP11_227 : Nat :=
  fastBlock! P 23500 76 1 1 227 3 vP11_230

private theorem pP11_227 :
    Nodes.pack ((P.drop 227).take 3) 23500 76 1 1 vP11_230 = vP11_227 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_227 : Nodes.pack (P.drop 227) 23500 76 1 1 0 = vP11_227 :=
  Nodes.suffix (start := 227) (count := 3) qP11_230 pP11_227

private noncomputable def vP11_224 : Nat :=
  fastBlock! P 23500 76 1 1 224 3 vP11_227

private theorem pP11_224 :
    Nodes.pack ((P.drop 224).take 3) 23500 76 1 1 vP11_227 = vP11_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_224 : Nodes.pack (P.drop 224) 23500 76 1 1 0 = vP11_224 :=
  Nodes.suffix (start := 224) (count := 3) qP11_227 pP11_224

private noncomputable def vP11_221 : Nat :=
  fastBlock! P 23500 76 1 1 221 3 vP11_224

private theorem pP11_221 :
    Nodes.pack ((P.drop 221).take 3) 23500 76 1 1 vP11_224 = vP11_221 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_221 : Nodes.pack (P.drop 221) 23500 76 1 1 0 = vP11_221 :=
  Nodes.suffix (start := 221) (count := 3) qP11_224 pP11_221

private noncomputable def vP11_218 : Nat :=
  fastBlock! P 23500 76 1 1 218 3 vP11_221

private theorem pP11_218 :
    Nodes.pack ((P.drop 218).take 3) 23500 76 1 1 vP11_221 = vP11_218 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_218 : Nodes.pack (P.drop 218) 23500 76 1 1 0 = vP11_218 :=
  Nodes.suffix (start := 218) (count := 3) qP11_221 pP11_218

private noncomputable def vP11_215 : Nat :=
  fastBlock! P 23500 76 1 1 215 3 vP11_218

private theorem pP11_215 :
    Nodes.pack ((P.drop 215).take 3) 23500 76 1 1 vP11_218 = vP11_215 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_215 : Nodes.pack (P.drop 215) 23500 76 1 1 0 = vP11_215 :=
  Nodes.suffix (start := 215) (count := 3) qP11_218 pP11_215

private noncomputable def vP11_212 : Nat :=
  fastBlock! P 23500 76 1 1 212 3 vP11_215

private theorem pP11_212 :
    Nodes.pack ((P.drop 212).take 3) 23500 76 1 1 vP11_215 = vP11_212 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_212 : Nodes.pack (P.drop 212) 23500 76 1 1 0 = vP11_212 :=
  Nodes.suffix (start := 212) (count := 3) qP11_215 pP11_212

private noncomputable def vP11_209 : Nat :=
  fastBlock! P 23500 76 1 1 209 3 vP11_212

private theorem pP11_209 :
    Nodes.pack ((P.drop 209).take 3) 23500 76 1 1 vP11_212 = vP11_209 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_209 : Nodes.pack (P.drop 209) 23500 76 1 1 0 = vP11_209 :=
  Nodes.suffix (start := 209) (count := 3) qP11_212 pP11_209

private noncomputable def vP11_206 : Nat :=
  fastBlock! P 23500 76 1 1 206 3 vP11_209

private theorem pP11_206 :
    Nodes.pack ((P.drop 206).take 3) 23500 76 1 1 vP11_209 = vP11_206 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_206 : Nodes.pack (P.drop 206) 23500 76 1 1 0 = vP11_206 :=
  Nodes.suffix (start := 206) (count := 3) qP11_209 pP11_206

private noncomputable def vP11_203 : Nat :=
  fastBlock! P 23500 76 1 1 203 3 vP11_206

private theorem pP11_203 :
    Nodes.pack ((P.drop 203).take 3) 23500 76 1 1 vP11_206 = vP11_203 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_203 : Nodes.pack (P.drop 203) 23500 76 1 1 0 = vP11_203 :=
  Nodes.suffix (start := 203) (count := 3) qP11_206 pP11_203

private noncomputable def vP11_200 : Nat :=
  fastBlock! P 23500 76 1 1 200 3 vP11_203

private theorem pP11_200 :
    Nodes.pack ((P.drop 200).take 3) 23500 76 1 1 vP11_203 = vP11_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_200 : Nodes.pack (P.drop 200) 23500 76 1 1 0 = vP11_200 :=
  Nodes.suffix (start := 200) (count := 3) qP11_203 pP11_200

private noncomputable def vP11_197 : Nat :=
  fastBlock! P 23500 76 1 1 197 3 vP11_200

private theorem pP11_197 :
    Nodes.pack ((P.drop 197).take 3) 23500 76 1 1 vP11_200 = vP11_197 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_197 : Nodes.pack (P.drop 197) 23500 76 1 1 0 = vP11_197 :=
  Nodes.suffix (start := 197) (count := 3) qP11_200 pP11_197

private theorem pP11_194 :
    Nodes.pack ((P.drop 194).take 3) 23500 76 1 1 vP11_197 = vP11_194 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP11_194 : Nodes.pack (P.drop 194) 23500 76 1 1 0 = vP11_194 :=
  Nodes.suffix (start := 194) (count := 3) qP11_197 pP11_194

end Erdos699.Peaks.Eight.Ord0143.P232
