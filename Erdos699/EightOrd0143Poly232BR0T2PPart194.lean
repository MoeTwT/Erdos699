module

public import Erdos699.EightOrd0143Poly232BR0T2PEdges

/-!
# Rows 194 through 232 for form B, table P, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP02_230 : Nat :=
  fastBlock! P 23500 78 0 2 230 3 0

private theorem qP02_230 : Nodes.pack (P.drop 230) 23500 78 0 2 0 = vP02_230 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP02_227 : Nat :=
  fastBlock! P 23500 78 0 2 227 3 vP02_230

private theorem pP02_227 :
    Nodes.pack ((P.drop 227).take 3) 23500 78 0 2 vP02_230 = vP02_227 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_227 : Nodes.pack (P.drop 227) 23500 78 0 2 0 = vP02_227 :=
  Nodes.suffix (start := 227) (count := 3) qP02_230 pP02_227

private noncomputable def vP02_224 : Nat :=
  fastBlock! P 23500 78 0 2 224 3 vP02_227

private theorem pP02_224 :
    Nodes.pack ((P.drop 224).take 3) 23500 78 0 2 vP02_227 = vP02_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_224 : Nodes.pack (P.drop 224) 23500 78 0 2 0 = vP02_224 :=
  Nodes.suffix (start := 224) (count := 3) qP02_227 pP02_224

private noncomputable def vP02_221 : Nat :=
  fastBlock! P 23500 78 0 2 221 3 vP02_224

private theorem pP02_221 :
    Nodes.pack ((P.drop 221).take 3) 23500 78 0 2 vP02_224 = vP02_221 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_221 : Nodes.pack (P.drop 221) 23500 78 0 2 0 = vP02_221 :=
  Nodes.suffix (start := 221) (count := 3) qP02_224 pP02_221

private noncomputable def vP02_218 : Nat :=
  fastBlock! P 23500 78 0 2 218 3 vP02_221

private theorem pP02_218 :
    Nodes.pack ((P.drop 218).take 3) 23500 78 0 2 vP02_221 = vP02_218 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_218 : Nodes.pack (P.drop 218) 23500 78 0 2 0 = vP02_218 :=
  Nodes.suffix (start := 218) (count := 3) qP02_221 pP02_218

private noncomputable def vP02_215 : Nat :=
  fastBlock! P 23500 78 0 2 215 3 vP02_218

private theorem pP02_215 :
    Nodes.pack ((P.drop 215).take 3) 23500 78 0 2 vP02_218 = vP02_215 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_215 : Nodes.pack (P.drop 215) 23500 78 0 2 0 = vP02_215 :=
  Nodes.suffix (start := 215) (count := 3) qP02_218 pP02_215

private noncomputable def vP02_212 : Nat :=
  fastBlock! P 23500 78 0 2 212 3 vP02_215

private theorem pP02_212 :
    Nodes.pack ((P.drop 212).take 3) 23500 78 0 2 vP02_215 = vP02_212 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_212 : Nodes.pack (P.drop 212) 23500 78 0 2 0 = vP02_212 :=
  Nodes.suffix (start := 212) (count := 3) qP02_215 pP02_212

private noncomputable def vP02_209 : Nat :=
  fastBlock! P 23500 78 0 2 209 3 vP02_212

private theorem pP02_209 :
    Nodes.pack ((P.drop 209).take 3) 23500 78 0 2 vP02_212 = vP02_209 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_209 : Nodes.pack (P.drop 209) 23500 78 0 2 0 = vP02_209 :=
  Nodes.suffix (start := 209) (count := 3) qP02_212 pP02_209

private noncomputable def vP02_206 : Nat :=
  fastBlock! P 23500 78 0 2 206 3 vP02_209

private theorem pP02_206 :
    Nodes.pack ((P.drop 206).take 3) 23500 78 0 2 vP02_209 = vP02_206 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_206 : Nodes.pack (P.drop 206) 23500 78 0 2 0 = vP02_206 :=
  Nodes.suffix (start := 206) (count := 3) qP02_209 pP02_206

private noncomputable def vP02_203 : Nat :=
  fastBlock! P 23500 78 0 2 203 3 vP02_206

private theorem pP02_203 :
    Nodes.pack ((P.drop 203).take 3) 23500 78 0 2 vP02_206 = vP02_203 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_203 : Nodes.pack (P.drop 203) 23500 78 0 2 0 = vP02_203 :=
  Nodes.suffix (start := 203) (count := 3) qP02_206 pP02_203

private noncomputable def vP02_200 : Nat :=
  fastBlock! P 23500 78 0 2 200 3 vP02_203

private theorem pP02_200 :
    Nodes.pack ((P.drop 200).take 3) 23500 78 0 2 vP02_203 = vP02_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_200 : Nodes.pack (P.drop 200) 23500 78 0 2 0 = vP02_200 :=
  Nodes.suffix (start := 200) (count := 3) qP02_203 pP02_200

private noncomputable def vP02_197 : Nat :=
  fastBlock! P 23500 78 0 2 197 3 vP02_200

private theorem pP02_197 :
    Nodes.pack ((P.drop 197).take 3) 23500 78 0 2 vP02_200 = vP02_197 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_197 : Nodes.pack (P.drop 197) 23500 78 0 2 0 = vP02_197 :=
  Nodes.suffix (start := 197) (count := 3) qP02_200 pP02_197

private theorem pP02_194 :
    Nodes.pack ((P.drop 194).take 3) 23500 78 0 2 vP02_197 = vP02_194 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP02_194 : Nodes.pack (P.drop 194) 23500 78 0 2 0 = vP02_194 :=
  Nodes.suffix (start := 194) (count := 3) qP02_197 pP02_194

end Erdos699.Peaks.Eight.Ord0143.P232
