module

public import Erdos699.EightOrd0143Poly232BR1T1QEdges

/-!
# Rows 194 through 232 for form B, table Q, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ11_230 : Nat :=
  fastBlock! Q 23500 76 1 1 230 3 0

private theorem qQ11_230 : Nodes.pack (Q.drop 230) 23500 76 1 1 0 = vQ11_230 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ11_227 : Nat :=
  fastBlock! Q 23500 76 1 1 227 3 vQ11_230

private theorem pQ11_227 :
    Nodes.pack ((Q.drop 227).take 3) 23500 76 1 1 vQ11_230 = vQ11_227 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_227 : Nodes.pack (Q.drop 227) 23500 76 1 1 0 = vQ11_227 :=
  Nodes.suffix (start := 227) (count := 3) qQ11_230 pQ11_227

private noncomputable def vQ11_224 : Nat :=
  fastBlock! Q 23500 76 1 1 224 3 vQ11_227

private theorem pQ11_224 :
    Nodes.pack ((Q.drop 224).take 3) 23500 76 1 1 vQ11_227 = vQ11_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_224 : Nodes.pack (Q.drop 224) 23500 76 1 1 0 = vQ11_224 :=
  Nodes.suffix (start := 224) (count := 3) qQ11_227 pQ11_224

private noncomputable def vQ11_221 : Nat :=
  fastBlock! Q 23500 76 1 1 221 3 vQ11_224

private theorem pQ11_221 :
    Nodes.pack ((Q.drop 221).take 3) 23500 76 1 1 vQ11_224 = vQ11_221 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_221 : Nodes.pack (Q.drop 221) 23500 76 1 1 0 = vQ11_221 :=
  Nodes.suffix (start := 221) (count := 3) qQ11_224 pQ11_221

private noncomputable def vQ11_218 : Nat :=
  fastBlock! Q 23500 76 1 1 218 3 vQ11_221

private theorem pQ11_218 :
    Nodes.pack ((Q.drop 218).take 3) 23500 76 1 1 vQ11_221 = vQ11_218 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_218 : Nodes.pack (Q.drop 218) 23500 76 1 1 0 = vQ11_218 :=
  Nodes.suffix (start := 218) (count := 3) qQ11_221 pQ11_218

private noncomputable def vQ11_215 : Nat :=
  fastBlock! Q 23500 76 1 1 215 3 vQ11_218

private theorem pQ11_215 :
    Nodes.pack ((Q.drop 215).take 3) 23500 76 1 1 vQ11_218 = vQ11_215 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_215 : Nodes.pack (Q.drop 215) 23500 76 1 1 0 = vQ11_215 :=
  Nodes.suffix (start := 215) (count := 3) qQ11_218 pQ11_215

private noncomputable def vQ11_212 : Nat :=
  fastBlock! Q 23500 76 1 1 212 3 vQ11_215

private theorem pQ11_212 :
    Nodes.pack ((Q.drop 212).take 3) 23500 76 1 1 vQ11_215 = vQ11_212 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_212 : Nodes.pack (Q.drop 212) 23500 76 1 1 0 = vQ11_212 :=
  Nodes.suffix (start := 212) (count := 3) qQ11_215 pQ11_212

private noncomputable def vQ11_209 : Nat :=
  fastBlock! Q 23500 76 1 1 209 3 vQ11_212

private theorem pQ11_209 :
    Nodes.pack ((Q.drop 209).take 3) 23500 76 1 1 vQ11_212 = vQ11_209 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_209 : Nodes.pack (Q.drop 209) 23500 76 1 1 0 = vQ11_209 :=
  Nodes.suffix (start := 209) (count := 3) qQ11_212 pQ11_209

private noncomputable def vQ11_206 : Nat :=
  fastBlock! Q 23500 76 1 1 206 3 vQ11_209

private theorem pQ11_206 :
    Nodes.pack ((Q.drop 206).take 3) 23500 76 1 1 vQ11_209 = vQ11_206 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_206 : Nodes.pack (Q.drop 206) 23500 76 1 1 0 = vQ11_206 :=
  Nodes.suffix (start := 206) (count := 3) qQ11_209 pQ11_206

private noncomputable def vQ11_203 : Nat :=
  fastBlock! Q 23500 76 1 1 203 3 vQ11_206

private theorem pQ11_203 :
    Nodes.pack ((Q.drop 203).take 3) 23500 76 1 1 vQ11_206 = vQ11_203 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_203 : Nodes.pack (Q.drop 203) 23500 76 1 1 0 = vQ11_203 :=
  Nodes.suffix (start := 203) (count := 3) qQ11_206 pQ11_203

private noncomputable def vQ11_200 : Nat :=
  fastBlock! Q 23500 76 1 1 200 3 vQ11_203

private theorem pQ11_200 :
    Nodes.pack ((Q.drop 200).take 3) 23500 76 1 1 vQ11_203 = vQ11_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_200 : Nodes.pack (Q.drop 200) 23500 76 1 1 0 = vQ11_200 :=
  Nodes.suffix (start := 200) (count := 3) qQ11_203 pQ11_200

private noncomputable def vQ11_197 : Nat :=
  fastBlock! Q 23500 76 1 1 197 3 vQ11_200

private theorem pQ11_197 :
    Nodes.pack ((Q.drop 197).take 3) 23500 76 1 1 vQ11_200 = vQ11_197 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_197 : Nodes.pack (Q.drop 197) 23500 76 1 1 0 = vQ11_197 :=
  Nodes.suffix (start := 197) (count := 3) qQ11_200 pQ11_197

private theorem pQ11_194 :
    Nodes.pack ((Q.drop 194).take 3) 23500 76 1 1 vQ11_197 = vQ11_194 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ11_194 : Nodes.pack (Q.drop 194) 23500 76 1 1 0 = vQ11_194 :=
  Nodes.suffix (start := 194) (count := 3) qQ11_197 pQ11_194

end Erdos699.Peaks.Eight.Ord0143.P232
