module

public import Erdos699.EightOrd0143Poly232BR0T2QEdges

/-!
# Rows 194 through 232 for form B, table Q, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ02_230 : Nat :=
  fastBlock! Q 23500 78 0 2 230 3 0

private theorem qQ02_230 : Nodes.pack (Q.drop 230) 23500 78 0 2 0 = vQ02_230 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ02_227 : Nat :=
  fastBlock! Q 23500 78 0 2 227 3 vQ02_230

private theorem pQ02_227 :
    Nodes.pack ((Q.drop 227).take 3) 23500 78 0 2 vQ02_230 = vQ02_227 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_227 : Nodes.pack (Q.drop 227) 23500 78 0 2 0 = vQ02_227 :=
  Nodes.suffix (start := 227) (count := 3) qQ02_230 pQ02_227

private noncomputable def vQ02_224 : Nat :=
  fastBlock! Q 23500 78 0 2 224 3 vQ02_227

private theorem pQ02_224 :
    Nodes.pack ((Q.drop 224).take 3) 23500 78 0 2 vQ02_227 = vQ02_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_224 : Nodes.pack (Q.drop 224) 23500 78 0 2 0 = vQ02_224 :=
  Nodes.suffix (start := 224) (count := 3) qQ02_227 pQ02_224

private noncomputable def vQ02_221 : Nat :=
  fastBlock! Q 23500 78 0 2 221 3 vQ02_224

private theorem pQ02_221 :
    Nodes.pack ((Q.drop 221).take 3) 23500 78 0 2 vQ02_224 = vQ02_221 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_221 : Nodes.pack (Q.drop 221) 23500 78 0 2 0 = vQ02_221 :=
  Nodes.suffix (start := 221) (count := 3) qQ02_224 pQ02_221

private noncomputable def vQ02_218 : Nat :=
  fastBlock! Q 23500 78 0 2 218 3 vQ02_221

private theorem pQ02_218 :
    Nodes.pack ((Q.drop 218).take 3) 23500 78 0 2 vQ02_221 = vQ02_218 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_218 : Nodes.pack (Q.drop 218) 23500 78 0 2 0 = vQ02_218 :=
  Nodes.suffix (start := 218) (count := 3) qQ02_221 pQ02_218

private noncomputable def vQ02_215 : Nat :=
  fastBlock! Q 23500 78 0 2 215 3 vQ02_218

private theorem pQ02_215 :
    Nodes.pack ((Q.drop 215).take 3) 23500 78 0 2 vQ02_218 = vQ02_215 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_215 : Nodes.pack (Q.drop 215) 23500 78 0 2 0 = vQ02_215 :=
  Nodes.suffix (start := 215) (count := 3) qQ02_218 pQ02_215

private noncomputable def vQ02_212 : Nat :=
  fastBlock! Q 23500 78 0 2 212 3 vQ02_215

private theorem pQ02_212 :
    Nodes.pack ((Q.drop 212).take 3) 23500 78 0 2 vQ02_215 = vQ02_212 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_212 : Nodes.pack (Q.drop 212) 23500 78 0 2 0 = vQ02_212 :=
  Nodes.suffix (start := 212) (count := 3) qQ02_215 pQ02_212

private noncomputable def vQ02_209 : Nat :=
  fastBlock! Q 23500 78 0 2 209 3 vQ02_212

private theorem pQ02_209 :
    Nodes.pack ((Q.drop 209).take 3) 23500 78 0 2 vQ02_212 = vQ02_209 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_209 : Nodes.pack (Q.drop 209) 23500 78 0 2 0 = vQ02_209 :=
  Nodes.suffix (start := 209) (count := 3) qQ02_212 pQ02_209

private noncomputable def vQ02_206 : Nat :=
  fastBlock! Q 23500 78 0 2 206 3 vQ02_209

private theorem pQ02_206 :
    Nodes.pack ((Q.drop 206).take 3) 23500 78 0 2 vQ02_209 = vQ02_206 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_206 : Nodes.pack (Q.drop 206) 23500 78 0 2 0 = vQ02_206 :=
  Nodes.suffix (start := 206) (count := 3) qQ02_209 pQ02_206

private noncomputable def vQ02_203 : Nat :=
  fastBlock! Q 23500 78 0 2 203 3 vQ02_206

private theorem pQ02_203 :
    Nodes.pack ((Q.drop 203).take 3) 23500 78 0 2 vQ02_206 = vQ02_203 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_203 : Nodes.pack (Q.drop 203) 23500 78 0 2 0 = vQ02_203 :=
  Nodes.suffix (start := 203) (count := 3) qQ02_206 pQ02_203

private noncomputable def vQ02_200 : Nat :=
  fastBlock! Q 23500 78 0 2 200 3 vQ02_203

private theorem pQ02_200 :
    Nodes.pack ((Q.drop 200).take 3) 23500 78 0 2 vQ02_203 = vQ02_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_200 : Nodes.pack (Q.drop 200) 23500 78 0 2 0 = vQ02_200 :=
  Nodes.suffix (start := 200) (count := 3) qQ02_203 pQ02_200

private noncomputable def vQ02_197 : Nat :=
  fastBlock! Q 23500 78 0 2 197 3 vQ02_200

private theorem pQ02_197 :
    Nodes.pack ((Q.drop 197).take 3) 23500 78 0 2 vQ02_200 = vQ02_197 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_197 : Nodes.pack (Q.drop 197) 23500 78 0 2 0 = vQ02_197 :=
  Nodes.suffix (start := 197) (count := 3) qQ02_200 pQ02_197

private theorem pQ02_194 :
    Nodes.pack ((Q.drop 194).take 3) 23500 78 0 2 vQ02_197 = vQ02_194 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ02_194 : Nodes.pack (Q.drop 194) 23500 78 0 2 0 = vQ02_194 :=
  Nodes.suffix (start := 194) (count := 3) qQ02_197 pQ02_194

end Erdos699.Peaks.Eight.Ord0143.P232
