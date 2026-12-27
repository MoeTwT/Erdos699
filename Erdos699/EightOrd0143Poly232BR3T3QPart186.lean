module

public import Erdos699.EightOrd0143Poly232BR3T3QEdges

/-!
# Rows 186 through 232 for form B, table Q, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ33_231 : Nat :=
  fastBlock! Q 23500 66 3 3 231 2 0

private theorem qQ33_231 : Nodes.pack (Q.drop 231) 23500 66 3 3 0 = vQ33_231 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ33_228 : Nat :=
  fastBlock! Q 23500 66 3 3 228 3 vQ33_231

private theorem pQ33_228 :
    Nodes.pack ((Q.drop 228).take 3) 23500 66 3 3 vQ33_231 = vQ33_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_228 : Nodes.pack (Q.drop 228) 23500 66 3 3 0 = vQ33_228 :=
  Nodes.suffix (start := 228) (count := 3) qQ33_231 pQ33_228

private noncomputable def vQ33_225 : Nat :=
  fastBlock! Q 23500 66 3 3 225 3 vQ33_228

private theorem pQ33_225 :
    Nodes.pack ((Q.drop 225).take 3) 23500 66 3 3 vQ33_228 = vQ33_225 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_225 : Nodes.pack (Q.drop 225) 23500 66 3 3 0 = vQ33_225 :=
  Nodes.suffix (start := 225) (count := 3) qQ33_228 pQ33_225

private noncomputable def vQ33_222 : Nat :=
  fastBlock! Q 23500 66 3 3 222 3 vQ33_225

private theorem pQ33_222 :
    Nodes.pack ((Q.drop 222).take 3) 23500 66 3 3 vQ33_225 = vQ33_222 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_222 : Nodes.pack (Q.drop 222) 23500 66 3 3 0 = vQ33_222 :=
  Nodes.suffix (start := 222) (count := 3) qQ33_225 pQ33_222

private noncomputable def vQ33_219 : Nat :=
  fastBlock! Q 23500 66 3 3 219 3 vQ33_222

private theorem pQ33_219 :
    Nodes.pack ((Q.drop 219).take 3) 23500 66 3 3 vQ33_222 = vQ33_219 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_219 : Nodes.pack (Q.drop 219) 23500 66 3 3 0 = vQ33_219 :=
  Nodes.suffix (start := 219) (count := 3) qQ33_222 pQ33_219

private noncomputable def vQ33_216 : Nat :=
  fastBlock! Q 23500 66 3 3 216 3 vQ33_219

private theorem pQ33_216 :
    Nodes.pack ((Q.drop 216).take 3) 23500 66 3 3 vQ33_219 = vQ33_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_216 : Nodes.pack (Q.drop 216) 23500 66 3 3 0 = vQ33_216 :=
  Nodes.suffix (start := 216) (count := 3) qQ33_219 pQ33_216

private noncomputable def vQ33_213 : Nat :=
  fastBlock! Q 23500 66 3 3 213 3 vQ33_216

private theorem pQ33_213 :
    Nodes.pack ((Q.drop 213).take 3) 23500 66 3 3 vQ33_216 = vQ33_213 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_213 : Nodes.pack (Q.drop 213) 23500 66 3 3 0 = vQ33_213 :=
  Nodes.suffix (start := 213) (count := 3) qQ33_216 pQ33_213

private noncomputable def vQ33_210 : Nat :=
  fastBlock! Q 23500 66 3 3 210 3 vQ33_213

private theorem pQ33_210 :
    Nodes.pack ((Q.drop 210).take 3) 23500 66 3 3 vQ33_213 = vQ33_210 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_210 : Nodes.pack (Q.drop 210) 23500 66 3 3 0 = vQ33_210 :=
  Nodes.suffix (start := 210) (count := 3) qQ33_213 pQ33_210

private noncomputable def vQ33_207 : Nat :=
  fastBlock! Q 23500 66 3 3 207 3 vQ33_210

private theorem pQ33_207 :
    Nodes.pack ((Q.drop 207).take 3) 23500 66 3 3 vQ33_210 = vQ33_207 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_207 : Nodes.pack (Q.drop 207) 23500 66 3 3 0 = vQ33_207 :=
  Nodes.suffix (start := 207) (count := 3) qQ33_210 pQ33_207

private noncomputable def vQ33_204 : Nat :=
  fastBlock! Q 23500 66 3 3 204 3 vQ33_207

private theorem pQ33_204 :
    Nodes.pack ((Q.drop 204).take 3) 23500 66 3 3 vQ33_207 = vQ33_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_204 : Nodes.pack (Q.drop 204) 23500 66 3 3 0 = vQ33_204 :=
  Nodes.suffix (start := 204) (count := 3) qQ33_207 pQ33_204

private noncomputable def vQ33_201 : Nat :=
  fastBlock! Q 23500 66 3 3 201 3 vQ33_204

private theorem pQ33_201 :
    Nodes.pack ((Q.drop 201).take 3) 23500 66 3 3 vQ33_204 = vQ33_201 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_201 : Nodes.pack (Q.drop 201) 23500 66 3 3 0 = vQ33_201 :=
  Nodes.suffix (start := 201) (count := 3) qQ33_204 pQ33_201

private noncomputable def vQ33_198 : Nat :=
  fastBlock! Q 23500 66 3 3 198 3 vQ33_201

private theorem pQ33_198 :
    Nodes.pack ((Q.drop 198).take 3) 23500 66 3 3 vQ33_201 = vQ33_198 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_198 : Nodes.pack (Q.drop 198) 23500 66 3 3 0 = vQ33_198 :=
  Nodes.suffix (start := 198) (count := 3) qQ33_201 pQ33_198

private noncomputable def vQ33_195 : Nat :=
  fastBlock! Q 23500 66 3 3 195 3 vQ33_198

private theorem pQ33_195 :
    Nodes.pack ((Q.drop 195).take 3) 23500 66 3 3 vQ33_198 = vQ33_195 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_195 : Nodes.pack (Q.drop 195) 23500 66 3 3 0 = vQ33_195 :=
  Nodes.suffix (start := 195) (count := 3) qQ33_198 pQ33_195

private noncomputable def vQ33_192 : Nat :=
  fastBlock! Q 23500 66 3 3 192 3 vQ33_195

private theorem pQ33_192 :
    Nodes.pack ((Q.drop 192).take 3) 23500 66 3 3 vQ33_195 = vQ33_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_192 : Nodes.pack (Q.drop 192) 23500 66 3 3 0 = vQ33_192 :=
  Nodes.suffix (start := 192) (count := 3) qQ33_195 pQ33_192

private noncomputable def vQ33_189 : Nat :=
  fastBlock! Q 23500 66 3 3 189 3 vQ33_192

private theorem pQ33_189 :
    Nodes.pack ((Q.drop 189).take 3) 23500 66 3 3 vQ33_192 = vQ33_189 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_189 : Nodes.pack (Q.drop 189) 23500 66 3 3 0 = vQ33_189 :=
  Nodes.suffix (start := 189) (count := 3) qQ33_192 pQ33_189

private theorem pQ33_186 :
    Nodes.pack ((Q.drop 186).take 3) 23500 66 3 3 vQ33_189 = vQ33_186 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ33_186 : Nodes.pack (Q.drop 186) 23500 66 3 3 0 = vQ33_186 :=
  Nodes.suffix (start := 186) (count := 3) qQ33_189 pQ33_186

end Erdos699.Peaks.Eight.Ord0143.P232
