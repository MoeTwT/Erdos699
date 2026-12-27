module

public import Erdos699.EightOrd0143Poly232BR3T3PEdges

/-!
# Rows 186 through 232 for form B, table P, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP33_231 : Nat :=
  fastBlock! P 23500 66 3 3 231 2 0

private theorem qP33_231 : Nodes.pack (P.drop 231) 23500 66 3 3 0 = vP33_231 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP33_228 : Nat :=
  fastBlock! P 23500 66 3 3 228 3 vP33_231

private theorem pP33_228 :
    Nodes.pack ((P.drop 228).take 3) 23500 66 3 3 vP33_231 = vP33_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_228 : Nodes.pack (P.drop 228) 23500 66 3 3 0 = vP33_228 :=
  Nodes.suffix (start := 228) (count := 3) qP33_231 pP33_228

private noncomputable def vP33_225 : Nat :=
  fastBlock! P 23500 66 3 3 225 3 vP33_228

private theorem pP33_225 :
    Nodes.pack ((P.drop 225).take 3) 23500 66 3 3 vP33_228 = vP33_225 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_225 : Nodes.pack (P.drop 225) 23500 66 3 3 0 = vP33_225 :=
  Nodes.suffix (start := 225) (count := 3) qP33_228 pP33_225

private noncomputable def vP33_222 : Nat :=
  fastBlock! P 23500 66 3 3 222 3 vP33_225

private theorem pP33_222 :
    Nodes.pack ((P.drop 222).take 3) 23500 66 3 3 vP33_225 = vP33_222 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_222 : Nodes.pack (P.drop 222) 23500 66 3 3 0 = vP33_222 :=
  Nodes.suffix (start := 222) (count := 3) qP33_225 pP33_222

private noncomputable def vP33_219 : Nat :=
  fastBlock! P 23500 66 3 3 219 3 vP33_222

private theorem pP33_219 :
    Nodes.pack ((P.drop 219).take 3) 23500 66 3 3 vP33_222 = vP33_219 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_219 : Nodes.pack (P.drop 219) 23500 66 3 3 0 = vP33_219 :=
  Nodes.suffix (start := 219) (count := 3) qP33_222 pP33_219

private noncomputable def vP33_216 : Nat :=
  fastBlock! P 23500 66 3 3 216 3 vP33_219

private theorem pP33_216 :
    Nodes.pack ((P.drop 216).take 3) 23500 66 3 3 vP33_219 = vP33_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_216 : Nodes.pack (P.drop 216) 23500 66 3 3 0 = vP33_216 :=
  Nodes.suffix (start := 216) (count := 3) qP33_219 pP33_216

private noncomputable def vP33_213 : Nat :=
  fastBlock! P 23500 66 3 3 213 3 vP33_216

private theorem pP33_213 :
    Nodes.pack ((P.drop 213).take 3) 23500 66 3 3 vP33_216 = vP33_213 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_213 : Nodes.pack (P.drop 213) 23500 66 3 3 0 = vP33_213 :=
  Nodes.suffix (start := 213) (count := 3) qP33_216 pP33_213

private noncomputable def vP33_210 : Nat :=
  fastBlock! P 23500 66 3 3 210 3 vP33_213

private theorem pP33_210 :
    Nodes.pack ((P.drop 210).take 3) 23500 66 3 3 vP33_213 = vP33_210 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_210 : Nodes.pack (P.drop 210) 23500 66 3 3 0 = vP33_210 :=
  Nodes.suffix (start := 210) (count := 3) qP33_213 pP33_210

private noncomputable def vP33_207 : Nat :=
  fastBlock! P 23500 66 3 3 207 3 vP33_210

private theorem pP33_207 :
    Nodes.pack ((P.drop 207).take 3) 23500 66 3 3 vP33_210 = vP33_207 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_207 : Nodes.pack (P.drop 207) 23500 66 3 3 0 = vP33_207 :=
  Nodes.suffix (start := 207) (count := 3) qP33_210 pP33_207

private noncomputable def vP33_204 : Nat :=
  fastBlock! P 23500 66 3 3 204 3 vP33_207

private theorem pP33_204 :
    Nodes.pack ((P.drop 204).take 3) 23500 66 3 3 vP33_207 = vP33_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_204 : Nodes.pack (P.drop 204) 23500 66 3 3 0 = vP33_204 :=
  Nodes.suffix (start := 204) (count := 3) qP33_207 pP33_204

private noncomputable def vP33_201 : Nat :=
  fastBlock! P 23500 66 3 3 201 3 vP33_204

private theorem pP33_201 :
    Nodes.pack ((P.drop 201).take 3) 23500 66 3 3 vP33_204 = vP33_201 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_201 : Nodes.pack (P.drop 201) 23500 66 3 3 0 = vP33_201 :=
  Nodes.suffix (start := 201) (count := 3) qP33_204 pP33_201

private noncomputable def vP33_198 : Nat :=
  fastBlock! P 23500 66 3 3 198 3 vP33_201

private theorem pP33_198 :
    Nodes.pack ((P.drop 198).take 3) 23500 66 3 3 vP33_201 = vP33_198 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_198 : Nodes.pack (P.drop 198) 23500 66 3 3 0 = vP33_198 :=
  Nodes.suffix (start := 198) (count := 3) qP33_201 pP33_198

private noncomputable def vP33_195 : Nat :=
  fastBlock! P 23500 66 3 3 195 3 vP33_198

private theorem pP33_195 :
    Nodes.pack ((P.drop 195).take 3) 23500 66 3 3 vP33_198 = vP33_195 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_195 : Nodes.pack (P.drop 195) 23500 66 3 3 0 = vP33_195 :=
  Nodes.suffix (start := 195) (count := 3) qP33_198 pP33_195

private noncomputable def vP33_192 : Nat :=
  fastBlock! P 23500 66 3 3 192 3 vP33_195

private theorem pP33_192 :
    Nodes.pack ((P.drop 192).take 3) 23500 66 3 3 vP33_195 = vP33_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_192 : Nodes.pack (P.drop 192) 23500 66 3 3 0 = vP33_192 :=
  Nodes.suffix (start := 192) (count := 3) qP33_195 pP33_192

private noncomputable def vP33_189 : Nat :=
  fastBlock! P 23500 66 3 3 189 3 vP33_192

private theorem pP33_189 :
    Nodes.pack ((P.drop 189).take 3) 23500 66 3 3 vP33_192 = vP33_189 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_189 : Nodes.pack (P.drop 189) 23500 66 3 3 0 = vP33_189 :=
  Nodes.suffix (start := 189) (count := 3) qP33_192 pP33_189

private theorem pP33_186 :
    Nodes.pack ((P.drop 186).take 3) 23500 66 3 3 vP33_189 = vP33_186 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP33_186 : Nodes.pack (P.drop 186) 23500 66 3 3 0 = vP33_186 :=
  Nodes.suffix (start := 186) (count := 3) qP33_189 pP33_186

end Erdos699.Peaks.Eight.Ord0143.P232
