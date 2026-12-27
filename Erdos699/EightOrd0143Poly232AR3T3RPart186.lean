module

public import Erdos699.EightOrd0143Poly232AR3T3REdges

/-!
# Rows 186 through 232 for form A, table R, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR33_231 : Nat :=
  fastBlock! R 23500 66 3 3 231 2 0

private theorem qR33_231 : Nodes.pack (R.drop 231) 23500 66 3 3 0 = vR33_231 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR33_228 : Nat :=
  fastBlock! R 23500 66 3 3 228 3 vR33_231

private theorem pR33_228 :
    Nodes.pack ((R.drop 228).take 3) 23500 66 3 3 vR33_231 = vR33_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_228 : Nodes.pack (R.drop 228) 23500 66 3 3 0 = vR33_228 :=
  Nodes.suffix (start := 228) (count := 3) qR33_231 pR33_228

private noncomputable def vR33_225 : Nat :=
  fastBlock! R 23500 66 3 3 225 3 vR33_228

private theorem pR33_225 :
    Nodes.pack ((R.drop 225).take 3) 23500 66 3 3 vR33_228 = vR33_225 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_225 : Nodes.pack (R.drop 225) 23500 66 3 3 0 = vR33_225 :=
  Nodes.suffix (start := 225) (count := 3) qR33_228 pR33_225

private noncomputable def vR33_222 : Nat :=
  fastBlock! R 23500 66 3 3 222 3 vR33_225

private theorem pR33_222 :
    Nodes.pack ((R.drop 222).take 3) 23500 66 3 3 vR33_225 = vR33_222 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_222 : Nodes.pack (R.drop 222) 23500 66 3 3 0 = vR33_222 :=
  Nodes.suffix (start := 222) (count := 3) qR33_225 pR33_222

private noncomputable def vR33_219 : Nat :=
  fastBlock! R 23500 66 3 3 219 3 vR33_222

private theorem pR33_219 :
    Nodes.pack ((R.drop 219).take 3) 23500 66 3 3 vR33_222 = vR33_219 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_219 : Nodes.pack (R.drop 219) 23500 66 3 3 0 = vR33_219 :=
  Nodes.suffix (start := 219) (count := 3) qR33_222 pR33_219

private noncomputable def vR33_216 : Nat :=
  fastBlock! R 23500 66 3 3 216 3 vR33_219

private theorem pR33_216 :
    Nodes.pack ((R.drop 216).take 3) 23500 66 3 3 vR33_219 = vR33_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_216 : Nodes.pack (R.drop 216) 23500 66 3 3 0 = vR33_216 :=
  Nodes.suffix (start := 216) (count := 3) qR33_219 pR33_216

private noncomputable def vR33_213 : Nat :=
  fastBlock! R 23500 66 3 3 213 3 vR33_216

private theorem pR33_213 :
    Nodes.pack ((R.drop 213).take 3) 23500 66 3 3 vR33_216 = vR33_213 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_213 : Nodes.pack (R.drop 213) 23500 66 3 3 0 = vR33_213 :=
  Nodes.suffix (start := 213) (count := 3) qR33_216 pR33_213

private noncomputable def vR33_210 : Nat :=
  fastBlock! R 23500 66 3 3 210 3 vR33_213

private theorem pR33_210 :
    Nodes.pack ((R.drop 210).take 3) 23500 66 3 3 vR33_213 = vR33_210 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_210 : Nodes.pack (R.drop 210) 23500 66 3 3 0 = vR33_210 :=
  Nodes.suffix (start := 210) (count := 3) qR33_213 pR33_210

private noncomputable def vR33_207 : Nat :=
  fastBlock! R 23500 66 3 3 207 3 vR33_210

private theorem pR33_207 :
    Nodes.pack ((R.drop 207).take 3) 23500 66 3 3 vR33_210 = vR33_207 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_207 : Nodes.pack (R.drop 207) 23500 66 3 3 0 = vR33_207 :=
  Nodes.suffix (start := 207) (count := 3) qR33_210 pR33_207

private noncomputable def vR33_204 : Nat :=
  fastBlock! R 23500 66 3 3 204 3 vR33_207

private theorem pR33_204 :
    Nodes.pack ((R.drop 204).take 3) 23500 66 3 3 vR33_207 = vR33_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_204 : Nodes.pack (R.drop 204) 23500 66 3 3 0 = vR33_204 :=
  Nodes.suffix (start := 204) (count := 3) qR33_207 pR33_204

private noncomputable def vR33_201 : Nat :=
  fastBlock! R 23500 66 3 3 201 3 vR33_204

private theorem pR33_201 :
    Nodes.pack ((R.drop 201).take 3) 23500 66 3 3 vR33_204 = vR33_201 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_201 : Nodes.pack (R.drop 201) 23500 66 3 3 0 = vR33_201 :=
  Nodes.suffix (start := 201) (count := 3) qR33_204 pR33_201

private noncomputable def vR33_198 : Nat :=
  fastBlock! R 23500 66 3 3 198 3 vR33_201

private theorem pR33_198 :
    Nodes.pack ((R.drop 198).take 3) 23500 66 3 3 vR33_201 = vR33_198 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_198 : Nodes.pack (R.drop 198) 23500 66 3 3 0 = vR33_198 :=
  Nodes.suffix (start := 198) (count := 3) qR33_201 pR33_198

private noncomputable def vR33_195 : Nat :=
  fastBlock! R 23500 66 3 3 195 3 vR33_198

private theorem pR33_195 :
    Nodes.pack ((R.drop 195).take 3) 23500 66 3 3 vR33_198 = vR33_195 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_195 : Nodes.pack (R.drop 195) 23500 66 3 3 0 = vR33_195 :=
  Nodes.suffix (start := 195) (count := 3) qR33_198 pR33_195

private noncomputable def vR33_192 : Nat :=
  fastBlock! R 23500 66 3 3 192 3 vR33_195

private theorem pR33_192 :
    Nodes.pack ((R.drop 192).take 3) 23500 66 3 3 vR33_195 = vR33_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_192 : Nodes.pack (R.drop 192) 23500 66 3 3 0 = vR33_192 :=
  Nodes.suffix (start := 192) (count := 3) qR33_195 pR33_192

private noncomputable def vR33_189 : Nat :=
  fastBlock! R 23500 66 3 3 189 3 vR33_192

private theorem pR33_189 :
    Nodes.pack ((R.drop 189).take 3) 23500 66 3 3 vR33_192 = vR33_189 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_189 : Nodes.pack (R.drop 189) 23500 66 3 3 0 = vR33_189 :=
  Nodes.suffix (start := 189) (count := 3) qR33_192 pR33_189

private theorem pR33_186 :
    Nodes.pack ((R.drop 186).take 3) 23500 66 3 3 vR33_189 = vR33_186 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR33_186 : Nodes.pack (R.drop 186) 23500 66 3 3 0 = vR33_186 :=
  Nodes.suffix (start := 186) (count := 3) qR33_189 pR33_186

end Erdos699.Peaks.Eight.Ord0143.P232
