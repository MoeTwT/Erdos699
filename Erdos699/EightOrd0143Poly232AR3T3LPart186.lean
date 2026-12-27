module

public import Erdos699.EightOrd0143Poly232AR3T3LEdges

/-!
# Rows 186 through 232 for form A, table L, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL33_231 : Nat :=
  fastBlock! L 23500 66 3 3 231 2 0

private theorem qL33_231 : Nodes.pack (L.drop 231) 23500 66 3 3 0 = vL33_231 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL33_228 : Nat :=
  fastBlock! L 23500 66 3 3 228 3 vL33_231

private theorem pL33_228 :
    Nodes.pack ((L.drop 228).take 3) 23500 66 3 3 vL33_231 = vL33_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_228 : Nodes.pack (L.drop 228) 23500 66 3 3 0 = vL33_228 :=
  Nodes.suffix (start := 228) (count := 3) qL33_231 pL33_228

private noncomputable def vL33_225 : Nat :=
  fastBlock! L 23500 66 3 3 225 3 vL33_228

private theorem pL33_225 :
    Nodes.pack ((L.drop 225).take 3) 23500 66 3 3 vL33_228 = vL33_225 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_225 : Nodes.pack (L.drop 225) 23500 66 3 3 0 = vL33_225 :=
  Nodes.suffix (start := 225) (count := 3) qL33_228 pL33_225

private noncomputable def vL33_222 : Nat :=
  fastBlock! L 23500 66 3 3 222 3 vL33_225

private theorem pL33_222 :
    Nodes.pack ((L.drop 222).take 3) 23500 66 3 3 vL33_225 = vL33_222 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_222 : Nodes.pack (L.drop 222) 23500 66 3 3 0 = vL33_222 :=
  Nodes.suffix (start := 222) (count := 3) qL33_225 pL33_222

private noncomputable def vL33_219 : Nat :=
  fastBlock! L 23500 66 3 3 219 3 vL33_222

private theorem pL33_219 :
    Nodes.pack ((L.drop 219).take 3) 23500 66 3 3 vL33_222 = vL33_219 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_219 : Nodes.pack (L.drop 219) 23500 66 3 3 0 = vL33_219 :=
  Nodes.suffix (start := 219) (count := 3) qL33_222 pL33_219

private noncomputable def vL33_216 : Nat :=
  fastBlock! L 23500 66 3 3 216 3 vL33_219

private theorem pL33_216 :
    Nodes.pack ((L.drop 216).take 3) 23500 66 3 3 vL33_219 = vL33_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_216 : Nodes.pack (L.drop 216) 23500 66 3 3 0 = vL33_216 :=
  Nodes.suffix (start := 216) (count := 3) qL33_219 pL33_216

private noncomputable def vL33_213 : Nat :=
  fastBlock! L 23500 66 3 3 213 3 vL33_216

private theorem pL33_213 :
    Nodes.pack ((L.drop 213).take 3) 23500 66 3 3 vL33_216 = vL33_213 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_213 : Nodes.pack (L.drop 213) 23500 66 3 3 0 = vL33_213 :=
  Nodes.suffix (start := 213) (count := 3) qL33_216 pL33_213

private noncomputable def vL33_210 : Nat :=
  fastBlock! L 23500 66 3 3 210 3 vL33_213

private theorem pL33_210 :
    Nodes.pack ((L.drop 210).take 3) 23500 66 3 3 vL33_213 = vL33_210 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_210 : Nodes.pack (L.drop 210) 23500 66 3 3 0 = vL33_210 :=
  Nodes.suffix (start := 210) (count := 3) qL33_213 pL33_210

private noncomputable def vL33_207 : Nat :=
  fastBlock! L 23500 66 3 3 207 3 vL33_210

private theorem pL33_207 :
    Nodes.pack ((L.drop 207).take 3) 23500 66 3 3 vL33_210 = vL33_207 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_207 : Nodes.pack (L.drop 207) 23500 66 3 3 0 = vL33_207 :=
  Nodes.suffix (start := 207) (count := 3) qL33_210 pL33_207

private noncomputable def vL33_204 : Nat :=
  fastBlock! L 23500 66 3 3 204 3 vL33_207

private theorem pL33_204 :
    Nodes.pack ((L.drop 204).take 3) 23500 66 3 3 vL33_207 = vL33_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_204 : Nodes.pack (L.drop 204) 23500 66 3 3 0 = vL33_204 :=
  Nodes.suffix (start := 204) (count := 3) qL33_207 pL33_204

private noncomputable def vL33_201 : Nat :=
  fastBlock! L 23500 66 3 3 201 3 vL33_204

private theorem pL33_201 :
    Nodes.pack ((L.drop 201).take 3) 23500 66 3 3 vL33_204 = vL33_201 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_201 : Nodes.pack (L.drop 201) 23500 66 3 3 0 = vL33_201 :=
  Nodes.suffix (start := 201) (count := 3) qL33_204 pL33_201

private noncomputable def vL33_198 : Nat :=
  fastBlock! L 23500 66 3 3 198 3 vL33_201

private theorem pL33_198 :
    Nodes.pack ((L.drop 198).take 3) 23500 66 3 3 vL33_201 = vL33_198 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_198 : Nodes.pack (L.drop 198) 23500 66 3 3 0 = vL33_198 :=
  Nodes.suffix (start := 198) (count := 3) qL33_201 pL33_198

private noncomputable def vL33_195 : Nat :=
  fastBlock! L 23500 66 3 3 195 3 vL33_198

private theorem pL33_195 :
    Nodes.pack ((L.drop 195).take 3) 23500 66 3 3 vL33_198 = vL33_195 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_195 : Nodes.pack (L.drop 195) 23500 66 3 3 0 = vL33_195 :=
  Nodes.suffix (start := 195) (count := 3) qL33_198 pL33_195

private noncomputable def vL33_192 : Nat :=
  fastBlock! L 23500 66 3 3 192 3 vL33_195

private theorem pL33_192 :
    Nodes.pack ((L.drop 192).take 3) 23500 66 3 3 vL33_195 = vL33_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_192 : Nodes.pack (L.drop 192) 23500 66 3 3 0 = vL33_192 :=
  Nodes.suffix (start := 192) (count := 3) qL33_195 pL33_192

private noncomputable def vL33_189 : Nat :=
  fastBlock! L 23500 66 3 3 189 3 vL33_192

private theorem pL33_189 :
    Nodes.pack ((L.drop 189).take 3) 23500 66 3 3 vL33_192 = vL33_189 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_189 : Nodes.pack (L.drop 189) 23500 66 3 3 0 = vL33_189 :=
  Nodes.suffix (start := 189) (count := 3) qL33_192 pL33_189

private theorem pL33_186 :
    Nodes.pack ((L.drop 186).take 3) 23500 66 3 3 vL33_189 = vL33_186 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL33_186 : Nodes.pack (L.drop 186) 23500 66 3 3 0 = vL33_186 :=
  Nodes.suffix (start := 186) (count := 3) qL33_189 pL33_186

end Erdos699.Peaks.Eight.Ord0143.P232
