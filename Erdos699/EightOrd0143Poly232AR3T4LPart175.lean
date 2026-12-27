module

public import Erdos699.EightOrd0143Poly232AR3T4LEdges

/-!
# Rows 175 through 232 for form A, table L, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL34_231 : Nat :=
  fastBlock! L 23500 58 3 4 231 2 0

private theorem qL34_231 : Nodes.pack (L.drop 231) 23500 58 3 4 0 = vL34_231 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL34_227 : Nat :=
  fastBlock! L 23500 58 3 4 227 4 vL34_231

private theorem pL34_227 :
    Nodes.pack ((L.drop 227).take 4) 23500 58 3 4 vL34_231 = vL34_227 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_227 : Nodes.pack (L.drop 227) 23500 58 3 4 0 = vL34_227 :=
  Nodes.suffix (start := 227) (count := 4) qL34_231 pL34_227

private noncomputable def vL34_223 : Nat :=
  fastBlock! L 23500 58 3 4 223 4 vL34_227

private theorem pL34_223 :
    Nodes.pack ((L.drop 223).take 4) 23500 58 3 4 vL34_227 = vL34_223 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_223 : Nodes.pack (L.drop 223) 23500 58 3 4 0 = vL34_223 :=
  Nodes.suffix (start := 223) (count := 4) qL34_227 pL34_223

private noncomputable def vL34_219 : Nat :=
  fastBlock! L 23500 58 3 4 219 4 vL34_223

private theorem pL34_219 :
    Nodes.pack ((L.drop 219).take 4) 23500 58 3 4 vL34_223 = vL34_219 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_219 : Nodes.pack (L.drop 219) 23500 58 3 4 0 = vL34_219 :=
  Nodes.suffix (start := 219) (count := 4) qL34_223 pL34_219

private noncomputable def vL34_215 : Nat :=
  fastBlock! L 23500 58 3 4 215 4 vL34_219

private theorem pL34_215 :
    Nodes.pack ((L.drop 215).take 4) 23500 58 3 4 vL34_219 = vL34_215 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_215 : Nodes.pack (L.drop 215) 23500 58 3 4 0 = vL34_215 :=
  Nodes.suffix (start := 215) (count := 4) qL34_219 pL34_215

private noncomputable def vL34_211 : Nat :=
  fastBlock! L 23500 58 3 4 211 4 vL34_215

private theorem pL34_211 :
    Nodes.pack ((L.drop 211).take 4) 23500 58 3 4 vL34_215 = vL34_211 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_211 : Nodes.pack (L.drop 211) 23500 58 3 4 0 = vL34_211 :=
  Nodes.suffix (start := 211) (count := 4) qL34_215 pL34_211

private noncomputable def vL34_207 : Nat :=
  fastBlock! L 23500 58 3 4 207 4 vL34_211

private theorem pL34_207 :
    Nodes.pack ((L.drop 207).take 4) 23500 58 3 4 vL34_211 = vL34_207 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_207 : Nodes.pack (L.drop 207) 23500 58 3 4 0 = vL34_207 :=
  Nodes.suffix (start := 207) (count := 4) qL34_211 pL34_207

private noncomputable def vL34_203 : Nat :=
  fastBlock! L 23500 58 3 4 203 4 vL34_207

private theorem pL34_203 :
    Nodes.pack ((L.drop 203).take 4) 23500 58 3 4 vL34_207 = vL34_203 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_203 : Nodes.pack (L.drop 203) 23500 58 3 4 0 = vL34_203 :=
  Nodes.suffix (start := 203) (count := 4) qL34_207 pL34_203

private noncomputable def vL34_199 : Nat :=
  fastBlock! L 23500 58 3 4 199 4 vL34_203

private theorem pL34_199 :
    Nodes.pack ((L.drop 199).take 4) 23500 58 3 4 vL34_203 = vL34_199 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_199 : Nodes.pack (L.drop 199) 23500 58 3 4 0 = vL34_199 :=
  Nodes.suffix (start := 199) (count := 4) qL34_203 pL34_199

private noncomputable def vL34_195 : Nat :=
  fastBlock! L 23500 58 3 4 195 4 vL34_199

private theorem pL34_195 :
    Nodes.pack ((L.drop 195).take 4) 23500 58 3 4 vL34_199 = vL34_195 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_195 : Nodes.pack (L.drop 195) 23500 58 3 4 0 = vL34_195 :=
  Nodes.suffix (start := 195) (count := 4) qL34_199 pL34_195

private noncomputable def vL34_191 : Nat :=
  fastBlock! L 23500 58 3 4 191 4 vL34_195

private theorem pL34_191 :
    Nodes.pack ((L.drop 191).take 4) 23500 58 3 4 vL34_195 = vL34_191 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_191 : Nodes.pack (L.drop 191) 23500 58 3 4 0 = vL34_191 :=
  Nodes.suffix (start := 191) (count := 4) qL34_195 pL34_191

private noncomputable def vL34_187 : Nat :=
  fastBlock! L 23500 58 3 4 187 4 vL34_191

private theorem pL34_187 :
    Nodes.pack ((L.drop 187).take 4) 23500 58 3 4 vL34_191 = vL34_187 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_187 : Nodes.pack (L.drop 187) 23500 58 3 4 0 = vL34_187 :=
  Nodes.suffix (start := 187) (count := 4) qL34_191 pL34_187

private noncomputable def vL34_183 : Nat :=
  fastBlock! L 23500 58 3 4 183 4 vL34_187

private theorem pL34_183 :
    Nodes.pack ((L.drop 183).take 4) 23500 58 3 4 vL34_187 = vL34_183 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_183 : Nodes.pack (L.drop 183) 23500 58 3 4 0 = vL34_183 :=
  Nodes.suffix (start := 183) (count := 4) qL34_187 pL34_183

private noncomputable def vL34_179 : Nat :=
  fastBlock! L 23500 58 3 4 179 4 vL34_183

private theorem pL34_179 :
    Nodes.pack ((L.drop 179).take 4) 23500 58 3 4 vL34_183 = vL34_179 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_179 : Nodes.pack (L.drop 179) 23500 58 3 4 0 = vL34_179 :=
  Nodes.suffix (start := 179) (count := 4) qL34_183 pL34_179

private theorem pL34_175 :
    Nodes.pack ((L.drop 175).take 4) 23500 58 3 4 vL34_179 = vL34_175 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL34_175 : Nodes.pack (L.drop 175) 23500 58 3 4 0 = vL34_175 :=
  Nodes.suffix (start := 175) (count := 4) qL34_179 pL34_175

end Erdos699.Peaks.Eight.Ord0143.P232
