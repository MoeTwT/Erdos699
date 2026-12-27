module

public import Erdos699.EightOrd0143Poly232AR2T3LEdges

/-!
# Rows 175 through 232 for form A, table L, point (2, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL23_231 : Nat :=
  fastBlock! L 23500 52 2 3 231 2 0

private theorem qL23_231 : Nodes.pack (L.drop 231) 23500 52 2 3 0 = vL23_231 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL23_227 : Nat :=
  fastBlock! L 23500 52 2 3 227 4 vL23_231

private theorem pL23_227 :
    Nodes.pack ((L.drop 227).take 4) 23500 52 2 3 vL23_231 = vL23_227 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_227 : Nodes.pack (L.drop 227) 23500 52 2 3 0 = vL23_227 :=
  Nodes.suffix (start := 227) (count := 4) qL23_231 pL23_227

private noncomputable def vL23_223 : Nat :=
  fastBlock! L 23500 52 2 3 223 4 vL23_227

private theorem pL23_223 :
    Nodes.pack ((L.drop 223).take 4) 23500 52 2 3 vL23_227 = vL23_223 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_223 : Nodes.pack (L.drop 223) 23500 52 2 3 0 = vL23_223 :=
  Nodes.suffix (start := 223) (count := 4) qL23_227 pL23_223

private noncomputable def vL23_219 : Nat :=
  fastBlock! L 23500 52 2 3 219 4 vL23_223

private theorem pL23_219 :
    Nodes.pack ((L.drop 219).take 4) 23500 52 2 3 vL23_223 = vL23_219 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_219 : Nodes.pack (L.drop 219) 23500 52 2 3 0 = vL23_219 :=
  Nodes.suffix (start := 219) (count := 4) qL23_223 pL23_219

private noncomputable def vL23_215 : Nat :=
  fastBlock! L 23500 52 2 3 215 4 vL23_219

private theorem pL23_215 :
    Nodes.pack ((L.drop 215).take 4) 23500 52 2 3 vL23_219 = vL23_215 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_215 : Nodes.pack (L.drop 215) 23500 52 2 3 0 = vL23_215 :=
  Nodes.suffix (start := 215) (count := 4) qL23_219 pL23_215

private noncomputable def vL23_211 : Nat :=
  fastBlock! L 23500 52 2 3 211 4 vL23_215

private theorem pL23_211 :
    Nodes.pack ((L.drop 211).take 4) 23500 52 2 3 vL23_215 = vL23_211 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_211 : Nodes.pack (L.drop 211) 23500 52 2 3 0 = vL23_211 :=
  Nodes.suffix (start := 211) (count := 4) qL23_215 pL23_211

private noncomputable def vL23_207 : Nat :=
  fastBlock! L 23500 52 2 3 207 4 vL23_211

private theorem pL23_207 :
    Nodes.pack ((L.drop 207).take 4) 23500 52 2 3 vL23_211 = vL23_207 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_207 : Nodes.pack (L.drop 207) 23500 52 2 3 0 = vL23_207 :=
  Nodes.suffix (start := 207) (count := 4) qL23_211 pL23_207

private noncomputable def vL23_203 : Nat :=
  fastBlock! L 23500 52 2 3 203 4 vL23_207

private theorem pL23_203 :
    Nodes.pack ((L.drop 203).take 4) 23500 52 2 3 vL23_207 = vL23_203 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_203 : Nodes.pack (L.drop 203) 23500 52 2 3 0 = vL23_203 :=
  Nodes.suffix (start := 203) (count := 4) qL23_207 pL23_203

private noncomputable def vL23_199 : Nat :=
  fastBlock! L 23500 52 2 3 199 4 vL23_203

private theorem pL23_199 :
    Nodes.pack ((L.drop 199).take 4) 23500 52 2 3 vL23_203 = vL23_199 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_199 : Nodes.pack (L.drop 199) 23500 52 2 3 0 = vL23_199 :=
  Nodes.suffix (start := 199) (count := 4) qL23_203 pL23_199

private noncomputable def vL23_195 : Nat :=
  fastBlock! L 23500 52 2 3 195 4 vL23_199

private theorem pL23_195 :
    Nodes.pack ((L.drop 195).take 4) 23500 52 2 3 vL23_199 = vL23_195 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_195 : Nodes.pack (L.drop 195) 23500 52 2 3 0 = vL23_195 :=
  Nodes.suffix (start := 195) (count := 4) qL23_199 pL23_195

private noncomputable def vL23_191 : Nat :=
  fastBlock! L 23500 52 2 3 191 4 vL23_195

private theorem pL23_191 :
    Nodes.pack ((L.drop 191).take 4) 23500 52 2 3 vL23_195 = vL23_191 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_191 : Nodes.pack (L.drop 191) 23500 52 2 3 0 = vL23_191 :=
  Nodes.suffix (start := 191) (count := 4) qL23_195 pL23_191

private noncomputable def vL23_187 : Nat :=
  fastBlock! L 23500 52 2 3 187 4 vL23_191

private theorem pL23_187 :
    Nodes.pack ((L.drop 187).take 4) 23500 52 2 3 vL23_191 = vL23_187 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_187 : Nodes.pack (L.drop 187) 23500 52 2 3 0 = vL23_187 :=
  Nodes.suffix (start := 187) (count := 4) qL23_191 pL23_187

private noncomputable def vL23_183 : Nat :=
  fastBlock! L 23500 52 2 3 183 4 vL23_187

private theorem pL23_183 :
    Nodes.pack ((L.drop 183).take 4) 23500 52 2 3 vL23_187 = vL23_183 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_183 : Nodes.pack (L.drop 183) 23500 52 2 3 0 = vL23_183 :=
  Nodes.suffix (start := 183) (count := 4) qL23_187 pL23_183

private noncomputable def vL23_179 : Nat :=
  fastBlock! L 23500 52 2 3 179 4 vL23_183

private theorem pL23_179 :
    Nodes.pack ((L.drop 179).take 4) 23500 52 2 3 vL23_183 = vL23_179 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_179 : Nodes.pack (L.drop 179) 23500 52 2 3 0 = vL23_179 :=
  Nodes.suffix (start := 179) (count := 4) qL23_183 pL23_179

private theorem pL23_175 :
    Nodes.pack ((L.drop 175).take 4) 23500 52 2 3 vL23_179 = vL23_175 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL23_175 : Nodes.pack (L.drop 175) 23500 52 2 3 0 = vL23_175 :=
  Nodes.suffix (start := 175) (count := 4) qL23_179 pL23_175

end Erdos699.Peaks.Eight.Ord0143.P232
