module

public import Erdos699.EightOrd0143Poly232AR2T3REdges

/-!
# Rows 175 through 232 for form A, table R, point (2, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR23_231 : Nat :=
  fastBlock! R 23500 52 2 3 231 2 0

private theorem qR23_231 : Nodes.pack (R.drop 231) 23500 52 2 3 0 = vR23_231 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR23_227 : Nat :=
  fastBlock! R 23500 52 2 3 227 4 vR23_231

private theorem pR23_227 :
    Nodes.pack ((R.drop 227).take 4) 23500 52 2 3 vR23_231 = vR23_227 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_227 : Nodes.pack (R.drop 227) 23500 52 2 3 0 = vR23_227 :=
  Nodes.suffix (start := 227) (count := 4) qR23_231 pR23_227

private noncomputable def vR23_223 : Nat :=
  fastBlock! R 23500 52 2 3 223 4 vR23_227

private theorem pR23_223 :
    Nodes.pack ((R.drop 223).take 4) 23500 52 2 3 vR23_227 = vR23_223 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_223 : Nodes.pack (R.drop 223) 23500 52 2 3 0 = vR23_223 :=
  Nodes.suffix (start := 223) (count := 4) qR23_227 pR23_223

private noncomputable def vR23_219 : Nat :=
  fastBlock! R 23500 52 2 3 219 4 vR23_223

private theorem pR23_219 :
    Nodes.pack ((R.drop 219).take 4) 23500 52 2 3 vR23_223 = vR23_219 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_219 : Nodes.pack (R.drop 219) 23500 52 2 3 0 = vR23_219 :=
  Nodes.suffix (start := 219) (count := 4) qR23_223 pR23_219

private noncomputable def vR23_215 : Nat :=
  fastBlock! R 23500 52 2 3 215 4 vR23_219

private theorem pR23_215 :
    Nodes.pack ((R.drop 215).take 4) 23500 52 2 3 vR23_219 = vR23_215 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_215 : Nodes.pack (R.drop 215) 23500 52 2 3 0 = vR23_215 :=
  Nodes.suffix (start := 215) (count := 4) qR23_219 pR23_215

private noncomputable def vR23_211 : Nat :=
  fastBlock! R 23500 52 2 3 211 4 vR23_215

private theorem pR23_211 :
    Nodes.pack ((R.drop 211).take 4) 23500 52 2 3 vR23_215 = vR23_211 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_211 : Nodes.pack (R.drop 211) 23500 52 2 3 0 = vR23_211 :=
  Nodes.suffix (start := 211) (count := 4) qR23_215 pR23_211

private noncomputable def vR23_207 : Nat :=
  fastBlock! R 23500 52 2 3 207 4 vR23_211

private theorem pR23_207 :
    Nodes.pack ((R.drop 207).take 4) 23500 52 2 3 vR23_211 = vR23_207 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_207 : Nodes.pack (R.drop 207) 23500 52 2 3 0 = vR23_207 :=
  Nodes.suffix (start := 207) (count := 4) qR23_211 pR23_207

private noncomputable def vR23_203 : Nat :=
  fastBlock! R 23500 52 2 3 203 4 vR23_207

private theorem pR23_203 :
    Nodes.pack ((R.drop 203).take 4) 23500 52 2 3 vR23_207 = vR23_203 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_203 : Nodes.pack (R.drop 203) 23500 52 2 3 0 = vR23_203 :=
  Nodes.suffix (start := 203) (count := 4) qR23_207 pR23_203

private noncomputable def vR23_199 : Nat :=
  fastBlock! R 23500 52 2 3 199 4 vR23_203

private theorem pR23_199 :
    Nodes.pack ((R.drop 199).take 4) 23500 52 2 3 vR23_203 = vR23_199 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_199 : Nodes.pack (R.drop 199) 23500 52 2 3 0 = vR23_199 :=
  Nodes.suffix (start := 199) (count := 4) qR23_203 pR23_199

private noncomputable def vR23_195 : Nat :=
  fastBlock! R 23500 52 2 3 195 4 vR23_199

private theorem pR23_195 :
    Nodes.pack ((R.drop 195).take 4) 23500 52 2 3 vR23_199 = vR23_195 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_195 : Nodes.pack (R.drop 195) 23500 52 2 3 0 = vR23_195 :=
  Nodes.suffix (start := 195) (count := 4) qR23_199 pR23_195

private noncomputable def vR23_191 : Nat :=
  fastBlock! R 23500 52 2 3 191 4 vR23_195

private theorem pR23_191 :
    Nodes.pack ((R.drop 191).take 4) 23500 52 2 3 vR23_195 = vR23_191 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_191 : Nodes.pack (R.drop 191) 23500 52 2 3 0 = vR23_191 :=
  Nodes.suffix (start := 191) (count := 4) qR23_195 pR23_191

private noncomputable def vR23_187 : Nat :=
  fastBlock! R 23500 52 2 3 187 4 vR23_191

private theorem pR23_187 :
    Nodes.pack ((R.drop 187).take 4) 23500 52 2 3 vR23_191 = vR23_187 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_187 : Nodes.pack (R.drop 187) 23500 52 2 3 0 = vR23_187 :=
  Nodes.suffix (start := 187) (count := 4) qR23_191 pR23_187

private noncomputable def vR23_183 : Nat :=
  fastBlock! R 23500 52 2 3 183 4 vR23_187

private theorem pR23_183 :
    Nodes.pack ((R.drop 183).take 4) 23500 52 2 3 vR23_187 = vR23_183 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_183 : Nodes.pack (R.drop 183) 23500 52 2 3 0 = vR23_183 :=
  Nodes.suffix (start := 183) (count := 4) qR23_187 pR23_183

private noncomputable def vR23_179 : Nat :=
  fastBlock! R 23500 52 2 3 179 4 vR23_183

private theorem pR23_179 :
    Nodes.pack ((R.drop 179).take 4) 23500 52 2 3 vR23_183 = vR23_179 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR23_179 : Nodes.pack (R.drop 179) 23500 52 2 3 0 = vR23_179 :=
  Nodes.suffix (start := 179) (count := 4) qR23_183 pR23_179

private theorem pR23_175 :
    Nodes.pack ((R.drop 175).take 4) 23500 52 2 3 vR23_179 = vR23_175 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR23_175 : Nodes.pack (R.drop 175) 23500 52 2 3 0 = vR23_175 :=
  Nodes.suffix (start := 175) (count := 4) qR23_179 pR23_175

end Erdos699.Peaks.Eight.Ord0143.P232
