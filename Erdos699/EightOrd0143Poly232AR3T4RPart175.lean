module

public import Erdos699.EightOrd0143Poly232AR3T4REdges

/-!
# Rows 175 through 232 for form A, table R, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR34_231 : Nat :=
  fastBlock! R 23500 58 3 4 231 2 0

private theorem qR34_231 : Nodes.pack (R.drop 231) 23500 58 3 4 0 = vR34_231 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR34_227 : Nat :=
  fastBlock! R 23500 58 3 4 227 4 vR34_231

private theorem pR34_227 :
    Nodes.pack ((R.drop 227).take 4) 23500 58 3 4 vR34_231 = vR34_227 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_227 : Nodes.pack (R.drop 227) 23500 58 3 4 0 = vR34_227 :=
  Nodes.suffix (start := 227) (count := 4) qR34_231 pR34_227

private noncomputable def vR34_223 : Nat :=
  fastBlock! R 23500 58 3 4 223 4 vR34_227

private theorem pR34_223 :
    Nodes.pack ((R.drop 223).take 4) 23500 58 3 4 vR34_227 = vR34_223 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_223 : Nodes.pack (R.drop 223) 23500 58 3 4 0 = vR34_223 :=
  Nodes.suffix (start := 223) (count := 4) qR34_227 pR34_223

private noncomputable def vR34_219 : Nat :=
  fastBlock! R 23500 58 3 4 219 4 vR34_223

private theorem pR34_219 :
    Nodes.pack ((R.drop 219).take 4) 23500 58 3 4 vR34_223 = vR34_219 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_219 : Nodes.pack (R.drop 219) 23500 58 3 4 0 = vR34_219 :=
  Nodes.suffix (start := 219) (count := 4) qR34_223 pR34_219

private noncomputable def vR34_215 : Nat :=
  fastBlock! R 23500 58 3 4 215 4 vR34_219

private theorem pR34_215 :
    Nodes.pack ((R.drop 215).take 4) 23500 58 3 4 vR34_219 = vR34_215 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_215 : Nodes.pack (R.drop 215) 23500 58 3 4 0 = vR34_215 :=
  Nodes.suffix (start := 215) (count := 4) qR34_219 pR34_215

private noncomputable def vR34_211 : Nat :=
  fastBlock! R 23500 58 3 4 211 4 vR34_215

private theorem pR34_211 :
    Nodes.pack ((R.drop 211).take 4) 23500 58 3 4 vR34_215 = vR34_211 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_211 : Nodes.pack (R.drop 211) 23500 58 3 4 0 = vR34_211 :=
  Nodes.suffix (start := 211) (count := 4) qR34_215 pR34_211

private noncomputable def vR34_207 : Nat :=
  fastBlock! R 23500 58 3 4 207 4 vR34_211

private theorem pR34_207 :
    Nodes.pack ((R.drop 207).take 4) 23500 58 3 4 vR34_211 = vR34_207 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_207 : Nodes.pack (R.drop 207) 23500 58 3 4 0 = vR34_207 :=
  Nodes.suffix (start := 207) (count := 4) qR34_211 pR34_207

private noncomputable def vR34_203 : Nat :=
  fastBlock! R 23500 58 3 4 203 4 vR34_207

private theorem pR34_203 :
    Nodes.pack ((R.drop 203).take 4) 23500 58 3 4 vR34_207 = vR34_203 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_203 : Nodes.pack (R.drop 203) 23500 58 3 4 0 = vR34_203 :=
  Nodes.suffix (start := 203) (count := 4) qR34_207 pR34_203

private noncomputable def vR34_199 : Nat :=
  fastBlock! R 23500 58 3 4 199 4 vR34_203

private theorem pR34_199 :
    Nodes.pack ((R.drop 199).take 4) 23500 58 3 4 vR34_203 = vR34_199 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_199 : Nodes.pack (R.drop 199) 23500 58 3 4 0 = vR34_199 :=
  Nodes.suffix (start := 199) (count := 4) qR34_203 pR34_199

private noncomputable def vR34_195 : Nat :=
  fastBlock! R 23500 58 3 4 195 4 vR34_199

private theorem pR34_195 :
    Nodes.pack ((R.drop 195).take 4) 23500 58 3 4 vR34_199 = vR34_195 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_195 : Nodes.pack (R.drop 195) 23500 58 3 4 0 = vR34_195 :=
  Nodes.suffix (start := 195) (count := 4) qR34_199 pR34_195

private noncomputable def vR34_191 : Nat :=
  fastBlock! R 23500 58 3 4 191 4 vR34_195

private theorem pR34_191 :
    Nodes.pack ((R.drop 191).take 4) 23500 58 3 4 vR34_195 = vR34_191 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_191 : Nodes.pack (R.drop 191) 23500 58 3 4 0 = vR34_191 :=
  Nodes.suffix (start := 191) (count := 4) qR34_195 pR34_191

private noncomputable def vR34_187 : Nat :=
  fastBlock! R 23500 58 3 4 187 4 vR34_191

private theorem pR34_187 :
    Nodes.pack ((R.drop 187).take 4) 23500 58 3 4 vR34_191 = vR34_187 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_187 : Nodes.pack (R.drop 187) 23500 58 3 4 0 = vR34_187 :=
  Nodes.suffix (start := 187) (count := 4) qR34_191 pR34_187

private noncomputable def vR34_183 : Nat :=
  fastBlock! R 23500 58 3 4 183 4 vR34_187

private theorem pR34_183 :
    Nodes.pack ((R.drop 183).take 4) 23500 58 3 4 vR34_187 = vR34_183 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_183 : Nodes.pack (R.drop 183) 23500 58 3 4 0 = vR34_183 :=
  Nodes.suffix (start := 183) (count := 4) qR34_187 pR34_183

private noncomputable def vR34_179 : Nat :=
  fastBlock! R 23500 58 3 4 179 4 vR34_183

private theorem pR34_179 :
    Nodes.pack ((R.drop 179).take 4) 23500 58 3 4 vR34_183 = vR34_179 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_179 : Nodes.pack (R.drop 179) 23500 58 3 4 0 = vR34_179 :=
  Nodes.suffix (start := 179) (count := 4) qR34_183 pR34_179

private theorem pR34_175 :
    Nodes.pack ((R.drop 175).take 4) 23500 58 3 4 vR34_179 = vR34_175 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR34_175 : Nodes.pack (R.drop 175) 23500 58 3 4 0 = vR34_175 :=
  Nodes.suffix (start := 175) (count := 4) qR34_179 pR34_175

end Erdos699.Peaks.Eight.Ord0143.P232
