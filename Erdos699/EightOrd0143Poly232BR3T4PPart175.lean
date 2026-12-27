module

public import Erdos699.EightOrd0143Poly232BR3T4PEdges

/-!
# Rows 175 through 232 for form B, table P, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP34_231 : Nat :=
  fastBlock! P 23500 58 3 4 231 2 0

private theorem qP34_231 : Nodes.pack (P.drop 231) 23500 58 3 4 0 = vP34_231 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP34_227 : Nat :=
  fastBlock! P 23500 58 3 4 227 4 vP34_231

private theorem pP34_227 :
    Nodes.pack ((P.drop 227).take 4) 23500 58 3 4 vP34_231 = vP34_227 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_227 : Nodes.pack (P.drop 227) 23500 58 3 4 0 = vP34_227 :=
  Nodes.suffix (start := 227) (count := 4) qP34_231 pP34_227

private noncomputable def vP34_223 : Nat :=
  fastBlock! P 23500 58 3 4 223 4 vP34_227

private theorem pP34_223 :
    Nodes.pack ((P.drop 223).take 4) 23500 58 3 4 vP34_227 = vP34_223 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_223 : Nodes.pack (P.drop 223) 23500 58 3 4 0 = vP34_223 :=
  Nodes.suffix (start := 223) (count := 4) qP34_227 pP34_223

private noncomputable def vP34_219 : Nat :=
  fastBlock! P 23500 58 3 4 219 4 vP34_223

private theorem pP34_219 :
    Nodes.pack ((P.drop 219).take 4) 23500 58 3 4 vP34_223 = vP34_219 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_219 : Nodes.pack (P.drop 219) 23500 58 3 4 0 = vP34_219 :=
  Nodes.suffix (start := 219) (count := 4) qP34_223 pP34_219

private noncomputable def vP34_215 : Nat :=
  fastBlock! P 23500 58 3 4 215 4 vP34_219

private theorem pP34_215 :
    Nodes.pack ((P.drop 215).take 4) 23500 58 3 4 vP34_219 = vP34_215 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_215 : Nodes.pack (P.drop 215) 23500 58 3 4 0 = vP34_215 :=
  Nodes.suffix (start := 215) (count := 4) qP34_219 pP34_215

private noncomputable def vP34_211 : Nat :=
  fastBlock! P 23500 58 3 4 211 4 vP34_215

private theorem pP34_211 :
    Nodes.pack ((P.drop 211).take 4) 23500 58 3 4 vP34_215 = vP34_211 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_211 : Nodes.pack (P.drop 211) 23500 58 3 4 0 = vP34_211 :=
  Nodes.suffix (start := 211) (count := 4) qP34_215 pP34_211

private noncomputable def vP34_207 : Nat :=
  fastBlock! P 23500 58 3 4 207 4 vP34_211

private theorem pP34_207 :
    Nodes.pack ((P.drop 207).take 4) 23500 58 3 4 vP34_211 = vP34_207 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_207 : Nodes.pack (P.drop 207) 23500 58 3 4 0 = vP34_207 :=
  Nodes.suffix (start := 207) (count := 4) qP34_211 pP34_207

private noncomputable def vP34_203 : Nat :=
  fastBlock! P 23500 58 3 4 203 4 vP34_207

private theorem pP34_203 :
    Nodes.pack ((P.drop 203).take 4) 23500 58 3 4 vP34_207 = vP34_203 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_203 : Nodes.pack (P.drop 203) 23500 58 3 4 0 = vP34_203 :=
  Nodes.suffix (start := 203) (count := 4) qP34_207 pP34_203

private noncomputable def vP34_199 : Nat :=
  fastBlock! P 23500 58 3 4 199 4 vP34_203

private theorem pP34_199 :
    Nodes.pack ((P.drop 199).take 4) 23500 58 3 4 vP34_203 = vP34_199 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_199 : Nodes.pack (P.drop 199) 23500 58 3 4 0 = vP34_199 :=
  Nodes.suffix (start := 199) (count := 4) qP34_203 pP34_199

private noncomputable def vP34_195 : Nat :=
  fastBlock! P 23500 58 3 4 195 4 vP34_199

private theorem pP34_195 :
    Nodes.pack ((P.drop 195).take 4) 23500 58 3 4 vP34_199 = vP34_195 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_195 : Nodes.pack (P.drop 195) 23500 58 3 4 0 = vP34_195 :=
  Nodes.suffix (start := 195) (count := 4) qP34_199 pP34_195

private noncomputable def vP34_191 : Nat :=
  fastBlock! P 23500 58 3 4 191 4 vP34_195

private theorem pP34_191 :
    Nodes.pack ((P.drop 191).take 4) 23500 58 3 4 vP34_195 = vP34_191 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_191 : Nodes.pack (P.drop 191) 23500 58 3 4 0 = vP34_191 :=
  Nodes.suffix (start := 191) (count := 4) qP34_195 pP34_191

private noncomputable def vP34_187 : Nat :=
  fastBlock! P 23500 58 3 4 187 4 vP34_191

private theorem pP34_187 :
    Nodes.pack ((P.drop 187).take 4) 23500 58 3 4 vP34_191 = vP34_187 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_187 : Nodes.pack (P.drop 187) 23500 58 3 4 0 = vP34_187 :=
  Nodes.suffix (start := 187) (count := 4) qP34_191 pP34_187

private noncomputable def vP34_183 : Nat :=
  fastBlock! P 23500 58 3 4 183 4 vP34_187

private theorem pP34_183 :
    Nodes.pack ((P.drop 183).take 4) 23500 58 3 4 vP34_187 = vP34_183 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_183 : Nodes.pack (P.drop 183) 23500 58 3 4 0 = vP34_183 :=
  Nodes.suffix (start := 183) (count := 4) qP34_187 pP34_183

private noncomputable def vP34_179 : Nat :=
  fastBlock! P 23500 58 3 4 179 4 vP34_183

private theorem pP34_179 :
    Nodes.pack ((P.drop 179).take 4) 23500 58 3 4 vP34_183 = vP34_179 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_179 : Nodes.pack (P.drop 179) 23500 58 3 4 0 = vP34_179 :=
  Nodes.suffix (start := 179) (count := 4) qP34_183 pP34_179

private theorem pP34_175 :
    Nodes.pack ((P.drop 175).take 4) 23500 58 3 4 vP34_179 = vP34_175 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP34_175 : Nodes.pack (P.drop 175) 23500 58 3 4 0 = vP34_175 :=
  Nodes.suffix (start := 175) (count := 4) qP34_179 pP34_175

end Erdos699.Peaks.Eight.Ord0143.P232
