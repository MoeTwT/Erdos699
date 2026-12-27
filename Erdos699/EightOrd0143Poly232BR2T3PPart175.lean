module

public import Erdos699.EightOrd0143Poly232BR2T3PEdges

/-!
# Rows 175 through 232 for form B, table P, point (2, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP23_231 : Nat :=
  fastBlock! P 23500 52 2 3 231 2 0

private theorem qP23_231 : Nodes.pack (P.drop 231) 23500 52 2 3 0 = vP23_231 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP23_227 : Nat :=
  fastBlock! P 23500 52 2 3 227 4 vP23_231

private theorem pP23_227 :
    Nodes.pack ((P.drop 227).take 4) 23500 52 2 3 vP23_231 = vP23_227 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_227 : Nodes.pack (P.drop 227) 23500 52 2 3 0 = vP23_227 :=
  Nodes.suffix (start := 227) (count := 4) qP23_231 pP23_227

private noncomputable def vP23_223 : Nat :=
  fastBlock! P 23500 52 2 3 223 4 vP23_227

private theorem pP23_223 :
    Nodes.pack ((P.drop 223).take 4) 23500 52 2 3 vP23_227 = vP23_223 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_223 : Nodes.pack (P.drop 223) 23500 52 2 3 0 = vP23_223 :=
  Nodes.suffix (start := 223) (count := 4) qP23_227 pP23_223

private noncomputable def vP23_219 : Nat :=
  fastBlock! P 23500 52 2 3 219 4 vP23_223

private theorem pP23_219 :
    Nodes.pack ((P.drop 219).take 4) 23500 52 2 3 vP23_223 = vP23_219 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_219 : Nodes.pack (P.drop 219) 23500 52 2 3 0 = vP23_219 :=
  Nodes.suffix (start := 219) (count := 4) qP23_223 pP23_219

private noncomputable def vP23_215 : Nat :=
  fastBlock! P 23500 52 2 3 215 4 vP23_219

private theorem pP23_215 :
    Nodes.pack ((P.drop 215).take 4) 23500 52 2 3 vP23_219 = vP23_215 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_215 : Nodes.pack (P.drop 215) 23500 52 2 3 0 = vP23_215 :=
  Nodes.suffix (start := 215) (count := 4) qP23_219 pP23_215

private noncomputable def vP23_211 : Nat :=
  fastBlock! P 23500 52 2 3 211 4 vP23_215

private theorem pP23_211 :
    Nodes.pack ((P.drop 211).take 4) 23500 52 2 3 vP23_215 = vP23_211 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_211 : Nodes.pack (P.drop 211) 23500 52 2 3 0 = vP23_211 :=
  Nodes.suffix (start := 211) (count := 4) qP23_215 pP23_211

private noncomputable def vP23_207 : Nat :=
  fastBlock! P 23500 52 2 3 207 4 vP23_211

private theorem pP23_207 :
    Nodes.pack ((P.drop 207).take 4) 23500 52 2 3 vP23_211 = vP23_207 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_207 : Nodes.pack (P.drop 207) 23500 52 2 3 0 = vP23_207 :=
  Nodes.suffix (start := 207) (count := 4) qP23_211 pP23_207

private noncomputable def vP23_203 : Nat :=
  fastBlock! P 23500 52 2 3 203 4 vP23_207

private theorem pP23_203 :
    Nodes.pack ((P.drop 203).take 4) 23500 52 2 3 vP23_207 = vP23_203 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_203 : Nodes.pack (P.drop 203) 23500 52 2 3 0 = vP23_203 :=
  Nodes.suffix (start := 203) (count := 4) qP23_207 pP23_203

private noncomputable def vP23_199 : Nat :=
  fastBlock! P 23500 52 2 3 199 4 vP23_203

private theorem pP23_199 :
    Nodes.pack ((P.drop 199).take 4) 23500 52 2 3 vP23_203 = vP23_199 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_199 : Nodes.pack (P.drop 199) 23500 52 2 3 0 = vP23_199 :=
  Nodes.suffix (start := 199) (count := 4) qP23_203 pP23_199

private noncomputable def vP23_195 : Nat :=
  fastBlock! P 23500 52 2 3 195 4 vP23_199

private theorem pP23_195 :
    Nodes.pack ((P.drop 195).take 4) 23500 52 2 3 vP23_199 = vP23_195 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_195 : Nodes.pack (P.drop 195) 23500 52 2 3 0 = vP23_195 :=
  Nodes.suffix (start := 195) (count := 4) qP23_199 pP23_195

private noncomputable def vP23_191 : Nat :=
  fastBlock! P 23500 52 2 3 191 4 vP23_195

private theorem pP23_191 :
    Nodes.pack ((P.drop 191).take 4) 23500 52 2 3 vP23_195 = vP23_191 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_191 : Nodes.pack (P.drop 191) 23500 52 2 3 0 = vP23_191 :=
  Nodes.suffix (start := 191) (count := 4) qP23_195 pP23_191

private noncomputable def vP23_187 : Nat :=
  fastBlock! P 23500 52 2 3 187 4 vP23_191

private theorem pP23_187 :
    Nodes.pack ((P.drop 187).take 4) 23500 52 2 3 vP23_191 = vP23_187 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_187 : Nodes.pack (P.drop 187) 23500 52 2 3 0 = vP23_187 :=
  Nodes.suffix (start := 187) (count := 4) qP23_191 pP23_187

private noncomputable def vP23_183 : Nat :=
  fastBlock! P 23500 52 2 3 183 4 vP23_187

private theorem pP23_183 :
    Nodes.pack ((P.drop 183).take 4) 23500 52 2 3 vP23_187 = vP23_183 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_183 : Nodes.pack (P.drop 183) 23500 52 2 3 0 = vP23_183 :=
  Nodes.suffix (start := 183) (count := 4) qP23_187 pP23_183

private noncomputable def vP23_179 : Nat :=
  fastBlock! P 23500 52 2 3 179 4 vP23_183

private theorem pP23_179 :
    Nodes.pack ((P.drop 179).take 4) 23500 52 2 3 vP23_183 = vP23_179 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_179 : Nodes.pack (P.drop 179) 23500 52 2 3 0 = vP23_179 :=
  Nodes.suffix (start := 179) (count := 4) qP23_183 pP23_179

private theorem pP23_175 :
    Nodes.pack ((P.drop 175).take 4) 23500 52 2 3 vP23_179 = vP23_175 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP23_175 : Nodes.pack (P.drop 175) 23500 52 2 3 0 = vP23_175 :=
  Nodes.suffix (start := 175) (count := 4) qP23_179 pP23_175

end Erdos699.Peaks.Eight.Ord0143.P232
