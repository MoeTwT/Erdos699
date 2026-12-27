module

public import Erdos699.EightOrd0143Poly232BR3T4QEdges

/-!
# Rows 175 through 232 for form B, table Q, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ34_231 : Nat :=
  fastBlock! Q 23500 58 3 4 231 2 0

private theorem qQ34_231 : Nodes.pack (Q.drop 231) 23500 58 3 4 0 = vQ34_231 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ34_227 : Nat :=
  fastBlock! Q 23500 58 3 4 227 4 vQ34_231

private theorem pQ34_227 :
    Nodes.pack ((Q.drop 227).take 4) 23500 58 3 4 vQ34_231 = vQ34_227 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_227 : Nodes.pack (Q.drop 227) 23500 58 3 4 0 = vQ34_227 :=
  Nodes.suffix (start := 227) (count := 4) qQ34_231 pQ34_227

private noncomputable def vQ34_223 : Nat :=
  fastBlock! Q 23500 58 3 4 223 4 vQ34_227

private theorem pQ34_223 :
    Nodes.pack ((Q.drop 223).take 4) 23500 58 3 4 vQ34_227 = vQ34_223 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_223 : Nodes.pack (Q.drop 223) 23500 58 3 4 0 = vQ34_223 :=
  Nodes.suffix (start := 223) (count := 4) qQ34_227 pQ34_223

private noncomputable def vQ34_219 : Nat :=
  fastBlock! Q 23500 58 3 4 219 4 vQ34_223

private theorem pQ34_219 :
    Nodes.pack ((Q.drop 219).take 4) 23500 58 3 4 vQ34_223 = vQ34_219 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_219 : Nodes.pack (Q.drop 219) 23500 58 3 4 0 = vQ34_219 :=
  Nodes.suffix (start := 219) (count := 4) qQ34_223 pQ34_219

private noncomputable def vQ34_215 : Nat :=
  fastBlock! Q 23500 58 3 4 215 4 vQ34_219

private theorem pQ34_215 :
    Nodes.pack ((Q.drop 215).take 4) 23500 58 3 4 vQ34_219 = vQ34_215 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_215 : Nodes.pack (Q.drop 215) 23500 58 3 4 0 = vQ34_215 :=
  Nodes.suffix (start := 215) (count := 4) qQ34_219 pQ34_215

private noncomputable def vQ34_211 : Nat :=
  fastBlock! Q 23500 58 3 4 211 4 vQ34_215

private theorem pQ34_211 :
    Nodes.pack ((Q.drop 211).take 4) 23500 58 3 4 vQ34_215 = vQ34_211 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_211 : Nodes.pack (Q.drop 211) 23500 58 3 4 0 = vQ34_211 :=
  Nodes.suffix (start := 211) (count := 4) qQ34_215 pQ34_211

private noncomputable def vQ34_207 : Nat :=
  fastBlock! Q 23500 58 3 4 207 4 vQ34_211

private theorem pQ34_207 :
    Nodes.pack ((Q.drop 207).take 4) 23500 58 3 4 vQ34_211 = vQ34_207 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_207 : Nodes.pack (Q.drop 207) 23500 58 3 4 0 = vQ34_207 :=
  Nodes.suffix (start := 207) (count := 4) qQ34_211 pQ34_207

private noncomputable def vQ34_203 : Nat :=
  fastBlock! Q 23500 58 3 4 203 4 vQ34_207

private theorem pQ34_203 :
    Nodes.pack ((Q.drop 203).take 4) 23500 58 3 4 vQ34_207 = vQ34_203 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_203 : Nodes.pack (Q.drop 203) 23500 58 3 4 0 = vQ34_203 :=
  Nodes.suffix (start := 203) (count := 4) qQ34_207 pQ34_203

private noncomputable def vQ34_199 : Nat :=
  fastBlock! Q 23500 58 3 4 199 4 vQ34_203

private theorem pQ34_199 :
    Nodes.pack ((Q.drop 199).take 4) 23500 58 3 4 vQ34_203 = vQ34_199 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_199 : Nodes.pack (Q.drop 199) 23500 58 3 4 0 = vQ34_199 :=
  Nodes.suffix (start := 199) (count := 4) qQ34_203 pQ34_199

private noncomputable def vQ34_195 : Nat :=
  fastBlock! Q 23500 58 3 4 195 4 vQ34_199

private theorem pQ34_195 :
    Nodes.pack ((Q.drop 195).take 4) 23500 58 3 4 vQ34_199 = vQ34_195 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_195 : Nodes.pack (Q.drop 195) 23500 58 3 4 0 = vQ34_195 :=
  Nodes.suffix (start := 195) (count := 4) qQ34_199 pQ34_195

private noncomputable def vQ34_191 : Nat :=
  fastBlock! Q 23500 58 3 4 191 4 vQ34_195

private theorem pQ34_191 :
    Nodes.pack ((Q.drop 191).take 4) 23500 58 3 4 vQ34_195 = vQ34_191 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_191 : Nodes.pack (Q.drop 191) 23500 58 3 4 0 = vQ34_191 :=
  Nodes.suffix (start := 191) (count := 4) qQ34_195 pQ34_191

private noncomputable def vQ34_187 : Nat :=
  fastBlock! Q 23500 58 3 4 187 4 vQ34_191

private theorem pQ34_187 :
    Nodes.pack ((Q.drop 187).take 4) 23500 58 3 4 vQ34_191 = vQ34_187 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_187 : Nodes.pack (Q.drop 187) 23500 58 3 4 0 = vQ34_187 :=
  Nodes.suffix (start := 187) (count := 4) qQ34_191 pQ34_187

private noncomputable def vQ34_183 : Nat :=
  fastBlock! Q 23500 58 3 4 183 4 vQ34_187

private theorem pQ34_183 :
    Nodes.pack ((Q.drop 183).take 4) 23500 58 3 4 vQ34_187 = vQ34_183 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_183 : Nodes.pack (Q.drop 183) 23500 58 3 4 0 = vQ34_183 :=
  Nodes.suffix (start := 183) (count := 4) qQ34_187 pQ34_183

private noncomputable def vQ34_179 : Nat :=
  fastBlock! Q 23500 58 3 4 179 4 vQ34_183

private theorem pQ34_179 :
    Nodes.pack ((Q.drop 179).take 4) 23500 58 3 4 vQ34_183 = vQ34_179 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_179 : Nodes.pack (Q.drop 179) 23500 58 3 4 0 = vQ34_179 :=
  Nodes.suffix (start := 179) (count := 4) qQ34_183 pQ34_179

private theorem pQ34_175 :
    Nodes.pack ((Q.drop 175).take 4) 23500 58 3 4 vQ34_179 = vQ34_175 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ34_175 : Nodes.pack (Q.drop 175) 23500 58 3 4 0 = vQ34_175 :=
  Nodes.suffix (start := 175) (count := 4) qQ34_179 pQ34_175

end Erdos699.Peaks.Eight.Ord0143.P232
