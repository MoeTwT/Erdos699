module

public import Erdos699.EightOrd0143Poly232BR2T3QEdges

/-!
# Rows 175 through 232 for form B, table Q, point (2, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ23_231 : Nat :=
  fastBlock! Q 23500 52 2 3 231 2 0

private theorem qQ23_231 : Nodes.pack (Q.drop 231) 23500 52 2 3 0 = vQ23_231 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ23_227 : Nat :=
  fastBlock! Q 23500 52 2 3 227 4 vQ23_231

private theorem pQ23_227 :
    Nodes.pack ((Q.drop 227).take 4) 23500 52 2 3 vQ23_231 = vQ23_227 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_227 : Nodes.pack (Q.drop 227) 23500 52 2 3 0 = vQ23_227 :=
  Nodes.suffix (start := 227) (count := 4) qQ23_231 pQ23_227

private noncomputable def vQ23_223 : Nat :=
  fastBlock! Q 23500 52 2 3 223 4 vQ23_227

private theorem pQ23_223 :
    Nodes.pack ((Q.drop 223).take 4) 23500 52 2 3 vQ23_227 = vQ23_223 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_223 : Nodes.pack (Q.drop 223) 23500 52 2 3 0 = vQ23_223 :=
  Nodes.suffix (start := 223) (count := 4) qQ23_227 pQ23_223

private noncomputable def vQ23_219 : Nat :=
  fastBlock! Q 23500 52 2 3 219 4 vQ23_223

private theorem pQ23_219 :
    Nodes.pack ((Q.drop 219).take 4) 23500 52 2 3 vQ23_223 = vQ23_219 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_219 : Nodes.pack (Q.drop 219) 23500 52 2 3 0 = vQ23_219 :=
  Nodes.suffix (start := 219) (count := 4) qQ23_223 pQ23_219

private noncomputable def vQ23_215 : Nat :=
  fastBlock! Q 23500 52 2 3 215 4 vQ23_219

private theorem pQ23_215 :
    Nodes.pack ((Q.drop 215).take 4) 23500 52 2 3 vQ23_219 = vQ23_215 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_215 : Nodes.pack (Q.drop 215) 23500 52 2 3 0 = vQ23_215 :=
  Nodes.suffix (start := 215) (count := 4) qQ23_219 pQ23_215

private noncomputable def vQ23_211 : Nat :=
  fastBlock! Q 23500 52 2 3 211 4 vQ23_215

private theorem pQ23_211 :
    Nodes.pack ((Q.drop 211).take 4) 23500 52 2 3 vQ23_215 = vQ23_211 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_211 : Nodes.pack (Q.drop 211) 23500 52 2 3 0 = vQ23_211 :=
  Nodes.suffix (start := 211) (count := 4) qQ23_215 pQ23_211

private noncomputable def vQ23_207 : Nat :=
  fastBlock! Q 23500 52 2 3 207 4 vQ23_211

private theorem pQ23_207 :
    Nodes.pack ((Q.drop 207).take 4) 23500 52 2 3 vQ23_211 = vQ23_207 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_207 : Nodes.pack (Q.drop 207) 23500 52 2 3 0 = vQ23_207 :=
  Nodes.suffix (start := 207) (count := 4) qQ23_211 pQ23_207

private noncomputable def vQ23_203 : Nat :=
  fastBlock! Q 23500 52 2 3 203 4 vQ23_207

private theorem pQ23_203 :
    Nodes.pack ((Q.drop 203).take 4) 23500 52 2 3 vQ23_207 = vQ23_203 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_203 : Nodes.pack (Q.drop 203) 23500 52 2 3 0 = vQ23_203 :=
  Nodes.suffix (start := 203) (count := 4) qQ23_207 pQ23_203

private noncomputable def vQ23_199 : Nat :=
  fastBlock! Q 23500 52 2 3 199 4 vQ23_203

private theorem pQ23_199 :
    Nodes.pack ((Q.drop 199).take 4) 23500 52 2 3 vQ23_203 = vQ23_199 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_199 : Nodes.pack (Q.drop 199) 23500 52 2 3 0 = vQ23_199 :=
  Nodes.suffix (start := 199) (count := 4) qQ23_203 pQ23_199

private noncomputable def vQ23_195 : Nat :=
  fastBlock! Q 23500 52 2 3 195 4 vQ23_199

private theorem pQ23_195 :
    Nodes.pack ((Q.drop 195).take 4) 23500 52 2 3 vQ23_199 = vQ23_195 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_195 : Nodes.pack (Q.drop 195) 23500 52 2 3 0 = vQ23_195 :=
  Nodes.suffix (start := 195) (count := 4) qQ23_199 pQ23_195

private noncomputable def vQ23_191 : Nat :=
  fastBlock! Q 23500 52 2 3 191 4 vQ23_195

private theorem pQ23_191 :
    Nodes.pack ((Q.drop 191).take 4) 23500 52 2 3 vQ23_195 = vQ23_191 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_191 : Nodes.pack (Q.drop 191) 23500 52 2 3 0 = vQ23_191 :=
  Nodes.suffix (start := 191) (count := 4) qQ23_195 pQ23_191

private noncomputable def vQ23_187 : Nat :=
  fastBlock! Q 23500 52 2 3 187 4 vQ23_191

private theorem pQ23_187 :
    Nodes.pack ((Q.drop 187).take 4) 23500 52 2 3 vQ23_191 = vQ23_187 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_187 : Nodes.pack (Q.drop 187) 23500 52 2 3 0 = vQ23_187 :=
  Nodes.suffix (start := 187) (count := 4) qQ23_191 pQ23_187

private noncomputable def vQ23_183 : Nat :=
  fastBlock! Q 23500 52 2 3 183 4 vQ23_187

private theorem pQ23_183 :
    Nodes.pack ((Q.drop 183).take 4) 23500 52 2 3 vQ23_187 = vQ23_183 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_183 : Nodes.pack (Q.drop 183) 23500 52 2 3 0 = vQ23_183 :=
  Nodes.suffix (start := 183) (count := 4) qQ23_187 pQ23_183

private noncomputable def vQ23_179 : Nat :=
  fastBlock! Q 23500 52 2 3 179 4 vQ23_183

private theorem pQ23_179 :
    Nodes.pack ((Q.drop 179).take 4) 23500 52 2 3 vQ23_183 = vQ23_179 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_179 : Nodes.pack (Q.drop 179) 23500 52 2 3 0 = vQ23_179 :=
  Nodes.suffix (start := 179) (count := 4) qQ23_183 pQ23_179

private theorem pQ23_175 :
    Nodes.pack ((Q.drop 175).take 4) 23500 52 2 3 vQ23_179 = vQ23_175 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ23_175 : Nodes.pack (Q.drop 175) 23500 52 2 3 0 = vQ23_175 :=
  Nodes.suffix (start := 175) (count := 4) qQ23_179 pQ23_175

end Erdos699.Peaks.Eight.Ord0143.P232
