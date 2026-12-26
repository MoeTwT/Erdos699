module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f32v246 : Nat := sevenBlock! grid021F 6251 56 3 2 246 1 0

private theorem f32q246 : Jet.Dense.pack (grid021F.drop 246) 6251 56 3 2 0 = f32v246 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f32v243 : Nat := sevenBlock! grid021F 6251 56 3 2 243 3 f32v246

private theorem f32p243 : Jet.Dense.pack ((grid021F.drop 243).take 3) 6251 56 3 2 f32v246 = f32v243 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q243 : Jet.Dense.pack (grid021F.drop 243) 6251 56 3 2 0 = f32v243 :=
  Jet.Dense.suffix (start := 243) (count := 3) f32q246 f32p243

noncomputable def f32v240 : Nat := sevenBlock! grid021F 6251 56 3 2 240 3 f32v243

private theorem f32p240 : Jet.Dense.pack ((grid021F.drop 240).take 3) 6251 56 3 2 f32v243 = f32v240 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q240 : Jet.Dense.pack (grid021F.drop 240) 6251 56 3 2 0 = f32v240 :=
  Jet.Dense.suffix (start := 240) (count := 3) f32q243 f32p240

noncomputable def f32v237 : Nat := sevenBlock! grid021F 6251 56 3 2 237 3 f32v240

private theorem f32p237 : Jet.Dense.pack ((grid021F.drop 237).take 3) 6251 56 3 2 f32v240 = f32v237 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q237 : Jet.Dense.pack (grid021F.drop 237) 6251 56 3 2 0 = f32v237 :=
  Jet.Dense.suffix (start := 237) (count := 3) f32q240 f32p237

noncomputable def f32v234 : Nat := sevenBlock! grid021F 6251 56 3 2 234 3 f32v237

private theorem f32p234 : Jet.Dense.pack ((grid021F.drop 234).take 3) 6251 56 3 2 f32v237 = f32v234 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q234 : Jet.Dense.pack (grid021F.drop 234) 6251 56 3 2 0 = f32v234 :=
  Jet.Dense.suffix (start := 234) (count := 3) f32q237 f32p234

noncomputable def f32v231 : Nat := sevenBlock! grid021F 6251 56 3 2 231 3 f32v234

private theorem f32p231 : Jet.Dense.pack ((grid021F.drop 231).take 3) 6251 56 3 2 f32v234 = f32v231 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q231 : Jet.Dense.pack (grid021F.drop 231) 6251 56 3 2 0 = f32v231 :=
  Jet.Dense.suffix (start := 231) (count := 3) f32q234 f32p231

noncomputable def f32v228 : Nat := sevenBlock! grid021F 6251 56 3 2 228 3 f32v231

private theorem f32p228 : Jet.Dense.pack ((grid021F.drop 228).take 3) 6251 56 3 2 f32v231 = f32v228 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q228 : Jet.Dense.pack (grid021F.drop 228) 6251 56 3 2 0 = f32v228 :=
  Jet.Dense.suffix (start := 228) (count := 3) f32q231 f32p228

noncomputable def f32v225 : Nat := sevenBlock! grid021F 6251 56 3 2 225 3 f32v228

private theorem f32p225 : Jet.Dense.pack ((grid021F.drop 225).take 3) 6251 56 3 2 f32v228 = f32v225 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q225 : Jet.Dense.pack (grid021F.drop 225) 6251 56 3 2 0 = f32v225 :=
  Jet.Dense.suffix (start := 225) (count := 3) f32q228 f32p225

noncomputable def f32v222 : Nat := sevenBlock! grid021F 6251 56 3 2 222 3 f32v225

private theorem f32p222 : Jet.Dense.pack ((grid021F.drop 222).take 3) 6251 56 3 2 f32v225 = f32v222 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q222 : Jet.Dense.pack (grid021F.drop 222) 6251 56 3 2 0 = f32v222 :=
  Jet.Dense.suffix (start := 222) (count := 3) f32q225 f32p222

noncomputable def f32v219 : Nat := sevenBlock! grid021F 6251 56 3 2 219 3 f32v222

private theorem f32p219 : Jet.Dense.pack ((grid021F.drop 219).take 3) 6251 56 3 2 f32v222 = f32v219 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q219 : Jet.Dense.pack (grid021F.drop 219) 6251 56 3 2 0 = f32v219 :=
  Jet.Dense.suffix (start := 219) (count := 3) f32q222 f32p219

noncomputable def f32v216 : Nat := sevenBlock! grid021F 6251 56 3 2 216 3 f32v219

private theorem f32p216 : Jet.Dense.pack ((grid021F.drop 216).take 3) 6251 56 3 2 f32v219 = f32v216 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q216 : Jet.Dense.pack (grid021F.drop 216) 6251 56 3 2 0 = f32v216 :=
  Jet.Dense.suffix (start := 216) (count := 3) f32q219 f32p216

noncomputable def f32v213 : Nat := sevenBlock! grid021F 6251 56 3 2 213 3 f32v216

private theorem f32p213 : Jet.Dense.pack ((grid021F.drop 213).take 3) 6251 56 3 2 f32v216 = f32v213 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q213 : Jet.Dense.pack (grid021F.drop 213) 6251 56 3 2 0 = f32v213 :=
  Jet.Dense.suffix (start := 213) (count := 3) f32q216 f32p213

noncomputable def f32v210 : Nat := sevenBlock! grid021F 6251 56 3 2 210 3 f32v213

private theorem f32p210 : Jet.Dense.pack ((grid021F.drop 210).take 3) 6251 56 3 2 f32v213 = f32v210 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q210 : Jet.Dense.pack (grid021F.drop 210) 6251 56 3 2 0 = f32v210 :=
  Jet.Dense.suffix (start := 210) (count := 3) f32q213 f32p210

noncomputable def f32v207 : Nat := sevenBlock! grid021F 6251 56 3 2 207 3 f32v210

private theorem f32p207 : Jet.Dense.pack ((grid021F.drop 207).take 3) 6251 56 3 2 f32v210 = f32v207 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q207 : Jet.Dense.pack (grid021F.drop 207) 6251 56 3 2 0 = f32v207 :=
  Jet.Dense.suffix (start := 207) (count := 3) f32q210 f32p207

noncomputable def f32v204 : Nat := sevenBlock! grid021F 6251 56 3 2 204 3 f32v207

private theorem f32p204 : Jet.Dense.pack ((grid021F.drop 204).take 3) 6251 56 3 2 f32v207 = f32v204 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q204 : Jet.Dense.pack (grid021F.drop 204) 6251 56 3 2 0 = f32v204 :=
  Jet.Dense.suffix (start := 204) (count := 3) f32q207 f32p204

noncomputable def f32v201 : Nat := sevenBlock! grid021F 6251 56 3 2 201 3 f32v204

private theorem f32p201 : Jet.Dense.pack ((grid021F.drop 201).take 3) 6251 56 3 2 f32v204 = f32v201 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q201 : Jet.Dense.pack (grid021F.drop 201) 6251 56 3 2 0 = f32v201 :=
  Jet.Dense.suffix (start := 201) (count := 3) f32q204 f32p201

noncomputable def f32v198 : Nat := sevenBlock! grid021F 6251 56 3 2 198 3 f32v201

private theorem f32p198 : Jet.Dense.pack ((grid021F.drop 198).take 3) 6251 56 3 2 f32v201 = f32v198 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q198 : Jet.Dense.pack (grid021F.drop 198) 6251 56 3 2 0 = f32v198 :=
  Jet.Dense.suffix (start := 198) (count := 3) f32q201 f32p198

noncomputable def f32v195 : Nat := sevenBlock! grid021F 6251 56 3 2 195 3 f32v198

private theorem f32p195 : Jet.Dense.pack ((grid021F.drop 195).take 3) 6251 56 3 2 f32v198 = f32v195 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q195 : Jet.Dense.pack (grid021F.drop 195) 6251 56 3 2 0 = f32v195 :=
  Jet.Dense.suffix (start := 195) (count := 3) f32q198 f32p195

noncomputable def f32v192 : Nat := sevenBlock! grid021F 6251 56 3 2 192 3 f32v195

private theorem f32p192 : Jet.Dense.pack ((grid021F.drop 192).take 3) 6251 56 3 2 f32v195 = f32v192 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q192 : Jet.Dense.pack (grid021F.drop 192) 6251 56 3 2 0 = f32v192 :=
  Jet.Dense.suffix (start := 192) (count := 3) f32q195 f32p192

noncomputable def f32v189 : Nat := sevenBlock! grid021F 6251 56 3 2 189 3 f32v192

private theorem f32p189 : Jet.Dense.pack ((grid021F.drop 189).take 3) 6251 56 3 2 f32v192 = f32v189 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q189 : Jet.Dense.pack (grid021F.drop 189) 6251 56 3 2 0 = f32v189 :=
  Jet.Dense.suffix (start := 189) (count := 3) f32q192 f32p189

noncomputable def f32v186 : Nat := sevenBlock! grid021F 6251 56 3 2 186 3 f32v189

private theorem f32p186 : Jet.Dense.pack ((grid021F.drop 186).take 3) 6251 56 3 2 f32v189 = f32v186 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q186 : Jet.Dense.pack (grid021F.drop 186) 6251 56 3 2 0 = f32v186 :=
  Jet.Dense.suffix (start := 186) (count := 3) f32q189 f32p186

noncomputable def f32v183 : Nat := sevenBlock! grid021F 6251 56 3 2 183 3 f32v186

private theorem f32p183 : Jet.Dense.pack ((grid021F.drop 183).take 3) 6251 56 3 2 f32v186 = f32v183 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q183 : Jet.Dense.pack (grid021F.drop 183) 6251 56 3 2 0 = f32v183 :=
  Jet.Dense.suffix (start := 183) (count := 3) f32q186 f32p183

noncomputable def f32v180 : Nat := sevenBlock! grid021F 6251 56 3 2 180 3 f32v183

private theorem f32p180 : Jet.Dense.pack ((grid021F.drop 180).take 3) 6251 56 3 2 f32v183 = f32v180 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q180 : Jet.Dense.pack (grid021F.drop 180) 6251 56 3 2 0 = f32v180 :=
  Jet.Dense.suffix (start := 180) (count := 3) f32q183 f32p180

noncomputable def f32v177 : Nat := sevenBlock! grid021F 6251 56 3 2 177 3 f32v180

private theorem f32p177 : Jet.Dense.pack ((grid021F.drop 177).take 3) 6251 56 3 2 f32v180 = f32v177 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q177 : Jet.Dense.pack (grid021F.drop 177) 6251 56 3 2 0 = f32v177 :=
  Jet.Dense.suffix (start := 177) (count := 3) f32q180 f32p177

noncomputable def f32v174 : Nat := sevenBlock! grid021F 6251 56 3 2 174 3 f32v177

private theorem f32p174 : Jet.Dense.pack ((grid021F.drop 174).take 3) 6251 56 3 2 f32v177 = f32v174 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q174 : Jet.Dense.pack (grid021F.drop 174) 6251 56 3 2 0 = f32v174 :=
  Jet.Dense.suffix (start := 174) (count := 3) f32q177 f32p174

noncomputable def f32v171 : Nat := sevenBlock! grid021F 6251 56 3 2 171 3 f32v174

private theorem f32p171 : Jet.Dense.pack ((grid021F.drop 171).take 3) 6251 56 3 2 f32v174 = f32v171 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q171 : Jet.Dense.pack (grid021F.drop 171) 6251 56 3 2 0 = f32v171 :=
  Jet.Dense.suffix (start := 171) (count := 3) f32q174 f32p171

noncomputable def f32v168 : Nat := sevenBlock! grid021F 6251 56 3 2 168 3 f32v171

private theorem f32p168 : Jet.Dense.pack ((grid021F.drop 168).take 3) 6251 56 3 2 f32v171 = f32v168 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q168 : Jet.Dense.pack (grid021F.drop 168) 6251 56 3 2 0 = f32v168 :=
  Jet.Dense.suffix (start := 168) (count := 3) f32q171 f32p168

noncomputable def f32v165 : Nat := sevenBlock! grid021F 6251 56 3 2 165 3 f32v168

private theorem f32p165 : Jet.Dense.pack ((grid021F.drop 165).take 3) 6251 56 3 2 f32v168 = f32v165 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f32q165 : Jet.Dense.pack (grid021F.drop 165) 6251 56 3 2 0 = f32v165 :=
  Jet.Dense.suffix (start := 165) (count := 3) f32q168 f32p165

end Erdos699.Seven
