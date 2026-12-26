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

noncomputable def f24v246 : Nat := sevenBlock! grid021F 6251 61 2 4 246 1 0

private theorem f24q246 : Jet.Dense.pack (grid021F.drop 246) 6251 61 2 4 0 = f24v246 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f24v243 : Nat := sevenBlock! grid021F 6251 61 2 4 243 3 f24v246

private theorem f24p243 : Jet.Dense.pack ((grid021F.drop 243).take 3) 6251 61 2 4 f24v246 = f24v243 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q243 : Jet.Dense.pack (grid021F.drop 243) 6251 61 2 4 0 = f24v243 :=
  Jet.Dense.suffix (start := 243) (count := 3) f24q246 f24p243

noncomputable def f24v240 : Nat := sevenBlock! grid021F 6251 61 2 4 240 3 f24v243

private theorem f24p240 : Jet.Dense.pack ((grid021F.drop 240).take 3) 6251 61 2 4 f24v243 = f24v240 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q240 : Jet.Dense.pack (grid021F.drop 240) 6251 61 2 4 0 = f24v240 :=
  Jet.Dense.suffix (start := 240) (count := 3) f24q243 f24p240

noncomputable def f24v237 : Nat := sevenBlock! grid021F 6251 61 2 4 237 3 f24v240

private theorem f24p237 : Jet.Dense.pack ((grid021F.drop 237).take 3) 6251 61 2 4 f24v240 = f24v237 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q237 : Jet.Dense.pack (grid021F.drop 237) 6251 61 2 4 0 = f24v237 :=
  Jet.Dense.suffix (start := 237) (count := 3) f24q240 f24p237

noncomputable def f24v234 : Nat := sevenBlock! grid021F 6251 61 2 4 234 3 f24v237

private theorem f24p234 : Jet.Dense.pack ((grid021F.drop 234).take 3) 6251 61 2 4 f24v237 = f24v234 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q234 : Jet.Dense.pack (grid021F.drop 234) 6251 61 2 4 0 = f24v234 :=
  Jet.Dense.suffix (start := 234) (count := 3) f24q237 f24p234

noncomputable def f24v231 : Nat := sevenBlock! grid021F 6251 61 2 4 231 3 f24v234

private theorem f24p231 : Jet.Dense.pack ((grid021F.drop 231).take 3) 6251 61 2 4 f24v234 = f24v231 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q231 : Jet.Dense.pack (grid021F.drop 231) 6251 61 2 4 0 = f24v231 :=
  Jet.Dense.suffix (start := 231) (count := 3) f24q234 f24p231

noncomputable def f24v228 : Nat := sevenBlock! grid021F 6251 61 2 4 228 3 f24v231

private theorem f24p228 : Jet.Dense.pack ((grid021F.drop 228).take 3) 6251 61 2 4 f24v231 = f24v228 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q228 : Jet.Dense.pack (grid021F.drop 228) 6251 61 2 4 0 = f24v228 :=
  Jet.Dense.suffix (start := 228) (count := 3) f24q231 f24p228

noncomputable def f24v225 : Nat := sevenBlock! grid021F 6251 61 2 4 225 3 f24v228

private theorem f24p225 : Jet.Dense.pack ((grid021F.drop 225).take 3) 6251 61 2 4 f24v228 = f24v225 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q225 : Jet.Dense.pack (grid021F.drop 225) 6251 61 2 4 0 = f24v225 :=
  Jet.Dense.suffix (start := 225) (count := 3) f24q228 f24p225

noncomputable def f24v222 : Nat := sevenBlock! grid021F 6251 61 2 4 222 3 f24v225

private theorem f24p222 : Jet.Dense.pack ((grid021F.drop 222).take 3) 6251 61 2 4 f24v225 = f24v222 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q222 : Jet.Dense.pack (grid021F.drop 222) 6251 61 2 4 0 = f24v222 :=
  Jet.Dense.suffix (start := 222) (count := 3) f24q225 f24p222

noncomputable def f24v219 : Nat := sevenBlock! grid021F 6251 61 2 4 219 3 f24v222

private theorem f24p219 : Jet.Dense.pack ((grid021F.drop 219).take 3) 6251 61 2 4 f24v222 = f24v219 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q219 : Jet.Dense.pack (grid021F.drop 219) 6251 61 2 4 0 = f24v219 :=
  Jet.Dense.suffix (start := 219) (count := 3) f24q222 f24p219

noncomputable def f24v216 : Nat := sevenBlock! grid021F 6251 61 2 4 216 3 f24v219

private theorem f24p216 : Jet.Dense.pack ((grid021F.drop 216).take 3) 6251 61 2 4 f24v219 = f24v216 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q216 : Jet.Dense.pack (grid021F.drop 216) 6251 61 2 4 0 = f24v216 :=
  Jet.Dense.suffix (start := 216) (count := 3) f24q219 f24p216

noncomputable def f24v213 : Nat := sevenBlock! grid021F 6251 61 2 4 213 3 f24v216

private theorem f24p213 : Jet.Dense.pack ((grid021F.drop 213).take 3) 6251 61 2 4 f24v216 = f24v213 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q213 : Jet.Dense.pack (grid021F.drop 213) 6251 61 2 4 0 = f24v213 :=
  Jet.Dense.suffix (start := 213) (count := 3) f24q216 f24p213

noncomputable def f24v210 : Nat := sevenBlock! grid021F 6251 61 2 4 210 3 f24v213

private theorem f24p210 : Jet.Dense.pack ((grid021F.drop 210).take 3) 6251 61 2 4 f24v213 = f24v210 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q210 : Jet.Dense.pack (grid021F.drop 210) 6251 61 2 4 0 = f24v210 :=
  Jet.Dense.suffix (start := 210) (count := 3) f24q213 f24p210

noncomputable def f24v207 : Nat := sevenBlock! grid021F 6251 61 2 4 207 3 f24v210

private theorem f24p207 : Jet.Dense.pack ((grid021F.drop 207).take 3) 6251 61 2 4 f24v210 = f24v207 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q207 : Jet.Dense.pack (grid021F.drop 207) 6251 61 2 4 0 = f24v207 :=
  Jet.Dense.suffix (start := 207) (count := 3) f24q210 f24p207

noncomputable def f24v204 : Nat := sevenBlock! grid021F 6251 61 2 4 204 3 f24v207

private theorem f24p204 : Jet.Dense.pack ((grid021F.drop 204).take 3) 6251 61 2 4 f24v207 = f24v204 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q204 : Jet.Dense.pack (grid021F.drop 204) 6251 61 2 4 0 = f24v204 :=
  Jet.Dense.suffix (start := 204) (count := 3) f24q207 f24p204

noncomputable def f24v201 : Nat := sevenBlock! grid021F 6251 61 2 4 201 3 f24v204

private theorem f24p201 : Jet.Dense.pack ((grid021F.drop 201).take 3) 6251 61 2 4 f24v204 = f24v201 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q201 : Jet.Dense.pack (grid021F.drop 201) 6251 61 2 4 0 = f24v201 :=
  Jet.Dense.suffix (start := 201) (count := 3) f24q204 f24p201

noncomputable def f24v198 : Nat := sevenBlock! grid021F 6251 61 2 4 198 3 f24v201

private theorem f24p198 : Jet.Dense.pack ((grid021F.drop 198).take 3) 6251 61 2 4 f24v201 = f24v198 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q198 : Jet.Dense.pack (grid021F.drop 198) 6251 61 2 4 0 = f24v198 :=
  Jet.Dense.suffix (start := 198) (count := 3) f24q201 f24p198

noncomputable def f24v195 : Nat := sevenBlock! grid021F 6251 61 2 4 195 3 f24v198

private theorem f24p195 : Jet.Dense.pack ((grid021F.drop 195).take 3) 6251 61 2 4 f24v198 = f24v195 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q195 : Jet.Dense.pack (grid021F.drop 195) 6251 61 2 4 0 = f24v195 :=
  Jet.Dense.suffix (start := 195) (count := 3) f24q198 f24p195

noncomputable def f24v192 : Nat := sevenBlock! grid021F 6251 61 2 4 192 3 f24v195

private theorem f24p192 : Jet.Dense.pack ((grid021F.drop 192).take 3) 6251 61 2 4 f24v195 = f24v192 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q192 : Jet.Dense.pack (grid021F.drop 192) 6251 61 2 4 0 = f24v192 :=
  Jet.Dense.suffix (start := 192) (count := 3) f24q195 f24p192

noncomputable def f24v189 : Nat := sevenBlock! grid021F 6251 61 2 4 189 3 f24v192

private theorem f24p189 : Jet.Dense.pack ((grid021F.drop 189).take 3) 6251 61 2 4 f24v192 = f24v189 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q189 : Jet.Dense.pack (grid021F.drop 189) 6251 61 2 4 0 = f24v189 :=
  Jet.Dense.suffix (start := 189) (count := 3) f24q192 f24p189

noncomputable def f24v186 : Nat := sevenBlock! grid021F 6251 61 2 4 186 3 f24v189

private theorem f24p186 : Jet.Dense.pack ((grid021F.drop 186).take 3) 6251 61 2 4 f24v189 = f24v186 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q186 : Jet.Dense.pack (grid021F.drop 186) 6251 61 2 4 0 = f24v186 :=
  Jet.Dense.suffix (start := 186) (count := 3) f24q189 f24p186

noncomputable def f24v183 : Nat := sevenBlock! grid021F 6251 61 2 4 183 3 f24v186

private theorem f24p183 : Jet.Dense.pack ((grid021F.drop 183).take 3) 6251 61 2 4 f24v186 = f24v183 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q183 : Jet.Dense.pack (grid021F.drop 183) 6251 61 2 4 0 = f24v183 :=
  Jet.Dense.suffix (start := 183) (count := 3) f24q186 f24p183

noncomputable def f24v180 : Nat := sevenBlock! grid021F 6251 61 2 4 180 3 f24v183

private theorem f24p180 : Jet.Dense.pack ((grid021F.drop 180).take 3) 6251 61 2 4 f24v183 = f24v180 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q180 : Jet.Dense.pack (grid021F.drop 180) 6251 61 2 4 0 = f24v180 :=
  Jet.Dense.suffix (start := 180) (count := 3) f24q183 f24p180

noncomputable def f24v177 : Nat := sevenBlock! grid021F 6251 61 2 4 177 3 f24v180

private theorem f24p177 : Jet.Dense.pack ((grid021F.drop 177).take 3) 6251 61 2 4 f24v180 = f24v177 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q177 : Jet.Dense.pack (grid021F.drop 177) 6251 61 2 4 0 = f24v177 :=
  Jet.Dense.suffix (start := 177) (count := 3) f24q180 f24p177

noncomputable def f24v174 : Nat := sevenBlock! grid021F 6251 61 2 4 174 3 f24v177

private theorem f24p174 : Jet.Dense.pack ((grid021F.drop 174).take 3) 6251 61 2 4 f24v177 = f24v174 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q174 : Jet.Dense.pack (grid021F.drop 174) 6251 61 2 4 0 = f24v174 :=
  Jet.Dense.suffix (start := 174) (count := 3) f24q177 f24p174

noncomputable def f24v171 : Nat := sevenBlock! grid021F 6251 61 2 4 171 3 f24v174

private theorem f24p171 : Jet.Dense.pack ((grid021F.drop 171).take 3) 6251 61 2 4 f24v174 = f24v171 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q171 : Jet.Dense.pack (grid021F.drop 171) 6251 61 2 4 0 = f24v171 :=
  Jet.Dense.suffix (start := 171) (count := 3) f24q174 f24p171

noncomputable def f24v168 : Nat := sevenBlock! grid021F 6251 61 2 4 168 3 f24v171

private theorem f24p168 : Jet.Dense.pack ((grid021F.drop 168).take 3) 6251 61 2 4 f24v171 = f24v168 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q168 : Jet.Dense.pack (grid021F.drop 168) 6251 61 2 4 0 = f24v168 :=
  Jet.Dense.suffix (start := 168) (count := 3) f24q171 f24p168

noncomputable def f24v165 : Nat := sevenBlock! grid021F 6251 61 2 4 165 3 f24v168

private theorem f24p165 : Jet.Dense.pack ((grid021F.drop 165).take 3) 6251 61 2 4 f24v168 = f24v165 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f24q165 : Jet.Dense.pack (grid021F.drop 165) 6251 61 2 4 0 = f24v165 :=
  Jet.Dense.suffix (start := 165) (count := 3) f24q168 f24p165

end Erdos699.Seven
