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

noncomputable def f23v246 : Nat := sevenBlock! grid021F 6251 56 2 3 246 1 0

private theorem f23q246 : Jet.Dense.pack (grid021F.drop 246) 6251 56 2 3 0 = f23v246 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f23v243 : Nat := sevenBlock! grid021F 6251 56 2 3 243 3 f23v246

private theorem f23p243 : Jet.Dense.pack ((grid021F.drop 243).take 3) 6251 56 2 3 f23v246 = f23v243 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q243 : Jet.Dense.pack (grid021F.drop 243) 6251 56 2 3 0 = f23v243 :=
  Jet.Dense.suffix (start := 243) (count := 3) f23q246 f23p243

noncomputable def f23v240 : Nat := sevenBlock! grid021F 6251 56 2 3 240 3 f23v243

private theorem f23p240 : Jet.Dense.pack ((grid021F.drop 240).take 3) 6251 56 2 3 f23v243 = f23v240 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q240 : Jet.Dense.pack (grid021F.drop 240) 6251 56 2 3 0 = f23v240 :=
  Jet.Dense.suffix (start := 240) (count := 3) f23q243 f23p240

noncomputable def f23v237 : Nat := sevenBlock! grid021F 6251 56 2 3 237 3 f23v240

private theorem f23p237 : Jet.Dense.pack ((grid021F.drop 237).take 3) 6251 56 2 3 f23v240 = f23v237 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q237 : Jet.Dense.pack (grid021F.drop 237) 6251 56 2 3 0 = f23v237 :=
  Jet.Dense.suffix (start := 237) (count := 3) f23q240 f23p237

noncomputable def f23v234 : Nat := sevenBlock! grid021F 6251 56 2 3 234 3 f23v237

private theorem f23p234 : Jet.Dense.pack ((grid021F.drop 234).take 3) 6251 56 2 3 f23v237 = f23v234 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q234 : Jet.Dense.pack (grid021F.drop 234) 6251 56 2 3 0 = f23v234 :=
  Jet.Dense.suffix (start := 234) (count := 3) f23q237 f23p234

noncomputable def f23v231 : Nat := sevenBlock! grid021F 6251 56 2 3 231 3 f23v234

private theorem f23p231 : Jet.Dense.pack ((grid021F.drop 231).take 3) 6251 56 2 3 f23v234 = f23v231 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q231 : Jet.Dense.pack (grid021F.drop 231) 6251 56 2 3 0 = f23v231 :=
  Jet.Dense.suffix (start := 231) (count := 3) f23q234 f23p231

noncomputable def f23v228 : Nat := sevenBlock! grid021F 6251 56 2 3 228 3 f23v231

private theorem f23p228 : Jet.Dense.pack ((grid021F.drop 228).take 3) 6251 56 2 3 f23v231 = f23v228 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q228 : Jet.Dense.pack (grid021F.drop 228) 6251 56 2 3 0 = f23v228 :=
  Jet.Dense.suffix (start := 228) (count := 3) f23q231 f23p228

noncomputable def f23v225 : Nat := sevenBlock! grid021F 6251 56 2 3 225 3 f23v228

private theorem f23p225 : Jet.Dense.pack ((grid021F.drop 225).take 3) 6251 56 2 3 f23v228 = f23v225 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q225 : Jet.Dense.pack (grid021F.drop 225) 6251 56 2 3 0 = f23v225 :=
  Jet.Dense.suffix (start := 225) (count := 3) f23q228 f23p225

noncomputable def f23v222 : Nat := sevenBlock! grid021F 6251 56 2 3 222 3 f23v225

private theorem f23p222 : Jet.Dense.pack ((grid021F.drop 222).take 3) 6251 56 2 3 f23v225 = f23v222 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q222 : Jet.Dense.pack (grid021F.drop 222) 6251 56 2 3 0 = f23v222 :=
  Jet.Dense.suffix (start := 222) (count := 3) f23q225 f23p222

noncomputable def f23v219 : Nat := sevenBlock! grid021F 6251 56 2 3 219 3 f23v222

private theorem f23p219 : Jet.Dense.pack ((grid021F.drop 219).take 3) 6251 56 2 3 f23v222 = f23v219 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q219 : Jet.Dense.pack (grid021F.drop 219) 6251 56 2 3 0 = f23v219 :=
  Jet.Dense.suffix (start := 219) (count := 3) f23q222 f23p219

noncomputable def f23v216 : Nat := sevenBlock! grid021F 6251 56 2 3 216 3 f23v219

private theorem f23p216 : Jet.Dense.pack ((grid021F.drop 216).take 3) 6251 56 2 3 f23v219 = f23v216 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q216 : Jet.Dense.pack (grid021F.drop 216) 6251 56 2 3 0 = f23v216 :=
  Jet.Dense.suffix (start := 216) (count := 3) f23q219 f23p216

noncomputable def f23v213 : Nat := sevenBlock! grid021F 6251 56 2 3 213 3 f23v216

private theorem f23p213 : Jet.Dense.pack ((grid021F.drop 213).take 3) 6251 56 2 3 f23v216 = f23v213 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q213 : Jet.Dense.pack (grid021F.drop 213) 6251 56 2 3 0 = f23v213 :=
  Jet.Dense.suffix (start := 213) (count := 3) f23q216 f23p213

noncomputable def f23v210 : Nat := sevenBlock! grid021F 6251 56 2 3 210 3 f23v213

private theorem f23p210 : Jet.Dense.pack ((grid021F.drop 210).take 3) 6251 56 2 3 f23v213 = f23v210 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q210 : Jet.Dense.pack (grid021F.drop 210) 6251 56 2 3 0 = f23v210 :=
  Jet.Dense.suffix (start := 210) (count := 3) f23q213 f23p210

noncomputable def f23v207 : Nat := sevenBlock! grid021F 6251 56 2 3 207 3 f23v210

private theorem f23p207 : Jet.Dense.pack ((grid021F.drop 207).take 3) 6251 56 2 3 f23v210 = f23v207 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q207 : Jet.Dense.pack (grid021F.drop 207) 6251 56 2 3 0 = f23v207 :=
  Jet.Dense.suffix (start := 207) (count := 3) f23q210 f23p207

noncomputable def f23v204 : Nat := sevenBlock! grid021F 6251 56 2 3 204 3 f23v207

private theorem f23p204 : Jet.Dense.pack ((grid021F.drop 204).take 3) 6251 56 2 3 f23v207 = f23v204 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q204 : Jet.Dense.pack (grid021F.drop 204) 6251 56 2 3 0 = f23v204 :=
  Jet.Dense.suffix (start := 204) (count := 3) f23q207 f23p204

noncomputable def f23v201 : Nat := sevenBlock! grid021F 6251 56 2 3 201 3 f23v204

private theorem f23p201 : Jet.Dense.pack ((grid021F.drop 201).take 3) 6251 56 2 3 f23v204 = f23v201 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q201 : Jet.Dense.pack (grid021F.drop 201) 6251 56 2 3 0 = f23v201 :=
  Jet.Dense.suffix (start := 201) (count := 3) f23q204 f23p201

noncomputable def f23v198 : Nat := sevenBlock! grid021F 6251 56 2 3 198 3 f23v201

private theorem f23p198 : Jet.Dense.pack ((grid021F.drop 198).take 3) 6251 56 2 3 f23v201 = f23v198 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q198 : Jet.Dense.pack (grid021F.drop 198) 6251 56 2 3 0 = f23v198 :=
  Jet.Dense.suffix (start := 198) (count := 3) f23q201 f23p198

noncomputable def f23v195 : Nat := sevenBlock! grid021F 6251 56 2 3 195 3 f23v198

private theorem f23p195 : Jet.Dense.pack ((grid021F.drop 195).take 3) 6251 56 2 3 f23v198 = f23v195 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q195 : Jet.Dense.pack (grid021F.drop 195) 6251 56 2 3 0 = f23v195 :=
  Jet.Dense.suffix (start := 195) (count := 3) f23q198 f23p195

noncomputable def f23v192 : Nat := sevenBlock! grid021F 6251 56 2 3 192 3 f23v195

private theorem f23p192 : Jet.Dense.pack ((grid021F.drop 192).take 3) 6251 56 2 3 f23v195 = f23v192 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q192 : Jet.Dense.pack (grid021F.drop 192) 6251 56 2 3 0 = f23v192 :=
  Jet.Dense.suffix (start := 192) (count := 3) f23q195 f23p192

noncomputable def f23v189 : Nat := sevenBlock! grid021F 6251 56 2 3 189 3 f23v192

private theorem f23p189 : Jet.Dense.pack ((grid021F.drop 189).take 3) 6251 56 2 3 f23v192 = f23v189 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q189 : Jet.Dense.pack (grid021F.drop 189) 6251 56 2 3 0 = f23v189 :=
  Jet.Dense.suffix (start := 189) (count := 3) f23q192 f23p189

noncomputable def f23v186 : Nat := sevenBlock! grid021F 6251 56 2 3 186 3 f23v189

private theorem f23p186 : Jet.Dense.pack ((grid021F.drop 186).take 3) 6251 56 2 3 f23v189 = f23v186 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q186 : Jet.Dense.pack (grid021F.drop 186) 6251 56 2 3 0 = f23v186 :=
  Jet.Dense.suffix (start := 186) (count := 3) f23q189 f23p186

noncomputable def f23v183 : Nat := sevenBlock! grid021F 6251 56 2 3 183 3 f23v186

private theorem f23p183 : Jet.Dense.pack ((grid021F.drop 183).take 3) 6251 56 2 3 f23v186 = f23v183 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q183 : Jet.Dense.pack (grid021F.drop 183) 6251 56 2 3 0 = f23v183 :=
  Jet.Dense.suffix (start := 183) (count := 3) f23q186 f23p183

noncomputable def f23v180 : Nat := sevenBlock! grid021F 6251 56 2 3 180 3 f23v183

private theorem f23p180 : Jet.Dense.pack ((grid021F.drop 180).take 3) 6251 56 2 3 f23v183 = f23v180 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q180 : Jet.Dense.pack (grid021F.drop 180) 6251 56 2 3 0 = f23v180 :=
  Jet.Dense.suffix (start := 180) (count := 3) f23q183 f23p180

noncomputable def f23v177 : Nat := sevenBlock! grid021F 6251 56 2 3 177 3 f23v180

private theorem f23p177 : Jet.Dense.pack ((grid021F.drop 177).take 3) 6251 56 2 3 f23v180 = f23v177 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q177 : Jet.Dense.pack (grid021F.drop 177) 6251 56 2 3 0 = f23v177 :=
  Jet.Dense.suffix (start := 177) (count := 3) f23q180 f23p177

noncomputable def f23v174 : Nat := sevenBlock! grid021F 6251 56 2 3 174 3 f23v177

private theorem f23p174 : Jet.Dense.pack ((grid021F.drop 174).take 3) 6251 56 2 3 f23v177 = f23v174 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q174 : Jet.Dense.pack (grid021F.drop 174) 6251 56 2 3 0 = f23v174 :=
  Jet.Dense.suffix (start := 174) (count := 3) f23q177 f23p174

noncomputable def f23v171 : Nat := sevenBlock! grid021F 6251 56 2 3 171 3 f23v174

private theorem f23p171 : Jet.Dense.pack ((grid021F.drop 171).take 3) 6251 56 2 3 f23v174 = f23v171 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q171 : Jet.Dense.pack (grid021F.drop 171) 6251 56 2 3 0 = f23v171 :=
  Jet.Dense.suffix (start := 171) (count := 3) f23q174 f23p171

noncomputable def f23v168 : Nat := sevenBlock! grid021F 6251 56 2 3 168 3 f23v171

private theorem f23p168 : Jet.Dense.pack ((grid021F.drop 168).take 3) 6251 56 2 3 f23v171 = f23v168 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q168 : Jet.Dense.pack (grid021F.drop 168) 6251 56 2 3 0 = f23v168 :=
  Jet.Dense.suffix (start := 168) (count := 3) f23q171 f23p168

noncomputable def f23v165 : Nat := sevenBlock! grid021F 6251 56 2 3 165 3 f23v168

private theorem f23p165 : Jet.Dense.pack ((grid021F.drop 165).take 3) 6251 56 2 3 f23v168 = f23v165 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f23q165 : Jet.Dense.pack (grid021F.drop 165) 6251 56 2 3 0 = f23v165 :=
  Jet.Dense.suffix (start := 165) (count := 3) f23q168 f23p165

end Erdos699.Seven
