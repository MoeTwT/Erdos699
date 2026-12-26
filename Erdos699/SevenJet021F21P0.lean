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

noncomputable def f21v246 : Nat := sevenBlock! grid021F 6251 57 2 1 246 1 0

private theorem f21q246 : Jet.Dense.pack (grid021F.drop 246) 6251 57 2 1 0 = f21v246 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f21v243 : Nat := sevenBlock! grid021F 6251 57 2 1 243 3 f21v246

private theorem f21p243 : Jet.Dense.pack ((grid021F.drop 243).take 3) 6251 57 2 1 f21v246 = f21v243 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q243 : Jet.Dense.pack (grid021F.drop 243) 6251 57 2 1 0 = f21v243 :=
  Jet.Dense.suffix (start := 243) (count := 3) f21q246 f21p243

noncomputable def f21v240 : Nat := sevenBlock! grid021F 6251 57 2 1 240 3 f21v243

private theorem f21p240 : Jet.Dense.pack ((grid021F.drop 240).take 3) 6251 57 2 1 f21v243 = f21v240 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q240 : Jet.Dense.pack (grid021F.drop 240) 6251 57 2 1 0 = f21v240 :=
  Jet.Dense.suffix (start := 240) (count := 3) f21q243 f21p240

noncomputable def f21v237 : Nat := sevenBlock! grid021F 6251 57 2 1 237 3 f21v240

private theorem f21p237 : Jet.Dense.pack ((grid021F.drop 237).take 3) 6251 57 2 1 f21v240 = f21v237 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q237 : Jet.Dense.pack (grid021F.drop 237) 6251 57 2 1 0 = f21v237 :=
  Jet.Dense.suffix (start := 237) (count := 3) f21q240 f21p237

noncomputable def f21v234 : Nat := sevenBlock! grid021F 6251 57 2 1 234 3 f21v237

private theorem f21p234 : Jet.Dense.pack ((grid021F.drop 234).take 3) 6251 57 2 1 f21v237 = f21v234 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q234 : Jet.Dense.pack (grid021F.drop 234) 6251 57 2 1 0 = f21v234 :=
  Jet.Dense.suffix (start := 234) (count := 3) f21q237 f21p234

noncomputable def f21v231 : Nat := sevenBlock! grid021F 6251 57 2 1 231 3 f21v234

private theorem f21p231 : Jet.Dense.pack ((grid021F.drop 231).take 3) 6251 57 2 1 f21v234 = f21v231 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q231 : Jet.Dense.pack (grid021F.drop 231) 6251 57 2 1 0 = f21v231 :=
  Jet.Dense.suffix (start := 231) (count := 3) f21q234 f21p231

noncomputable def f21v228 : Nat := sevenBlock! grid021F 6251 57 2 1 228 3 f21v231

private theorem f21p228 : Jet.Dense.pack ((grid021F.drop 228).take 3) 6251 57 2 1 f21v231 = f21v228 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q228 : Jet.Dense.pack (grid021F.drop 228) 6251 57 2 1 0 = f21v228 :=
  Jet.Dense.suffix (start := 228) (count := 3) f21q231 f21p228

noncomputable def f21v225 : Nat := sevenBlock! grid021F 6251 57 2 1 225 3 f21v228

private theorem f21p225 : Jet.Dense.pack ((grid021F.drop 225).take 3) 6251 57 2 1 f21v228 = f21v225 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q225 : Jet.Dense.pack (grid021F.drop 225) 6251 57 2 1 0 = f21v225 :=
  Jet.Dense.suffix (start := 225) (count := 3) f21q228 f21p225

noncomputable def f21v222 : Nat := sevenBlock! grid021F 6251 57 2 1 222 3 f21v225

private theorem f21p222 : Jet.Dense.pack ((grid021F.drop 222).take 3) 6251 57 2 1 f21v225 = f21v222 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q222 : Jet.Dense.pack (grid021F.drop 222) 6251 57 2 1 0 = f21v222 :=
  Jet.Dense.suffix (start := 222) (count := 3) f21q225 f21p222

noncomputable def f21v219 : Nat := sevenBlock! grid021F 6251 57 2 1 219 3 f21v222

private theorem f21p219 : Jet.Dense.pack ((grid021F.drop 219).take 3) 6251 57 2 1 f21v222 = f21v219 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q219 : Jet.Dense.pack (grid021F.drop 219) 6251 57 2 1 0 = f21v219 :=
  Jet.Dense.suffix (start := 219) (count := 3) f21q222 f21p219

noncomputable def f21v216 : Nat := sevenBlock! grid021F 6251 57 2 1 216 3 f21v219

private theorem f21p216 : Jet.Dense.pack ((grid021F.drop 216).take 3) 6251 57 2 1 f21v219 = f21v216 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q216 : Jet.Dense.pack (grid021F.drop 216) 6251 57 2 1 0 = f21v216 :=
  Jet.Dense.suffix (start := 216) (count := 3) f21q219 f21p216

noncomputable def f21v213 : Nat := sevenBlock! grid021F 6251 57 2 1 213 3 f21v216

private theorem f21p213 : Jet.Dense.pack ((grid021F.drop 213).take 3) 6251 57 2 1 f21v216 = f21v213 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q213 : Jet.Dense.pack (grid021F.drop 213) 6251 57 2 1 0 = f21v213 :=
  Jet.Dense.suffix (start := 213) (count := 3) f21q216 f21p213

noncomputable def f21v210 : Nat := sevenBlock! grid021F 6251 57 2 1 210 3 f21v213

private theorem f21p210 : Jet.Dense.pack ((grid021F.drop 210).take 3) 6251 57 2 1 f21v213 = f21v210 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q210 : Jet.Dense.pack (grid021F.drop 210) 6251 57 2 1 0 = f21v210 :=
  Jet.Dense.suffix (start := 210) (count := 3) f21q213 f21p210

noncomputable def f21v207 : Nat := sevenBlock! grid021F 6251 57 2 1 207 3 f21v210

private theorem f21p207 : Jet.Dense.pack ((grid021F.drop 207).take 3) 6251 57 2 1 f21v210 = f21v207 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q207 : Jet.Dense.pack (grid021F.drop 207) 6251 57 2 1 0 = f21v207 :=
  Jet.Dense.suffix (start := 207) (count := 3) f21q210 f21p207

noncomputable def f21v204 : Nat := sevenBlock! grid021F 6251 57 2 1 204 3 f21v207

private theorem f21p204 : Jet.Dense.pack ((grid021F.drop 204).take 3) 6251 57 2 1 f21v207 = f21v204 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q204 : Jet.Dense.pack (grid021F.drop 204) 6251 57 2 1 0 = f21v204 :=
  Jet.Dense.suffix (start := 204) (count := 3) f21q207 f21p204

noncomputable def f21v201 : Nat := sevenBlock! grid021F 6251 57 2 1 201 3 f21v204

private theorem f21p201 : Jet.Dense.pack ((grid021F.drop 201).take 3) 6251 57 2 1 f21v204 = f21v201 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q201 : Jet.Dense.pack (grid021F.drop 201) 6251 57 2 1 0 = f21v201 :=
  Jet.Dense.suffix (start := 201) (count := 3) f21q204 f21p201

noncomputable def f21v198 : Nat := sevenBlock! grid021F 6251 57 2 1 198 3 f21v201

private theorem f21p198 : Jet.Dense.pack ((grid021F.drop 198).take 3) 6251 57 2 1 f21v201 = f21v198 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q198 : Jet.Dense.pack (grid021F.drop 198) 6251 57 2 1 0 = f21v198 :=
  Jet.Dense.suffix (start := 198) (count := 3) f21q201 f21p198

noncomputable def f21v195 : Nat := sevenBlock! grid021F 6251 57 2 1 195 3 f21v198

private theorem f21p195 : Jet.Dense.pack ((grid021F.drop 195).take 3) 6251 57 2 1 f21v198 = f21v195 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q195 : Jet.Dense.pack (grid021F.drop 195) 6251 57 2 1 0 = f21v195 :=
  Jet.Dense.suffix (start := 195) (count := 3) f21q198 f21p195

noncomputable def f21v192 : Nat := sevenBlock! grid021F 6251 57 2 1 192 3 f21v195

private theorem f21p192 : Jet.Dense.pack ((grid021F.drop 192).take 3) 6251 57 2 1 f21v195 = f21v192 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q192 : Jet.Dense.pack (grid021F.drop 192) 6251 57 2 1 0 = f21v192 :=
  Jet.Dense.suffix (start := 192) (count := 3) f21q195 f21p192

noncomputable def f21v189 : Nat := sevenBlock! grid021F 6251 57 2 1 189 3 f21v192

private theorem f21p189 : Jet.Dense.pack ((grid021F.drop 189).take 3) 6251 57 2 1 f21v192 = f21v189 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q189 : Jet.Dense.pack (grid021F.drop 189) 6251 57 2 1 0 = f21v189 :=
  Jet.Dense.suffix (start := 189) (count := 3) f21q192 f21p189

noncomputable def f21v186 : Nat := sevenBlock! grid021F 6251 57 2 1 186 3 f21v189

private theorem f21p186 : Jet.Dense.pack ((grid021F.drop 186).take 3) 6251 57 2 1 f21v189 = f21v186 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q186 : Jet.Dense.pack (grid021F.drop 186) 6251 57 2 1 0 = f21v186 :=
  Jet.Dense.suffix (start := 186) (count := 3) f21q189 f21p186

noncomputable def f21v183 : Nat := sevenBlock! grid021F 6251 57 2 1 183 3 f21v186

private theorem f21p183 : Jet.Dense.pack ((grid021F.drop 183).take 3) 6251 57 2 1 f21v186 = f21v183 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q183 : Jet.Dense.pack (grid021F.drop 183) 6251 57 2 1 0 = f21v183 :=
  Jet.Dense.suffix (start := 183) (count := 3) f21q186 f21p183

noncomputable def f21v180 : Nat := sevenBlock! grid021F 6251 57 2 1 180 3 f21v183

private theorem f21p180 : Jet.Dense.pack ((grid021F.drop 180).take 3) 6251 57 2 1 f21v183 = f21v180 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q180 : Jet.Dense.pack (grid021F.drop 180) 6251 57 2 1 0 = f21v180 :=
  Jet.Dense.suffix (start := 180) (count := 3) f21q183 f21p180

noncomputable def f21v177 : Nat := sevenBlock! grid021F 6251 57 2 1 177 3 f21v180

private theorem f21p177 : Jet.Dense.pack ((grid021F.drop 177).take 3) 6251 57 2 1 f21v180 = f21v177 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q177 : Jet.Dense.pack (grid021F.drop 177) 6251 57 2 1 0 = f21v177 :=
  Jet.Dense.suffix (start := 177) (count := 3) f21q180 f21p177

noncomputable def f21v174 : Nat := sevenBlock! grid021F 6251 57 2 1 174 3 f21v177

private theorem f21p174 : Jet.Dense.pack ((grid021F.drop 174).take 3) 6251 57 2 1 f21v177 = f21v174 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q174 : Jet.Dense.pack (grid021F.drop 174) 6251 57 2 1 0 = f21v174 :=
  Jet.Dense.suffix (start := 174) (count := 3) f21q177 f21p174

noncomputable def f21v171 : Nat := sevenBlock! grid021F 6251 57 2 1 171 3 f21v174

private theorem f21p171 : Jet.Dense.pack ((grid021F.drop 171).take 3) 6251 57 2 1 f21v174 = f21v171 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q171 : Jet.Dense.pack (grid021F.drop 171) 6251 57 2 1 0 = f21v171 :=
  Jet.Dense.suffix (start := 171) (count := 3) f21q174 f21p171

noncomputable def f21v168 : Nat := sevenBlock! grid021F 6251 57 2 1 168 3 f21v171

private theorem f21p168 : Jet.Dense.pack ((grid021F.drop 168).take 3) 6251 57 2 1 f21v171 = f21v168 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q168 : Jet.Dense.pack (grid021F.drop 168) 6251 57 2 1 0 = f21v168 :=
  Jet.Dense.suffix (start := 168) (count := 3) f21q171 f21p168

noncomputable def f21v165 : Nat := sevenBlock! grid021F 6251 57 2 1 165 3 f21v168

private theorem f21p165 : Jet.Dense.pack ((grid021F.drop 165).take 3) 6251 57 2 1 f21v168 = f21v165 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f21q165 : Jet.Dense.pack (grid021F.drop 165) 6251 57 2 1 0 = f21v165 :=
  Jet.Dense.suffix (start := 165) (count := 3) f21q168 f21p165

end Erdos699.Seven
