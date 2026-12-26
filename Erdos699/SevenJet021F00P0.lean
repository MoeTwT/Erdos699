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

noncomputable def f00v246 : Nat := sevenBlock! grid021F 6251 56 0 0 246 1 0

private theorem f00q246 : Jet.Dense.pack (grid021F.drop 246) 6251 56 0 0 0 = f00v246 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f00v243 : Nat := sevenBlock! grid021F 6251 56 0 0 243 3 f00v246

private theorem f00p243 : Jet.Dense.pack ((grid021F.drop 243).take 3) 6251 56 0 0 f00v246 = f00v243 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q243 : Jet.Dense.pack (grid021F.drop 243) 6251 56 0 0 0 = f00v243 :=
  Jet.Dense.suffix (start := 243) (count := 3) f00q246 f00p243

noncomputable def f00v240 : Nat := sevenBlock! grid021F 6251 56 0 0 240 3 f00v243

private theorem f00p240 : Jet.Dense.pack ((grid021F.drop 240).take 3) 6251 56 0 0 f00v243 = f00v240 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q240 : Jet.Dense.pack (grid021F.drop 240) 6251 56 0 0 0 = f00v240 :=
  Jet.Dense.suffix (start := 240) (count := 3) f00q243 f00p240

noncomputable def f00v237 : Nat := sevenBlock! grid021F 6251 56 0 0 237 3 f00v240

private theorem f00p237 : Jet.Dense.pack ((grid021F.drop 237).take 3) 6251 56 0 0 f00v240 = f00v237 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q237 : Jet.Dense.pack (grid021F.drop 237) 6251 56 0 0 0 = f00v237 :=
  Jet.Dense.suffix (start := 237) (count := 3) f00q240 f00p237

noncomputable def f00v234 : Nat := sevenBlock! grid021F 6251 56 0 0 234 3 f00v237

private theorem f00p234 : Jet.Dense.pack ((grid021F.drop 234).take 3) 6251 56 0 0 f00v237 = f00v234 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q234 : Jet.Dense.pack (grid021F.drop 234) 6251 56 0 0 0 = f00v234 :=
  Jet.Dense.suffix (start := 234) (count := 3) f00q237 f00p234

noncomputable def f00v231 : Nat := sevenBlock! grid021F 6251 56 0 0 231 3 f00v234

private theorem f00p231 : Jet.Dense.pack ((grid021F.drop 231).take 3) 6251 56 0 0 f00v234 = f00v231 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q231 : Jet.Dense.pack (grid021F.drop 231) 6251 56 0 0 0 = f00v231 :=
  Jet.Dense.suffix (start := 231) (count := 3) f00q234 f00p231

noncomputable def f00v228 : Nat := sevenBlock! grid021F 6251 56 0 0 228 3 f00v231

private theorem f00p228 : Jet.Dense.pack ((grid021F.drop 228).take 3) 6251 56 0 0 f00v231 = f00v228 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q228 : Jet.Dense.pack (grid021F.drop 228) 6251 56 0 0 0 = f00v228 :=
  Jet.Dense.suffix (start := 228) (count := 3) f00q231 f00p228

noncomputable def f00v225 : Nat := sevenBlock! grid021F 6251 56 0 0 225 3 f00v228

private theorem f00p225 : Jet.Dense.pack ((grid021F.drop 225).take 3) 6251 56 0 0 f00v228 = f00v225 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q225 : Jet.Dense.pack (grid021F.drop 225) 6251 56 0 0 0 = f00v225 :=
  Jet.Dense.suffix (start := 225) (count := 3) f00q228 f00p225

noncomputable def f00v222 : Nat := sevenBlock! grid021F 6251 56 0 0 222 3 f00v225

private theorem f00p222 : Jet.Dense.pack ((grid021F.drop 222).take 3) 6251 56 0 0 f00v225 = f00v222 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q222 : Jet.Dense.pack (grid021F.drop 222) 6251 56 0 0 0 = f00v222 :=
  Jet.Dense.suffix (start := 222) (count := 3) f00q225 f00p222

noncomputable def f00v219 : Nat := sevenBlock! grid021F 6251 56 0 0 219 3 f00v222

private theorem f00p219 : Jet.Dense.pack ((grid021F.drop 219).take 3) 6251 56 0 0 f00v222 = f00v219 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q219 : Jet.Dense.pack (grid021F.drop 219) 6251 56 0 0 0 = f00v219 :=
  Jet.Dense.suffix (start := 219) (count := 3) f00q222 f00p219

noncomputable def f00v216 : Nat := sevenBlock! grid021F 6251 56 0 0 216 3 f00v219

private theorem f00p216 : Jet.Dense.pack ((grid021F.drop 216).take 3) 6251 56 0 0 f00v219 = f00v216 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q216 : Jet.Dense.pack (grid021F.drop 216) 6251 56 0 0 0 = f00v216 :=
  Jet.Dense.suffix (start := 216) (count := 3) f00q219 f00p216

noncomputable def f00v213 : Nat := sevenBlock! grid021F 6251 56 0 0 213 3 f00v216

private theorem f00p213 : Jet.Dense.pack ((grid021F.drop 213).take 3) 6251 56 0 0 f00v216 = f00v213 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q213 : Jet.Dense.pack (grid021F.drop 213) 6251 56 0 0 0 = f00v213 :=
  Jet.Dense.suffix (start := 213) (count := 3) f00q216 f00p213

noncomputable def f00v210 : Nat := sevenBlock! grid021F 6251 56 0 0 210 3 f00v213

private theorem f00p210 : Jet.Dense.pack ((grid021F.drop 210).take 3) 6251 56 0 0 f00v213 = f00v210 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q210 : Jet.Dense.pack (grid021F.drop 210) 6251 56 0 0 0 = f00v210 :=
  Jet.Dense.suffix (start := 210) (count := 3) f00q213 f00p210

noncomputable def f00v207 : Nat := sevenBlock! grid021F 6251 56 0 0 207 3 f00v210

private theorem f00p207 : Jet.Dense.pack ((grid021F.drop 207).take 3) 6251 56 0 0 f00v210 = f00v207 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q207 : Jet.Dense.pack (grid021F.drop 207) 6251 56 0 0 0 = f00v207 :=
  Jet.Dense.suffix (start := 207) (count := 3) f00q210 f00p207

noncomputable def f00v204 : Nat := sevenBlock! grid021F 6251 56 0 0 204 3 f00v207

private theorem f00p204 : Jet.Dense.pack ((grid021F.drop 204).take 3) 6251 56 0 0 f00v207 = f00v204 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q204 : Jet.Dense.pack (grid021F.drop 204) 6251 56 0 0 0 = f00v204 :=
  Jet.Dense.suffix (start := 204) (count := 3) f00q207 f00p204

noncomputable def f00v201 : Nat := sevenBlock! grid021F 6251 56 0 0 201 3 f00v204

private theorem f00p201 : Jet.Dense.pack ((grid021F.drop 201).take 3) 6251 56 0 0 f00v204 = f00v201 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q201 : Jet.Dense.pack (grid021F.drop 201) 6251 56 0 0 0 = f00v201 :=
  Jet.Dense.suffix (start := 201) (count := 3) f00q204 f00p201

noncomputable def f00v198 : Nat := sevenBlock! grid021F 6251 56 0 0 198 3 f00v201

private theorem f00p198 : Jet.Dense.pack ((grid021F.drop 198).take 3) 6251 56 0 0 f00v201 = f00v198 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q198 : Jet.Dense.pack (grid021F.drop 198) 6251 56 0 0 0 = f00v198 :=
  Jet.Dense.suffix (start := 198) (count := 3) f00q201 f00p198

noncomputable def f00v195 : Nat := sevenBlock! grid021F 6251 56 0 0 195 3 f00v198

private theorem f00p195 : Jet.Dense.pack ((grid021F.drop 195).take 3) 6251 56 0 0 f00v198 = f00v195 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q195 : Jet.Dense.pack (grid021F.drop 195) 6251 56 0 0 0 = f00v195 :=
  Jet.Dense.suffix (start := 195) (count := 3) f00q198 f00p195

noncomputable def f00v192 : Nat := sevenBlock! grid021F 6251 56 0 0 192 3 f00v195

private theorem f00p192 : Jet.Dense.pack ((grid021F.drop 192).take 3) 6251 56 0 0 f00v195 = f00v192 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q192 : Jet.Dense.pack (grid021F.drop 192) 6251 56 0 0 0 = f00v192 :=
  Jet.Dense.suffix (start := 192) (count := 3) f00q195 f00p192

noncomputable def f00v189 : Nat := sevenBlock! grid021F 6251 56 0 0 189 3 f00v192

private theorem f00p189 : Jet.Dense.pack ((grid021F.drop 189).take 3) 6251 56 0 0 f00v192 = f00v189 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q189 : Jet.Dense.pack (grid021F.drop 189) 6251 56 0 0 0 = f00v189 :=
  Jet.Dense.suffix (start := 189) (count := 3) f00q192 f00p189

noncomputable def f00v186 : Nat := sevenBlock! grid021F 6251 56 0 0 186 3 f00v189

private theorem f00p186 : Jet.Dense.pack ((grid021F.drop 186).take 3) 6251 56 0 0 f00v189 = f00v186 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q186 : Jet.Dense.pack (grid021F.drop 186) 6251 56 0 0 0 = f00v186 :=
  Jet.Dense.suffix (start := 186) (count := 3) f00q189 f00p186

noncomputable def f00v183 : Nat := sevenBlock! grid021F 6251 56 0 0 183 3 f00v186

private theorem f00p183 : Jet.Dense.pack ((grid021F.drop 183).take 3) 6251 56 0 0 f00v186 = f00v183 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q183 : Jet.Dense.pack (grid021F.drop 183) 6251 56 0 0 0 = f00v183 :=
  Jet.Dense.suffix (start := 183) (count := 3) f00q186 f00p183

noncomputable def f00v180 : Nat := sevenBlock! grid021F 6251 56 0 0 180 3 f00v183

private theorem f00p180 : Jet.Dense.pack ((grid021F.drop 180).take 3) 6251 56 0 0 f00v183 = f00v180 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q180 : Jet.Dense.pack (grid021F.drop 180) 6251 56 0 0 0 = f00v180 :=
  Jet.Dense.suffix (start := 180) (count := 3) f00q183 f00p180

noncomputable def f00v177 : Nat := sevenBlock! grid021F 6251 56 0 0 177 3 f00v180

private theorem f00p177 : Jet.Dense.pack ((grid021F.drop 177).take 3) 6251 56 0 0 f00v180 = f00v177 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q177 : Jet.Dense.pack (grid021F.drop 177) 6251 56 0 0 0 = f00v177 :=
  Jet.Dense.suffix (start := 177) (count := 3) f00q180 f00p177

noncomputable def f00v174 : Nat := sevenBlock! grid021F 6251 56 0 0 174 3 f00v177

private theorem f00p174 : Jet.Dense.pack ((grid021F.drop 174).take 3) 6251 56 0 0 f00v177 = f00v174 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q174 : Jet.Dense.pack (grid021F.drop 174) 6251 56 0 0 0 = f00v174 :=
  Jet.Dense.suffix (start := 174) (count := 3) f00q177 f00p174

noncomputable def f00v171 : Nat := sevenBlock! grid021F 6251 56 0 0 171 3 f00v174

private theorem f00p171 : Jet.Dense.pack ((grid021F.drop 171).take 3) 6251 56 0 0 f00v174 = f00v171 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q171 : Jet.Dense.pack (grid021F.drop 171) 6251 56 0 0 0 = f00v171 :=
  Jet.Dense.suffix (start := 171) (count := 3) f00q174 f00p171

noncomputable def f00v168 : Nat := sevenBlock! grid021F 6251 56 0 0 168 3 f00v171

private theorem f00p168 : Jet.Dense.pack ((grid021F.drop 168).take 3) 6251 56 0 0 f00v171 = f00v168 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q168 : Jet.Dense.pack (grid021F.drop 168) 6251 56 0 0 0 = f00v168 :=
  Jet.Dense.suffix (start := 168) (count := 3) f00q171 f00p168

noncomputable def f00v165 : Nat := sevenBlock! grid021F 6251 56 0 0 165 3 f00v168

private theorem f00p165 : Jet.Dense.pack ((grid021F.drop 165).take 3) 6251 56 0 0 f00v168 = f00v165 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f00q165 : Jet.Dense.pack (grid021F.drop 165) 6251 56 0 0 0 = f00v165 :=
  Jet.Dense.suffix (start := 165) (count := 3) f00q168 f00p165

end Erdos699.Seven
