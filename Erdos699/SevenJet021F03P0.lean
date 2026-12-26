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

noncomputable def f03v246 : Nat := sevenBlock! grid021F 6251 64 0 3 246 1 0

private theorem f03q246 : Jet.Dense.pack (grid021F.drop 246) 6251 64 0 3 0 = f03v246 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f03v243 : Nat := sevenBlock! grid021F 6251 64 0 3 243 3 f03v246

private theorem f03p243 : Jet.Dense.pack ((grid021F.drop 243).take 3) 6251 64 0 3 f03v246 = f03v243 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q243 : Jet.Dense.pack (grid021F.drop 243) 6251 64 0 3 0 = f03v243 :=
  Jet.Dense.suffix (start := 243) (count := 3) f03q246 f03p243

noncomputable def f03v240 : Nat := sevenBlock! grid021F 6251 64 0 3 240 3 f03v243

private theorem f03p240 : Jet.Dense.pack ((grid021F.drop 240).take 3) 6251 64 0 3 f03v243 = f03v240 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q240 : Jet.Dense.pack (grid021F.drop 240) 6251 64 0 3 0 = f03v240 :=
  Jet.Dense.suffix (start := 240) (count := 3) f03q243 f03p240

noncomputable def f03v237 : Nat := sevenBlock! grid021F 6251 64 0 3 237 3 f03v240

private theorem f03p237 : Jet.Dense.pack ((grid021F.drop 237).take 3) 6251 64 0 3 f03v240 = f03v237 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q237 : Jet.Dense.pack (grid021F.drop 237) 6251 64 0 3 0 = f03v237 :=
  Jet.Dense.suffix (start := 237) (count := 3) f03q240 f03p237

noncomputable def f03v234 : Nat := sevenBlock! grid021F 6251 64 0 3 234 3 f03v237

private theorem f03p234 : Jet.Dense.pack ((grid021F.drop 234).take 3) 6251 64 0 3 f03v237 = f03v234 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q234 : Jet.Dense.pack (grid021F.drop 234) 6251 64 0 3 0 = f03v234 :=
  Jet.Dense.suffix (start := 234) (count := 3) f03q237 f03p234

noncomputable def f03v231 : Nat := sevenBlock! grid021F 6251 64 0 3 231 3 f03v234

private theorem f03p231 : Jet.Dense.pack ((grid021F.drop 231).take 3) 6251 64 0 3 f03v234 = f03v231 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q231 : Jet.Dense.pack (grid021F.drop 231) 6251 64 0 3 0 = f03v231 :=
  Jet.Dense.suffix (start := 231) (count := 3) f03q234 f03p231

noncomputable def f03v228 : Nat := sevenBlock! grid021F 6251 64 0 3 228 3 f03v231

private theorem f03p228 : Jet.Dense.pack ((grid021F.drop 228).take 3) 6251 64 0 3 f03v231 = f03v228 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q228 : Jet.Dense.pack (grid021F.drop 228) 6251 64 0 3 0 = f03v228 :=
  Jet.Dense.suffix (start := 228) (count := 3) f03q231 f03p228

noncomputable def f03v225 : Nat := sevenBlock! grid021F 6251 64 0 3 225 3 f03v228

private theorem f03p225 : Jet.Dense.pack ((grid021F.drop 225).take 3) 6251 64 0 3 f03v228 = f03v225 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q225 : Jet.Dense.pack (grid021F.drop 225) 6251 64 0 3 0 = f03v225 :=
  Jet.Dense.suffix (start := 225) (count := 3) f03q228 f03p225

noncomputable def f03v222 : Nat := sevenBlock! grid021F 6251 64 0 3 222 3 f03v225

private theorem f03p222 : Jet.Dense.pack ((grid021F.drop 222).take 3) 6251 64 0 3 f03v225 = f03v222 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q222 : Jet.Dense.pack (grid021F.drop 222) 6251 64 0 3 0 = f03v222 :=
  Jet.Dense.suffix (start := 222) (count := 3) f03q225 f03p222

noncomputable def f03v219 : Nat := sevenBlock! grid021F 6251 64 0 3 219 3 f03v222

private theorem f03p219 : Jet.Dense.pack ((grid021F.drop 219).take 3) 6251 64 0 3 f03v222 = f03v219 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q219 : Jet.Dense.pack (grid021F.drop 219) 6251 64 0 3 0 = f03v219 :=
  Jet.Dense.suffix (start := 219) (count := 3) f03q222 f03p219

noncomputable def f03v216 : Nat := sevenBlock! grid021F 6251 64 0 3 216 3 f03v219

private theorem f03p216 : Jet.Dense.pack ((grid021F.drop 216).take 3) 6251 64 0 3 f03v219 = f03v216 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q216 : Jet.Dense.pack (grid021F.drop 216) 6251 64 0 3 0 = f03v216 :=
  Jet.Dense.suffix (start := 216) (count := 3) f03q219 f03p216

noncomputable def f03v213 : Nat := sevenBlock! grid021F 6251 64 0 3 213 3 f03v216

private theorem f03p213 : Jet.Dense.pack ((grid021F.drop 213).take 3) 6251 64 0 3 f03v216 = f03v213 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q213 : Jet.Dense.pack (grid021F.drop 213) 6251 64 0 3 0 = f03v213 :=
  Jet.Dense.suffix (start := 213) (count := 3) f03q216 f03p213

noncomputable def f03v210 : Nat := sevenBlock! grid021F 6251 64 0 3 210 3 f03v213

private theorem f03p210 : Jet.Dense.pack ((grid021F.drop 210).take 3) 6251 64 0 3 f03v213 = f03v210 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q210 : Jet.Dense.pack (grid021F.drop 210) 6251 64 0 3 0 = f03v210 :=
  Jet.Dense.suffix (start := 210) (count := 3) f03q213 f03p210

noncomputable def f03v207 : Nat := sevenBlock! grid021F 6251 64 0 3 207 3 f03v210

private theorem f03p207 : Jet.Dense.pack ((grid021F.drop 207).take 3) 6251 64 0 3 f03v210 = f03v207 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q207 : Jet.Dense.pack (grid021F.drop 207) 6251 64 0 3 0 = f03v207 :=
  Jet.Dense.suffix (start := 207) (count := 3) f03q210 f03p207

noncomputable def f03v204 : Nat := sevenBlock! grid021F 6251 64 0 3 204 3 f03v207

private theorem f03p204 : Jet.Dense.pack ((grid021F.drop 204).take 3) 6251 64 0 3 f03v207 = f03v204 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q204 : Jet.Dense.pack (grid021F.drop 204) 6251 64 0 3 0 = f03v204 :=
  Jet.Dense.suffix (start := 204) (count := 3) f03q207 f03p204

noncomputable def f03v201 : Nat := sevenBlock! grid021F 6251 64 0 3 201 3 f03v204

private theorem f03p201 : Jet.Dense.pack ((grid021F.drop 201).take 3) 6251 64 0 3 f03v204 = f03v201 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q201 : Jet.Dense.pack (grid021F.drop 201) 6251 64 0 3 0 = f03v201 :=
  Jet.Dense.suffix (start := 201) (count := 3) f03q204 f03p201

noncomputable def f03v198 : Nat := sevenBlock! grid021F 6251 64 0 3 198 3 f03v201

private theorem f03p198 : Jet.Dense.pack ((grid021F.drop 198).take 3) 6251 64 0 3 f03v201 = f03v198 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q198 : Jet.Dense.pack (grid021F.drop 198) 6251 64 0 3 0 = f03v198 :=
  Jet.Dense.suffix (start := 198) (count := 3) f03q201 f03p198

noncomputable def f03v195 : Nat := sevenBlock! grid021F 6251 64 0 3 195 3 f03v198

private theorem f03p195 : Jet.Dense.pack ((grid021F.drop 195).take 3) 6251 64 0 3 f03v198 = f03v195 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q195 : Jet.Dense.pack (grid021F.drop 195) 6251 64 0 3 0 = f03v195 :=
  Jet.Dense.suffix (start := 195) (count := 3) f03q198 f03p195

noncomputable def f03v192 : Nat := sevenBlock! grid021F 6251 64 0 3 192 3 f03v195

private theorem f03p192 : Jet.Dense.pack ((grid021F.drop 192).take 3) 6251 64 0 3 f03v195 = f03v192 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q192 : Jet.Dense.pack (grid021F.drop 192) 6251 64 0 3 0 = f03v192 :=
  Jet.Dense.suffix (start := 192) (count := 3) f03q195 f03p192

noncomputable def f03v189 : Nat := sevenBlock! grid021F 6251 64 0 3 189 3 f03v192

private theorem f03p189 : Jet.Dense.pack ((grid021F.drop 189).take 3) 6251 64 0 3 f03v192 = f03v189 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q189 : Jet.Dense.pack (grid021F.drop 189) 6251 64 0 3 0 = f03v189 :=
  Jet.Dense.suffix (start := 189) (count := 3) f03q192 f03p189

noncomputable def f03v186 : Nat := sevenBlock! grid021F 6251 64 0 3 186 3 f03v189

private theorem f03p186 : Jet.Dense.pack ((grid021F.drop 186).take 3) 6251 64 0 3 f03v189 = f03v186 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q186 : Jet.Dense.pack (grid021F.drop 186) 6251 64 0 3 0 = f03v186 :=
  Jet.Dense.suffix (start := 186) (count := 3) f03q189 f03p186

noncomputable def f03v183 : Nat := sevenBlock! grid021F 6251 64 0 3 183 3 f03v186

private theorem f03p183 : Jet.Dense.pack ((grid021F.drop 183).take 3) 6251 64 0 3 f03v186 = f03v183 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q183 : Jet.Dense.pack (grid021F.drop 183) 6251 64 0 3 0 = f03v183 :=
  Jet.Dense.suffix (start := 183) (count := 3) f03q186 f03p183

noncomputable def f03v180 : Nat := sevenBlock! grid021F 6251 64 0 3 180 3 f03v183

private theorem f03p180 : Jet.Dense.pack ((grid021F.drop 180).take 3) 6251 64 0 3 f03v183 = f03v180 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q180 : Jet.Dense.pack (grid021F.drop 180) 6251 64 0 3 0 = f03v180 :=
  Jet.Dense.suffix (start := 180) (count := 3) f03q183 f03p180

noncomputable def f03v177 : Nat := sevenBlock! grid021F 6251 64 0 3 177 3 f03v180

private theorem f03p177 : Jet.Dense.pack ((grid021F.drop 177).take 3) 6251 64 0 3 f03v180 = f03v177 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q177 : Jet.Dense.pack (grid021F.drop 177) 6251 64 0 3 0 = f03v177 :=
  Jet.Dense.suffix (start := 177) (count := 3) f03q180 f03p177

noncomputable def f03v174 : Nat := sevenBlock! grid021F 6251 64 0 3 174 3 f03v177

private theorem f03p174 : Jet.Dense.pack ((grid021F.drop 174).take 3) 6251 64 0 3 f03v177 = f03v174 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q174 : Jet.Dense.pack (grid021F.drop 174) 6251 64 0 3 0 = f03v174 :=
  Jet.Dense.suffix (start := 174) (count := 3) f03q177 f03p174

noncomputable def f03v171 : Nat := sevenBlock! grid021F 6251 64 0 3 171 3 f03v174

private theorem f03p171 : Jet.Dense.pack ((grid021F.drop 171).take 3) 6251 64 0 3 f03v174 = f03v171 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q171 : Jet.Dense.pack (grid021F.drop 171) 6251 64 0 3 0 = f03v171 :=
  Jet.Dense.suffix (start := 171) (count := 3) f03q174 f03p171

noncomputable def f03v168 : Nat := sevenBlock! grid021F 6251 64 0 3 168 3 f03v171

private theorem f03p168 : Jet.Dense.pack ((grid021F.drop 168).take 3) 6251 64 0 3 f03v171 = f03v168 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q168 : Jet.Dense.pack (grid021F.drop 168) 6251 64 0 3 0 = f03v168 :=
  Jet.Dense.suffix (start := 168) (count := 3) f03q171 f03p168

noncomputable def f03v165 : Nat := sevenBlock! grid021F 6251 64 0 3 165 3 f03v168

private theorem f03p165 : Jet.Dense.pack ((grid021F.drop 165).take 3) 6251 64 0 3 f03v168 = f03v165 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f03q165 : Jet.Dense.pack (grid021F.drop 165) 6251 64 0 3 0 = f03v165 :=
  Jet.Dense.suffix (start := 165) (count := 3) f03q168 f03p165

end Erdos699.Seven
