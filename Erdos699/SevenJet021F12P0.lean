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

noncomputable def f12v246 : Nat := sevenBlock! grid021F 6251 57 1 2 246 1 0

private theorem f12q246 : Jet.Dense.pack (grid021F.drop 246) 6251 57 1 2 0 = f12v246 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f12v243 : Nat := sevenBlock! grid021F 6251 57 1 2 243 3 f12v246

private theorem f12p243 : Jet.Dense.pack ((grid021F.drop 243).take 3) 6251 57 1 2 f12v246 = f12v243 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q243 : Jet.Dense.pack (grid021F.drop 243) 6251 57 1 2 0 = f12v243 :=
  Jet.Dense.suffix (start := 243) (count := 3) f12q246 f12p243

noncomputable def f12v240 : Nat := sevenBlock! grid021F 6251 57 1 2 240 3 f12v243

private theorem f12p240 : Jet.Dense.pack ((grid021F.drop 240).take 3) 6251 57 1 2 f12v243 = f12v240 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q240 : Jet.Dense.pack (grid021F.drop 240) 6251 57 1 2 0 = f12v240 :=
  Jet.Dense.suffix (start := 240) (count := 3) f12q243 f12p240

noncomputable def f12v237 : Nat := sevenBlock! grid021F 6251 57 1 2 237 3 f12v240

private theorem f12p237 : Jet.Dense.pack ((grid021F.drop 237).take 3) 6251 57 1 2 f12v240 = f12v237 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q237 : Jet.Dense.pack (grid021F.drop 237) 6251 57 1 2 0 = f12v237 :=
  Jet.Dense.suffix (start := 237) (count := 3) f12q240 f12p237

noncomputable def f12v234 : Nat := sevenBlock! grid021F 6251 57 1 2 234 3 f12v237

private theorem f12p234 : Jet.Dense.pack ((grid021F.drop 234).take 3) 6251 57 1 2 f12v237 = f12v234 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q234 : Jet.Dense.pack (grid021F.drop 234) 6251 57 1 2 0 = f12v234 :=
  Jet.Dense.suffix (start := 234) (count := 3) f12q237 f12p234

noncomputable def f12v231 : Nat := sevenBlock! grid021F 6251 57 1 2 231 3 f12v234

private theorem f12p231 : Jet.Dense.pack ((grid021F.drop 231).take 3) 6251 57 1 2 f12v234 = f12v231 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q231 : Jet.Dense.pack (grid021F.drop 231) 6251 57 1 2 0 = f12v231 :=
  Jet.Dense.suffix (start := 231) (count := 3) f12q234 f12p231

noncomputable def f12v228 : Nat := sevenBlock! grid021F 6251 57 1 2 228 3 f12v231

private theorem f12p228 : Jet.Dense.pack ((grid021F.drop 228).take 3) 6251 57 1 2 f12v231 = f12v228 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q228 : Jet.Dense.pack (grid021F.drop 228) 6251 57 1 2 0 = f12v228 :=
  Jet.Dense.suffix (start := 228) (count := 3) f12q231 f12p228

noncomputable def f12v225 : Nat := sevenBlock! grid021F 6251 57 1 2 225 3 f12v228

private theorem f12p225 : Jet.Dense.pack ((grid021F.drop 225).take 3) 6251 57 1 2 f12v228 = f12v225 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q225 : Jet.Dense.pack (grid021F.drop 225) 6251 57 1 2 0 = f12v225 :=
  Jet.Dense.suffix (start := 225) (count := 3) f12q228 f12p225

noncomputable def f12v222 : Nat := sevenBlock! grid021F 6251 57 1 2 222 3 f12v225

private theorem f12p222 : Jet.Dense.pack ((grid021F.drop 222).take 3) 6251 57 1 2 f12v225 = f12v222 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q222 : Jet.Dense.pack (grid021F.drop 222) 6251 57 1 2 0 = f12v222 :=
  Jet.Dense.suffix (start := 222) (count := 3) f12q225 f12p222

noncomputable def f12v219 : Nat := sevenBlock! grid021F 6251 57 1 2 219 3 f12v222

private theorem f12p219 : Jet.Dense.pack ((grid021F.drop 219).take 3) 6251 57 1 2 f12v222 = f12v219 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q219 : Jet.Dense.pack (grid021F.drop 219) 6251 57 1 2 0 = f12v219 :=
  Jet.Dense.suffix (start := 219) (count := 3) f12q222 f12p219

noncomputable def f12v216 : Nat := sevenBlock! grid021F 6251 57 1 2 216 3 f12v219

private theorem f12p216 : Jet.Dense.pack ((grid021F.drop 216).take 3) 6251 57 1 2 f12v219 = f12v216 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q216 : Jet.Dense.pack (grid021F.drop 216) 6251 57 1 2 0 = f12v216 :=
  Jet.Dense.suffix (start := 216) (count := 3) f12q219 f12p216

noncomputable def f12v213 : Nat := sevenBlock! grid021F 6251 57 1 2 213 3 f12v216

private theorem f12p213 : Jet.Dense.pack ((grid021F.drop 213).take 3) 6251 57 1 2 f12v216 = f12v213 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q213 : Jet.Dense.pack (grid021F.drop 213) 6251 57 1 2 0 = f12v213 :=
  Jet.Dense.suffix (start := 213) (count := 3) f12q216 f12p213

noncomputable def f12v210 : Nat := sevenBlock! grid021F 6251 57 1 2 210 3 f12v213

private theorem f12p210 : Jet.Dense.pack ((grid021F.drop 210).take 3) 6251 57 1 2 f12v213 = f12v210 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q210 : Jet.Dense.pack (grid021F.drop 210) 6251 57 1 2 0 = f12v210 :=
  Jet.Dense.suffix (start := 210) (count := 3) f12q213 f12p210

noncomputable def f12v207 : Nat := sevenBlock! grid021F 6251 57 1 2 207 3 f12v210

private theorem f12p207 : Jet.Dense.pack ((grid021F.drop 207).take 3) 6251 57 1 2 f12v210 = f12v207 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q207 : Jet.Dense.pack (grid021F.drop 207) 6251 57 1 2 0 = f12v207 :=
  Jet.Dense.suffix (start := 207) (count := 3) f12q210 f12p207

noncomputable def f12v204 : Nat := sevenBlock! grid021F 6251 57 1 2 204 3 f12v207

private theorem f12p204 : Jet.Dense.pack ((grid021F.drop 204).take 3) 6251 57 1 2 f12v207 = f12v204 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q204 : Jet.Dense.pack (grid021F.drop 204) 6251 57 1 2 0 = f12v204 :=
  Jet.Dense.suffix (start := 204) (count := 3) f12q207 f12p204

noncomputable def f12v201 : Nat := sevenBlock! grid021F 6251 57 1 2 201 3 f12v204

private theorem f12p201 : Jet.Dense.pack ((grid021F.drop 201).take 3) 6251 57 1 2 f12v204 = f12v201 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q201 : Jet.Dense.pack (grid021F.drop 201) 6251 57 1 2 0 = f12v201 :=
  Jet.Dense.suffix (start := 201) (count := 3) f12q204 f12p201

noncomputable def f12v198 : Nat := sevenBlock! grid021F 6251 57 1 2 198 3 f12v201

private theorem f12p198 : Jet.Dense.pack ((grid021F.drop 198).take 3) 6251 57 1 2 f12v201 = f12v198 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q198 : Jet.Dense.pack (grid021F.drop 198) 6251 57 1 2 0 = f12v198 :=
  Jet.Dense.suffix (start := 198) (count := 3) f12q201 f12p198

noncomputable def f12v195 : Nat := sevenBlock! grid021F 6251 57 1 2 195 3 f12v198

private theorem f12p195 : Jet.Dense.pack ((grid021F.drop 195).take 3) 6251 57 1 2 f12v198 = f12v195 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q195 : Jet.Dense.pack (grid021F.drop 195) 6251 57 1 2 0 = f12v195 :=
  Jet.Dense.suffix (start := 195) (count := 3) f12q198 f12p195

noncomputable def f12v192 : Nat := sevenBlock! grid021F 6251 57 1 2 192 3 f12v195

private theorem f12p192 : Jet.Dense.pack ((grid021F.drop 192).take 3) 6251 57 1 2 f12v195 = f12v192 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q192 : Jet.Dense.pack (grid021F.drop 192) 6251 57 1 2 0 = f12v192 :=
  Jet.Dense.suffix (start := 192) (count := 3) f12q195 f12p192

noncomputable def f12v189 : Nat := sevenBlock! grid021F 6251 57 1 2 189 3 f12v192

private theorem f12p189 : Jet.Dense.pack ((grid021F.drop 189).take 3) 6251 57 1 2 f12v192 = f12v189 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q189 : Jet.Dense.pack (grid021F.drop 189) 6251 57 1 2 0 = f12v189 :=
  Jet.Dense.suffix (start := 189) (count := 3) f12q192 f12p189

noncomputable def f12v186 : Nat := sevenBlock! grid021F 6251 57 1 2 186 3 f12v189

private theorem f12p186 : Jet.Dense.pack ((grid021F.drop 186).take 3) 6251 57 1 2 f12v189 = f12v186 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q186 : Jet.Dense.pack (grid021F.drop 186) 6251 57 1 2 0 = f12v186 :=
  Jet.Dense.suffix (start := 186) (count := 3) f12q189 f12p186

noncomputable def f12v183 : Nat := sevenBlock! grid021F 6251 57 1 2 183 3 f12v186

private theorem f12p183 : Jet.Dense.pack ((grid021F.drop 183).take 3) 6251 57 1 2 f12v186 = f12v183 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q183 : Jet.Dense.pack (grid021F.drop 183) 6251 57 1 2 0 = f12v183 :=
  Jet.Dense.suffix (start := 183) (count := 3) f12q186 f12p183

noncomputable def f12v180 : Nat := sevenBlock! grid021F 6251 57 1 2 180 3 f12v183

private theorem f12p180 : Jet.Dense.pack ((grid021F.drop 180).take 3) 6251 57 1 2 f12v183 = f12v180 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q180 : Jet.Dense.pack (grid021F.drop 180) 6251 57 1 2 0 = f12v180 :=
  Jet.Dense.suffix (start := 180) (count := 3) f12q183 f12p180

noncomputable def f12v177 : Nat := sevenBlock! grid021F 6251 57 1 2 177 3 f12v180

private theorem f12p177 : Jet.Dense.pack ((grid021F.drop 177).take 3) 6251 57 1 2 f12v180 = f12v177 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q177 : Jet.Dense.pack (grid021F.drop 177) 6251 57 1 2 0 = f12v177 :=
  Jet.Dense.suffix (start := 177) (count := 3) f12q180 f12p177

noncomputable def f12v174 : Nat := sevenBlock! grid021F 6251 57 1 2 174 3 f12v177

private theorem f12p174 : Jet.Dense.pack ((grid021F.drop 174).take 3) 6251 57 1 2 f12v177 = f12v174 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q174 : Jet.Dense.pack (grid021F.drop 174) 6251 57 1 2 0 = f12v174 :=
  Jet.Dense.suffix (start := 174) (count := 3) f12q177 f12p174

noncomputable def f12v171 : Nat := sevenBlock! grid021F 6251 57 1 2 171 3 f12v174

private theorem f12p171 : Jet.Dense.pack ((grid021F.drop 171).take 3) 6251 57 1 2 f12v174 = f12v171 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q171 : Jet.Dense.pack (grid021F.drop 171) 6251 57 1 2 0 = f12v171 :=
  Jet.Dense.suffix (start := 171) (count := 3) f12q174 f12p171

noncomputable def f12v168 : Nat := sevenBlock! grid021F 6251 57 1 2 168 3 f12v171

private theorem f12p168 : Jet.Dense.pack ((grid021F.drop 168).take 3) 6251 57 1 2 f12v171 = f12v168 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q168 : Jet.Dense.pack (grid021F.drop 168) 6251 57 1 2 0 = f12v168 :=
  Jet.Dense.suffix (start := 168) (count := 3) f12q171 f12p168

noncomputable def f12v165 : Nat := sevenBlock! grid021F 6251 57 1 2 165 3 f12v168

private theorem f12p165 : Jet.Dense.pack ((grid021F.drop 165).take 3) 6251 57 1 2 f12v168 = f12v165 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f12q165 : Jet.Dense.pack (grid021F.drop 165) 6251 57 1 2 0 = f12v165 :=
  Jet.Dense.suffix (start := 165) (count := 3) f12q168 f12p165

end Erdos699.Seven
