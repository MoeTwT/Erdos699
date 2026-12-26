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

noncomputable def f30v246 : Nat := sevenBlock! grid021F 6251 64 3 0 246 1 0

private theorem f30q246 : Jet.Dense.pack (grid021F.drop 246) 6251 64 3 0 0 = f30v246 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f30v243 : Nat := sevenBlock! grid021F 6251 64 3 0 243 3 f30v246

private theorem f30p243 : Jet.Dense.pack ((grid021F.drop 243).take 3) 6251 64 3 0 f30v246 = f30v243 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q243 : Jet.Dense.pack (grid021F.drop 243) 6251 64 3 0 0 = f30v243 :=
  Jet.Dense.suffix (start := 243) (count := 3) f30q246 f30p243

noncomputable def f30v240 : Nat := sevenBlock! grid021F 6251 64 3 0 240 3 f30v243

private theorem f30p240 : Jet.Dense.pack ((grid021F.drop 240).take 3) 6251 64 3 0 f30v243 = f30v240 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q240 : Jet.Dense.pack (grid021F.drop 240) 6251 64 3 0 0 = f30v240 :=
  Jet.Dense.suffix (start := 240) (count := 3) f30q243 f30p240

noncomputable def f30v237 : Nat := sevenBlock! grid021F 6251 64 3 0 237 3 f30v240

private theorem f30p237 : Jet.Dense.pack ((grid021F.drop 237).take 3) 6251 64 3 0 f30v240 = f30v237 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q237 : Jet.Dense.pack (grid021F.drop 237) 6251 64 3 0 0 = f30v237 :=
  Jet.Dense.suffix (start := 237) (count := 3) f30q240 f30p237

noncomputable def f30v234 : Nat := sevenBlock! grid021F 6251 64 3 0 234 3 f30v237

private theorem f30p234 : Jet.Dense.pack ((grid021F.drop 234).take 3) 6251 64 3 0 f30v237 = f30v234 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q234 : Jet.Dense.pack (grid021F.drop 234) 6251 64 3 0 0 = f30v234 :=
  Jet.Dense.suffix (start := 234) (count := 3) f30q237 f30p234

noncomputable def f30v231 : Nat := sevenBlock! grid021F 6251 64 3 0 231 3 f30v234

private theorem f30p231 : Jet.Dense.pack ((grid021F.drop 231).take 3) 6251 64 3 0 f30v234 = f30v231 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q231 : Jet.Dense.pack (grid021F.drop 231) 6251 64 3 0 0 = f30v231 :=
  Jet.Dense.suffix (start := 231) (count := 3) f30q234 f30p231

noncomputable def f30v228 : Nat := sevenBlock! grid021F 6251 64 3 0 228 3 f30v231

private theorem f30p228 : Jet.Dense.pack ((grid021F.drop 228).take 3) 6251 64 3 0 f30v231 = f30v228 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q228 : Jet.Dense.pack (grid021F.drop 228) 6251 64 3 0 0 = f30v228 :=
  Jet.Dense.suffix (start := 228) (count := 3) f30q231 f30p228

noncomputable def f30v225 : Nat := sevenBlock! grid021F 6251 64 3 0 225 3 f30v228

private theorem f30p225 : Jet.Dense.pack ((grid021F.drop 225).take 3) 6251 64 3 0 f30v228 = f30v225 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q225 : Jet.Dense.pack (grid021F.drop 225) 6251 64 3 0 0 = f30v225 :=
  Jet.Dense.suffix (start := 225) (count := 3) f30q228 f30p225

noncomputable def f30v222 : Nat := sevenBlock! grid021F 6251 64 3 0 222 3 f30v225

private theorem f30p222 : Jet.Dense.pack ((grid021F.drop 222).take 3) 6251 64 3 0 f30v225 = f30v222 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q222 : Jet.Dense.pack (grid021F.drop 222) 6251 64 3 0 0 = f30v222 :=
  Jet.Dense.suffix (start := 222) (count := 3) f30q225 f30p222

noncomputable def f30v219 : Nat := sevenBlock! grid021F 6251 64 3 0 219 3 f30v222

private theorem f30p219 : Jet.Dense.pack ((grid021F.drop 219).take 3) 6251 64 3 0 f30v222 = f30v219 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q219 : Jet.Dense.pack (grid021F.drop 219) 6251 64 3 0 0 = f30v219 :=
  Jet.Dense.suffix (start := 219) (count := 3) f30q222 f30p219

noncomputable def f30v216 : Nat := sevenBlock! grid021F 6251 64 3 0 216 3 f30v219

private theorem f30p216 : Jet.Dense.pack ((grid021F.drop 216).take 3) 6251 64 3 0 f30v219 = f30v216 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q216 : Jet.Dense.pack (grid021F.drop 216) 6251 64 3 0 0 = f30v216 :=
  Jet.Dense.suffix (start := 216) (count := 3) f30q219 f30p216

noncomputable def f30v213 : Nat := sevenBlock! grid021F 6251 64 3 0 213 3 f30v216

private theorem f30p213 : Jet.Dense.pack ((grid021F.drop 213).take 3) 6251 64 3 0 f30v216 = f30v213 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q213 : Jet.Dense.pack (grid021F.drop 213) 6251 64 3 0 0 = f30v213 :=
  Jet.Dense.suffix (start := 213) (count := 3) f30q216 f30p213

noncomputable def f30v210 : Nat := sevenBlock! grid021F 6251 64 3 0 210 3 f30v213

private theorem f30p210 : Jet.Dense.pack ((grid021F.drop 210).take 3) 6251 64 3 0 f30v213 = f30v210 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q210 : Jet.Dense.pack (grid021F.drop 210) 6251 64 3 0 0 = f30v210 :=
  Jet.Dense.suffix (start := 210) (count := 3) f30q213 f30p210

noncomputable def f30v207 : Nat := sevenBlock! grid021F 6251 64 3 0 207 3 f30v210

private theorem f30p207 : Jet.Dense.pack ((grid021F.drop 207).take 3) 6251 64 3 0 f30v210 = f30v207 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q207 : Jet.Dense.pack (grid021F.drop 207) 6251 64 3 0 0 = f30v207 :=
  Jet.Dense.suffix (start := 207) (count := 3) f30q210 f30p207

noncomputable def f30v204 : Nat := sevenBlock! grid021F 6251 64 3 0 204 3 f30v207

private theorem f30p204 : Jet.Dense.pack ((grid021F.drop 204).take 3) 6251 64 3 0 f30v207 = f30v204 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q204 : Jet.Dense.pack (grid021F.drop 204) 6251 64 3 0 0 = f30v204 :=
  Jet.Dense.suffix (start := 204) (count := 3) f30q207 f30p204

noncomputable def f30v201 : Nat := sevenBlock! grid021F 6251 64 3 0 201 3 f30v204

private theorem f30p201 : Jet.Dense.pack ((grid021F.drop 201).take 3) 6251 64 3 0 f30v204 = f30v201 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q201 : Jet.Dense.pack (grid021F.drop 201) 6251 64 3 0 0 = f30v201 :=
  Jet.Dense.suffix (start := 201) (count := 3) f30q204 f30p201

noncomputable def f30v198 : Nat := sevenBlock! grid021F 6251 64 3 0 198 3 f30v201

private theorem f30p198 : Jet.Dense.pack ((grid021F.drop 198).take 3) 6251 64 3 0 f30v201 = f30v198 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q198 : Jet.Dense.pack (grid021F.drop 198) 6251 64 3 0 0 = f30v198 :=
  Jet.Dense.suffix (start := 198) (count := 3) f30q201 f30p198

noncomputable def f30v195 : Nat := sevenBlock! grid021F 6251 64 3 0 195 3 f30v198

private theorem f30p195 : Jet.Dense.pack ((grid021F.drop 195).take 3) 6251 64 3 0 f30v198 = f30v195 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q195 : Jet.Dense.pack (grid021F.drop 195) 6251 64 3 0 0 = f30v195 :=
  Jet.Dense.suffix (start := 195) (count := 3) f30q198 f30p195

noncomputable def f30v192 : Nat := sevenBlock! grid021F 6251 64 3 0 192 3 f30v195

private theorem f30p192 : Jet.Dense.pack ((grid021F.drop 192).take 3) 6251 64 3 0 f30v195 = f30v192 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q192 : Jet.Dense.pack (grid021F.drop 192) 6251 64 3 0 0 = f30v192 :=
  Jet.Dense.suffix (start := 192) (count := 3) f30q195 f30p192

noncomputable def f30v189 : Nat := sevenBlock! grid021F 6251 64 3 0 189 3 f30v192

private theorem f30p189 : Jet.Dense.pack ((grid021F.drop 189).take 3) 6251 64 3 0 f30v192 = f30v189 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q189 : Jet.Dense.pack (grid021F.drop 189) 6251 64 3 0 0 = f30v189 :=
  Jet.Dense.suffix (start := 189) (count := 3) f30q192 f30p189

noncomputable def f30v186 : Nat := sevenBlock! grid021F 6251 64 3 0 186 3 f30v189

private theorem f30p186 : Jet.Dense.pack ((grid021F.drop 186).take 3) 6251 64 3 0 f30v189 = f30v186 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q186 : Jet.Dense.pack (grid021F.drop 186) 6251 64 3 0 0 = f30v186 :=
  Jet.Dense.suffix (start := 186) (count := 3) f30q189 f30p186

noncomputable def f30v183 : Nat := sevenBlock! grid021F 6251 64 3 0 183 3 f30v186

private theorem f30p183 : Jet.Dense.pack ((grid021F.drop 183).take 3) 6251 64 3 0 f30v186 = f30v183 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q183 : Jet.Dense.pack (grid021F.drop 183) 6251 64 3 0 0 = f30v183 :=
  Jet.Dense.suffix (start := 183) (count := 3) f30q186 f30p183

noncomputable def f30v180 : Nat := sevenBlock! grid021F 6251 64 3 0 180 3 f30v183

private theorem f30p180 : Jet.Dense.pack ((grid021F.drop 180).take 3) 6251 64 3 0 f30v183 = f30v180 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q180 : Jet.Dense.pack (grid021F.drop 180) 6251 64 3 0 0 = f30v180 :=
  Jet.Dense.suffix (start := 180) (count := 3) f30q183 f30p180

noncomputable def f30v177 : Nat := sevenBlock! grid021F 6251 64 3 0 177 3 f30v180

private theorem f30p177 : Jet.Dense.pack ((grid021F.drop 177).take 3) 6251 64 3 0 f30v180 = f30v177 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q177 : Jet.Dense.pack (grid021F.drop 177) 6251 64 3 0 0 = f30v177 :=
  Jet.Dense.suffix (start := 177) (count := 3) f30q180 f30p177

noncomputable def f30v174 : Nat := sevenBlock! grid021F 6251 64 3 0 174 3 f30v177

private theorem f30p174 : Jet.Dense.pack ((grid021F.drop 174).take 3) 6251 64 3 0 f30v177 = f30v174 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q174 : Jet.Dense.pack (grid021F.drop 174) 6251 64 3 0 0 = f30v174 :=
  Jet.Dense.suffix (start := 174) (count := 3) f30q177 f30p174

noncomputable def f30v171 : Nat := sevenBlock! grid021F 6251 64 3 0 171 3 f30v174

private theorem f30p171 : Jet.Dense.pack ((grid021F.drop 171).take 3) 6251 64 3 0 f30v174 = f30v171 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q171 : Jet.Dense.pack (grid021F.drop 171) 6251 64 3 0 0 = f30v171 :=
  Jet.Dense.suffix (start := 171) (count := 3) f30q174 f30p171

noncomputable def f30v168 : Nat := sevenBlock! grid021F 6251 64 3 0 168 3 f30v171

private theorem f30p168 : Jet.Dense.pack ((grid021F.drop 168).take 3) 6251 64 3 0 f30v171 = f30v168 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q168 : Jet.Dense.pack (grid021F.drop 168) 6251 64 3 0 0 = f30v168 :=
  Jet.Dense.suffix (start := 168) (count := 3) f30q171 f30p168

noncomputable def f30v165 : Nat := sevenBlock! grid021F 6251 64 3 0 165 3 f30v168

private theorem f30p165 : Jet.Dense.pack ((grid021F.drop 165).take 3) 6251 64 3 0 f30v168 = f30v165 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f30q165 : Jet.Dense.pack (grid021F.drop 165) 6251 64 3 0 0 = f30v165 :=
  Jet.Dense.suffix (start := 165) (count := 3) f30q168 f30p165

end Erdos699.Seven
