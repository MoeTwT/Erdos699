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

noncomputable def f33v246 : Nat := sevenBlock! grid021F 6251 72 3 3 246 1 0

private theorem f33q246 : Jet.Dense.pack (grid021F.drop 246) 6251 72 3 3 0 = f33v246 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f33v244 : Nat := sevenBlock! grid021F 6251 72 3 3 244 2 f33v246

private theorem f33p244 : Jet.Dense.pack ((grid021F.drop 244).take 2) 6251 72 3 3 f33v246 = f33v244 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q244 : Jet.Dense.pack (grid021F.drop 244) 6251 72 3 3 0 = f33v244 :=
  Jet.Dense.suffix (start := 244) (count := 2) f33q246 f33p244

noncomputable def f33v242 : Nat := sevenBlock! grid021F 6251 72 3 3 242 2 f33v244

private theorem f33p242 : Jet.Dense.pack ((grid021F.drop 242).take 2) 6251 72 3 3 f33v244 = f33v242 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q242 : Jet.Dense.pack (grid021F.drop 242) 6251 72 3 3 0 = f33v242 :=
  Jet.Dense.suffix (start := 242) (count := 2) f33q244 f33p242

noncomputable def f33v240 : Nat := sevenBlock! grid021F 6251 72 3 3 240 2 f33v242

private theorem f33p240 : Jet.Dense.pack ((grid021F.drop 240).take 2) 6251 72 3 3 f33v242 = f33v240 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q240 : Jet.Dense.pack (grid021F.drop 240) 6251 72 3 3 0 = f33v240 :=
  Jet.Dense.suffix (start := 240) (count := 2) f33q242 f33p240

noncomputable def f33v238 : Nat := sevenBlock! grid021F 6251 72 3 3 238 2 f33v240

private theorem f33p238 : Jet.Dense.pack ((grid021F.drop 238).take 2) 6251 72 3 3 f33v240 = f33v238 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q238 : Jet.Dense.pack (grid021F.drop 238) 6251 72 3 3 0 = f33v238 :=
  Jet.Dense.suffix (start := 238) (count := 2) f33q240 f33p238

noncomputable def f33v236 : Nat := sevenBlock! grid021F 6251 72 3 3 236 2 f33v238

private theorem f33p236 : Jet.Dense.pack ((grid021F.drop 236).take 2) 6251 72 3 3 f33v238 = f33v236 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q236 : Jet.Dense.pack (grid021F.drop 236) 6251 72 3 3 0 = f33v236 :=
  Jet.Dense.suffix (start := 236) (count := 2) f33q238 f33p236

noncomputable def f33v234 : Nat := sevenBlock! grid021F 6251 72 3 3 234 2 f33v236

private theorem f33p234 : Jet.Dense.pack ((grid021F.drop 234).take 2) 6251 72 3 3 f33v236 = f33v234 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q234 : Jet.Dense.pack (grid021F.drop 234) 6251 72 3 3 0 = f33v234 :=
  Jet.Dense.suffix (start := 234) (count := 2) f33q236 f33p234

noncomputable def f33v232 : Nat := sevenBlock! grid021F 6251 72 3 3 232 2 f33v234

private theorem f33p232 : Jet.Dense.pack ((grid021F.drop 232).take 2) 6251 72 3 3 f33v234 = f33v232 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q232 : Jet.Dense.pack (grid021F.drop 232) 6251 72 3 3 0 = f33v232 :=
  Jet.Dense.suffix (start := 232) (count := 2) f33q234 f33p232

noncomputable def f33v230 : Nat := sevenBlock! grid021F 6251 72 3 3 230 2 f33v232

private theorem f33p230 : Jet.Dense.pack ((grid021F.drop 230).take 2) 6251 72 3 3 f33v232 = f33v230 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q230 : Jet.Dense.pack (grid021F.drop 230) 6251 72 3 3 0 = f33v230 :=
  Jet.Dense.suffix (start := 230) (count := 2) f33q232 f33p230

noncomputable def f33v228 : Nat := sevenBlock! grid021F 6251 72 3 3 228 2 f33v230

private theorem f33p228 : Jet.Dense.pack ((grid021F.drop 228).take 2) 6251 72 3 3 f33v230 = f33v228 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q228 : Jet.Dense.pack (grid021F.drop 228) 6251 72 3 3 0 = f33v228 :=
  Jet.Dense.suffix (start := 228) (count := 2) f33q230 f33p228

noncomputable def f33v226 : Nat := sevenBlock! grid021F 6251 72 3 3 226 2 f33v228

private theorem f33p226 : Jet.Dense.pack ((grid021F.drop 226).take 2) 6251 72 3 3 f33v228 = f33v226 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q226 : Jet.Dense.pack (grid021F.drop 226) 6251 72 3 3 0 = f33v226 :=
  Jet.Dense.suffix (start := 226) (count := 2) f33q228 f33p226

noncomputable def f33v224 : Nat := sevenBlock! grid021F 6251 72 3 3 224 2 f33v226

private theorem f33p224 : Jet.Dense.pack ((grid021F.drop 224).take 2) 6251 72 3 3 f33v226 = f33v224 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q224 : Jet.Dense.pack (grid021F.drop 224) 6251 72 3 3 0 = f33v224 :=
  Jet.Dense.suffix (start := 224) (count := 2) f33q226 f33p224

noncomputable def f33v222 : Nat := sevenBlock! grid021F 6251 72 3 3 222 2 f33v224

private theorem f33p222 : Jet.Dense.pack ((grid021F.drop 222).take 2) 6251 72 3 3 f33v224 = f33v222 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q222 : Jet.Dense.pack (grid021F.drop 222) 6251 72 3 3 0 = f33v222 :=
  Jet.Dense.suffix (start := 222) (count := 2) f33q224 f33p222

noncomputable def f33v220 : Nat := sevenBlock! grid021F 6251 72 3 3 220 2 f33v222

private theorem f33p220 : Jet.Dense.pack ((grid021F.drop 220).take 2) 6251 72 3 3 f33v222 = f33v220 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q220 : Jet.Dense.pack (grid021F.drop 220) 6251 72 3 3 0 = f33v220 :=
  Jet.Dense.suffix (start := 220) (count := 2) f33q222 f33p220

noncomputable def f33v218 : Nat := sevenBlock! grid021F 6251 72 3 3 218 2 f33v220

private theorem f33p218 : Jet.Dense.pack ((grid021F.drop 218).take 2) 6251 72 3 3 f33v220 = f33v218 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q218 : Jet.Dense.pack (grid021F.drop 218) 6251 72 3 3 0 = f33v218 :=
  Jet.Dense.suffix (start := 218) (count := 2) f33q220 f33p218

noncomputable def f33v216 : Nat := sevenBlock! grid021F 6251 72 3 3 216 2 f33v218

private theorem f33p216 : Jet.Dense.pack ((grid021F.drop 216).take 2) 6251 72 3 3 f33v218 = f33v216 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q216 : Jet.Dense.pack (grid021F.drop 216) 6251 72 3 3 0 = f33v216 :=
  Jet.Dense.suffix (start := 216) (count := 2) f33q218 f33p216

noncomputable def f33v214 : Nat := sevenBlock! grid021F 6251 72 3 3 214 2 f33v216

private theorem f33p214 : Jet.Dense.pack ((grid021F.drop 214).take 2) 6251 72 3 3 f33v216 = f33v214 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q214 : Jet.Dense.pack (grid021F.drop 214) 6251 72 3 3 0 = f33v214 :=
  Jet.Dense.suffix (start := 214) (count := 2) f33q216 f33p214

noncomputable def f33v212 : Nat := sevenBlock! grid021F 6251 72 3 3 212 2 f33v214

private theorem f33p212 : Jet.Dense.pack ((grid021F.drop 212).take 2) 6251 72 3 3 f33v214 = f33v212 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q212 : Jet.Dense.pack (grid021F.drop 212) 6251 72 3 3 0 = f33v212 :=
  Jet.Dense.suffix (start := 212) (count := 2) f33q214 f33p212

noncomputable def f33v210 : Nat := sevenBlock! grid021F 6251 72 3 3 210 2 f33v212

private theorem f33p210 : Jet.Dense.pack ((grid021F.drop 210).take 2) 6251 72 3 3 f33v212 = f33v210 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q210 : Jet.Dense.pack (grid021F.drop 210) 6251 72 3 3 0 = f33v210 :=
  Jet.Dense.suffix (start := 210) (count := 2) f33q212 f33p210

noncomputable def f33v208 : Nat := sevenBlock! grid021F 6251 72 3 3 208 2 f33v210

private theorem f33p208 : Jet.Dense.pack ((grid021F.drop 208).take 2) 6251 72 3 3 f33v210 = f33v208 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q208 : Jet.Dense.pack (grid021F.drop 208) 6251 72 3 3 0 = f33v208 :=
  Jet.Dense.suffix (start := 208) (count := 2) f33q210 f33p208

noncomputable def f33v206 : Nat := sevenBlock! grid021F 6251 72 3 3 206 2 f33v208

private theorem f33p206 : Jet.Dense.pack ((grid021F.drop 206).take 2) 6251 72 3 3 f33v208 = f33v206 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f33q206 : Jet.Dense.pack (grid021F.drop 206) 6251 72 3 3 0 = f33v206 :=
  Jet.Dense.suffix (start := 206) (count := 2) f33q208 f33p206

end Erdos699.Seven
