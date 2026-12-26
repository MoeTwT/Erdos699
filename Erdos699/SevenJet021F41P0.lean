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

noncomputable def f41v244 : Nat := sevenBlock! grid021F 6251 51 4 1 244 3 0

private theorem f41q244 : Jet.Dense.pack (grid021F.drop 244) 6251 51 4 1 0 = f41v244 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f41v240 : Nat := sevenBlock! grid021F 6251 51 4 1 240 4 f41v244

private theorem f41p240 : Jet.Dense.pack ((grid021F.drop 240).take 4) 6251 51 4 1 f41v244 = f41v240 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q240 : Jet.Dense.pack (grid021F.drop 240) 6251 51 4 1 0 = f41v240 :=
  Jet.Dense.suffix (start := 240) (count := 4) f41q244 f41p240

noncomputable def f41v236 : Nat := sevenBlock! grid021F 6251 51 4 1 236 4 f41v240

private theorem f41p236 : Jet.Dense.pack ((grid021F.drop 236).take 4) 6251 51 4 1 f41v240 = f41v236 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q236 : Jet.Dense.pack (grid021F.drop 236) 6251 51 4 1 0 = f41v236 :=
  Jet.Dense.suffix (start := 236) (count := 4) f41q240 f41p236

noncomputable def f41v232 : Nat := sevenBlock! grid021F 6251 51 4 1 232 4 f41v236

private theorem f41p232 : Jet.Dense.pack ((grid021F.drop 232).take 4) 6251 51 4 1 f41v236 = f41v232 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q232 : Jet.Dense.pack (grid021F.drop 232) 6251 51 4 1 0 = f41v232 :=
  Jet.Dense.suffix (start := 232) (count := 4) f41q236 f41p232

noncomputable def f41v228 : Nat := sevenBlock! grid021F 6251 51 4 1 228 4 f41v232

private theorem f41p228 : Jet.Dense.pack ((grid021F.drop 228).take 4) 6251 51 4 1 f41v232 = f41v228 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q228 : Jet.Dense.pack (grid021F.drop 228) 6251 51 4 1 0 = f41v228 :=
  Jet.Dense.suffix (start := 228) (count := 4) f41q232 f41p228

noncomputable def f41v224 : Nat := sevenBlock! grid021F 6251 51 4 1 224 4 f41v228

private theorem f41p224 : Jet.Dense.pack ((grid021F.drop 224).take 4) 6251 51 4 1 f41v228 = f41v224 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q224 : Jet.Dense.pack (grid021F.drop 224) 6251 51 4 1 0 = f41v224 :=
  Jet.Dense.suffix (start := 224) (count := 4) f41q228 f41p224

noncomputable def f41v220 : Nat := sevenBlock! grid021F 6251 51 4 1 220 4 f41v224

private theorem f41p220 : Jet.Dense.pack ((grid021F.drop 220).take 4) 6251 51 4 1 f41v224 = f41v220 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q220 : Jet.Dense.pack (grid021F.drop 220) 6251 51 4 1 0 = f41v220 :=
  Jet.Dense.suffix (start := 220) (count := 4) f41q224 f41p220

noncomputable def f41v216 : Nat := sevenBlock! grid021F 6251 51 4 1 216 4 f41v220

private theorem f41p216 : Jet.Dense.pack ((grid021F.drop 216).take 4) 6251 51 4 1 f41v220 = f41v216 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q216 : Jet.Dense.pack (grid021F.drop 216) 6251 51 4 1 0 = f41v216 :=
  Jet.Dense.suffix (start := 216) (count := 4) f41q220 f41p216

noncomputable def f41v212 : Nat := sevenBlock! grid021F 6251 51 4 1 212 4 f41v216

private theorem f41p212 : Jet.Dense.pack ((grid021F.drop 212).take 4) 6251 51 4 1 f41v216 = f41v212 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q212 : Jet.Dense.pack (grid021F.drop 212) 6251 51 4 1 0 = f41v212 :=
  Jet.Dense.suffix (start := 212) (count := 4) f41q216 f41p212

noncomputable def f41v208 : Nat := sevenBlock! grid021F 6251 51 4 1 208 4 f41v212

private theorem f41p208 : Jet.Dense.pack ((grid021F.drop 208).take 4) 6251 51 4 1 f41v212 = f41v208 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q208 : Jet.Dense.pack (grid021F.drop 208) 6251 51 4 1 0 = f41v208 :=
  Jet.Dense.suffix (start := 208) (count := 4) f41q212 f41p208

noncomputable def f41v204 : Nat := sevenBlock! grid021F 6251 51 4 1 204 4 f41v208

private theorem f41p204 : Jet.Dense.pack ((grid021F.drop 204).take 4) 6251 51 4 1 f41v208 = f41v204 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q204 : Jet.Dense.pack (grid021F.drop 204) 6251 51 4 1 0 = f41v204 :=
  Jet.Dense.suffix (start := 204) (count := 4) f41q208 f41p204

noncomputable def f41v200 : Nat := sevenBlock! grid021F 6251 51 4 1 200 4 f41v204

private theorem f41p200 : Jet.Dense.pack ((grid021F.drop 200).take 4) 6251 51 4 1 f41v204 = f41v200 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q200 : Jet.Dense.pack (grid021F.drop 200) 6251 51 4 1 0 = f41v200 :=
  Jet.Dense.suffix (start := 200) (count := 4) f41q204 f41p200

noncomputable def f41v196 : Nat := sevenBlock! grid021F 6251 51 4 1 196 4 f41v200

private theorem f41p196 : Jet.Dense.pack ((grid021F.drop 196).take 4) 6251 51 4 1 f41v200 = f41v196 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q196 : Jet.Dense.pack (grid021F.drop 196) 6251 51 4 1 0 = f41v196 :=
  Jet.Dense.suffix (start := 196) (count := 4) f41q200 f41p196

noncomputable def f41v192 : Nat := sevenBlock! grid021F 6251 51 4 1 192 4 f41v196

private theorem f41p192 : Jet.Dense.pack ((grid021F.drop 192).take 4) 6251 51 4 1 f41v196 = f41v192 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q192 : Jet.Dense.pack (grid021F.drop 192) 6251 51 4 1 0 = f41v192 :=
  Jet.Dense.suffix (start := 192) (count := 4) f41q196 f41p192

noncomputable def f41v188 : Nat := sevenBlock! grid021F 6251 51 4 1 188 4 f41v192

private theorem f41p188 : Jet.Dense.pack ((grid021F.drop 188).take 4) 6251 51 4 1 f41v192 = f41v188 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q188 : Jet.Dense.pack (grid021F.drop 188) 6251 51 4 1 0 = f41v188 :=
  Jet.Dense.suffix (start := 188) (count := 4) f41q192 f41p188

noncomputable def f41v184 : Nat := sevenBlock! grid021F 6251 51 4 1 184 4 f41v188

private theorem f41p184 : Jet.Dense.pack ((grid021F.drop 184).take 4) 6251 51 4 1 f41v188 = f41v184 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q184 : Jet.Dense.pack (grid021F.drop 184) 6251 51 4 1 0 = f41v184 :=
  Jet.Dense.suffix (start := 184) (count := 4) f41q188 f41p184

noncomputable def f41v180 : Nat := sevenBlock! grid021F 6251 51 4 1 180 4 f41v184

private theorem f41p180 : Jet.Dense.pack ((grid021F.drop 180).take 4) 6251 51 4 1 f41v184 = f41v180 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q180 : Jet.Dense.pack (grid021F.drop 180) 6251 51 4 1 0 = f41v180 :=
  Jet.Dense.suffix (start := 180) (count := 4) f41q184 f41p180

noncomputable def f41v176 : Nat := sevenBlock! grid021F 6251 51 4 1 176 4 f41v180

private theorem f41p176 : Jet.Dense.pack ((grid021F.drop 176).take 4) 6251 51 4 1 f41v180 = f41v176 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q176 : Jet.Dense.pack (grid021F.drop 176) 6251 51 4 1 0 = f41v176 :=
  Jet.Dense.suffix (start := 176) (count := 4) f41q180 f41p176

noncomputable def f41v172 : Nat := sevenBlock! grid021F 6251 51 4 1 172 4 f41v176

private theorem f41p172 : Jet.Dense.pack ((grid021F.drop 172).take 4) 6251 51 4 1 f41v176 = f41v172 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q172 : Jet.Dense.pack (grid021F.drop 172) 6251 51 4 1 0 = f41v172 :=
  Jet.Dense.suffix (start := 172) (count := 4) f41q176 f41p172

noncomputable def f41v168 : Nat := sevenBlock! grid021F 6251 51 4 1 168 4 f41v172

private theorem f41p168 : Jet.Dense.pack ((grid021F.drop 168).take 4) 6251 51 4 1 f41v172 = f41v168 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q168 : Jet.Dense.pack (grid021F.drop 168) 6251 51 4 1 0 = f41v168 :=
  Jet.Dense.suffix (start := 168) (count := 4) f41q172 f41p168

noncomputable def f41v164 : Nat := sevenBlock! grid021F 6251 51 4 1 164 4 f41v168

private theorem f41p164 : Jet.Dense.pack ((grid021F.drop 164).take 4) 6251 51 4 1 f41v168 = f41v164 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q164 : Jet.Dense.pack (grid021F.drop 164) 6251 51 4 1 0 = f41v164 :=
  Jet.Dense.suffix (start := 164) (count := 4) f41q168 f41p164

noncomputable def f41v160 : Nat := sevenBlock! grid021F 6251 51 4 1 160 4 f41v164

private theorem f41p160 : Jet.Dense.pack ((grid021F.drop 160).take 4) 6251 51 4 1 f41v164 = f41v160 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q160 : Jet.Dense.pack (grid021F.drop 160) 6251 51 4 1 0 = f41v160 :=
  Jet.Dense.suffix (start := 160) (count := 4) f41q164 f41p160

noncomputable def f41v156 : Nat := sevenBlock! grid021F 6251 51 4 1 156 4 f41v160

private theorem f41p156 : Jet.Dense.pack ((grid021F.drop 156).take 4) 6251 51 4 1 f41v160 = f41v156 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q156 : Jet.Dense.pack (grid021F.drop 156) 6251 51 4 1 0 = f41v156 :=
  Jet.Dense.suffix (start := 156) (count := 4) f41q160 f41p156

noncomputable def f41v152 : Nat := sevenBlock! grid021F 6251 51 4 1 152 4 f41v156

private theorem f41p152 : Jet.Dense.pack ((grid021F.drop 152).take 4) 6251 51 4 1 f41v156 = f41v152 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q152 : Jet.Dense.pack (grid021F.drop 152) 6251 51 4 1 0 = f41v152 :=
  Jet.Dense.suffix (start := 152) (count := 4) f41q156 f41p152

noncomputable def f41v148 : Nat := sevenBlock! grid021F 6251 51 4 1 148 4 f41v152

private theorem f41p148 : Jet.Dense.pack ((grid021F.drop 148).take 4) 6251 51 4 1 f41v152 = f41v148 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q148 : Jet.Dense.pack (grid021F.drop 148) 6251 51 4 1 0 = f41v148 :=
  Jet.Dense.suffix (start := 148) (count := 4) f41q152 f41p148

noncomputable def f41v144 : Nat := sevenBlock! grid021F 6251 51 4 1 144 4 f41v148

private theorem f41p144 : Jet.Dense.pack ((grid021F.drop 144).take 4) 6251 51 4 1 f41v148 = f41v144 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q144 : Jet.Dense.pack (grid021F.drop 144) 6251 51 4 1 0 = f41v144 :=
  Jet.Dense.suffix (start := 144) (count := 4) f41q148 f41p144

noncomputable def f41v140 : Nat := sevenBlock! grid021F 6251 51 4 1 140 4 f41v144

private theorem f41p140 : Jet.Dense.pack ((grid021F.drop 140).take 4) 6251 51 4 1 f41v144 = f41v140 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q140 : Jet.Dense.pack (grid021F.drop 140) 6251 51 4 1 0 = f41v140 :=
  Jet.Dense.suffix (start := 140) (count := 4) f41q144 f41p140

noncomputable def f41v136 : Nat := sevenBlock! grid021F 6251 51 4 1 136 4 f41v140

private theorem f41p136 : Jet.Dense.pack ((grid021F.drop 136).take 4) 6251 51 4 1 f41v140 = f41v136 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q136 : Jet.Dense.pack (grid021F.drop 136) 6251 51 4 1 0 = f41v136 :=
  Jet.Dense.suffix (start := 136) (count := 4) f41q140 f41p136

noncomputable def f41v132 : Nat := sevenBlock! grid021F 6251 51 4 1 132 4 f41v136

private theorem f41p132 : Jet.Dense.pack ((grid021F.drop 132).take 4) 6251 51 4 1 f41v136 = f41v132 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q132 : Jet.Dense.pack (grid021F.drop 132) 6251 51 4 1 0 = f41v132 :=
  Jet.Dense.suffix (start := 132) (count := 4) f41q136 f41p132

noncomputable def f41v128 : Nat := sevenBlock! grid021F 6251 51 4 1 128 4 f41v132

private theorem f41p128 : Jet.Dense.pack ((grid021F.drop 128).take 4) 6251 51 4 1 f41v132 = f41v128 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q128 : Jet.Dense.pack (grid021F.drop 128) 6251 51 4 1 0 = f41v128 :=
  Jet.Dense.suffix (start := 128) (count := 4) f41q132 f41p128

noncomputable def f41v124 : Nat := sevenBlock! grid021F 6251 51 4 1 124 4 f41v128

private theorem f41p124 : Jet.Dense.pack ((grid021F.drop 124).take 4) 6251 51 4 1 f41v128 = f41v124 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f41q124 : Jet.Dense.pack (grid021F.drop 124) 6251 51 4 1 0 = f41v124 :=
  Jet.Dense.suffix (start := 124) (count := 4) f41q128 f41p124

end Erdos699.Seven
