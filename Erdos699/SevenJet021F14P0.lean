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

noncomputable def f14v244 : Nat := sevenBlock! grid021F 6251 51 1 4 244 3 0

private theorem f14q244 : Jet.Dense.pack (grid021F.drop 244) 6251 51 1 4 0 = f14v244 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f14v240 : Nat := sevenBlock! grid021F 6251 51 1 4 240 4 f14v244

private theorem f14p240 : Jet.Dense.pack ((grid021F.drop 240).take 4) 6251 51 1 4 f14v244 = f14v240 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q240 : Jet.Dense.pack (grid021F.drop 240) 6251 51 1 4 0 = f14v240 :=
  Jet.Dense.suffix (start := 240) (count := 4) f14q244 f14p240

noncomputable def f14v236 : Nat := sevenBlock! grid021F 6251 51 1 4 236 4 f14v240

private theorem f14p236 : Jet.Dense.pack ((grid021F.drop 236).take 4) 6251 51 1 4 f14v240 = f14v236 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q236 : Jet.Dense.pack (grid021F.drop 236) 6251 51 1 4 0 = f14v236 :=
  Jet.Dense.suffix (start := 236) (count := 4) f14q240 f14p236

noncomputable def f14v232 : Nat := sevenBlock! grid021F 6251 51 1 4 232 4 f14v236

private theorem f14p232 : Jet.Dense.pack ((grid021F.drop 232).take 4) 6251 51 1 4 f14v236 = f14v232 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q232 : Jet.Dense.pack (grid021F.drop 232) 6251 51 1 4 0 = f14v232 :=
  Jet.Dense.suffix (start := 232) (count := 4) f14q236 f14p232

noncomputable def f14v228 : Nat := sevenBlock! grid021F 6251 51 1 4 228 4 f14v232

private theorem f14p228 : Jet.Dense.pack ((grid021F.drop 228).take 4) 6251 51 1 4 f14v232 = f14v228 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q228 : Jet.Dense.pack (grid021F.drop 228) 6251 51 1 4 0 = f14v228 :=
  Jet.Dense.suffix (start := 228) (count := 4) f14q232 f14p228

noncomputable def f14v224 : Nat := sevenBlock! grid021F 6251 51 1 4 224 4 f14v228

private theorem f14p224 : Jet.Dense.pack ((grid021F.drop 224).take 4) 6251 51 1 4 f14v228 = f14v224 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q224 : Jet.Dense.pack (grid021F.drop 224) 6251 51 1 4 0 = f14v224 :=
  Jet.Dense.suffix (start := 224) (count := 4) f14q228 f14p224

noncomputable def f14v220 : Nat := sevenBlock! grid021F 6251 51 1 4 220 4 f14v224

private theorem f14p220 : Jet.Dense.pack ((grid021F.drop 220).take 4) 6251 51 1 4 f14v224 = f14v220 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q220 : Jet.Dense.pack (grid021F.drop 220) 6251 51 1 4 0 = f14v220 :=
  Jet.Dense.suffix (start := 220) (count := 4) f14q224 f14p220

noncomputable def f14v216 : Nat := sevenBlock! grid021F 6251 51 1 4 216 4 f14v220

private theorem f14p216 : Jet.Dense.pack ((grid021F.drop 216).take 4) 6251 51 1 4 f14v220 = f14v216 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q216 : Jet.Dense.pack (grid021F.drop 216) 6251 51 1 4 0 = f14v216 :=
  Jet.Dense.suffix (start := 216) (count := 4) f14q220 f14p216

noncomputable def f14v212 : Nat := sevenBlock! grid021F 6251 51 1 4 212 4 f14v216

private theorem f14p212 : Jet.Dense.pack ((grid021F.drop 212).take 4) 6251 51 1 4 f14v216 = f14v212 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q212 : Jet.Dense.pack (grid021F.drop 212) 6251 51 1 4 0 = f14v212 :=
  Jet.Dense.suffix (start := 212) (count := 4) f14q216 f14p212

noncomputable def f14v208 : Nat := sevenBlock! grid021F 6251 51 1 4 208 4 f14v212

private theorem f14p208 : Jet.Dense.pack ((grid021F.drop 208).take 4) 6251 51 1 4 f14v212 = f14v208 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q208 : Jet.Dense.pack (grid021F.drop 208) 6251 51 1 4 0 = f14v208 :=
  Jet.Dense.suffix (start := 208) (count := 4) f14q212 f14p208

noncomputable def f14v204 : Nat := sevenBlock! grid021F 6251 51 1 4 204 4 f14v208

private theorem f14p204 : Jet.Dense.pack ((grid021F.drop 204).take 4) 6251 51 1 4 f14v208 = f14v204 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q204 : Jet.Dense.pack (grid021F.drop 204) 6251 51 1 4 0 = f14v204 :=
  Jet.Dense.suffix (start := 204) (count := 4) f14q208 f14p204

noncomputable def f14v200 : Nat := sevenBlock! grid021F 6251 51 1 4 200 4 f14v204

private theorem f14p200 : Jet.Dense.pack ((grid021F.drop 200).take 4) 6251 51 1 4 f14v204 = f14v200 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q200 : Jet.Dense.pack (grid021F.drop 200) 6251 51 1 4 0 = f14v200 :=
  Jet.Dense.suffix (start := 200) (count := 4) f14q204 f14p200

noncomputable def f14v196 : Nat := sevenBlock! grid021F 6251 51 1 4 196 4 f14v200

private theorem f14p196 : Jet.Dense.pack ((grid021F.drop 196).take 4) 6251 51 1 4 f14v200 = f14v196 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q196 : Jet.Dense.pack (grid021F.drop 196) 6251 51 1 4 0 = f14v196 :=
  Jet.Dense.suffix (start := 196) (count := 4) f14q200 f14p196

noncomputable def f14v192 : Nat := sevenBlock! grid021F 6251 51 1 4 192 4 f14v196

private theorem f14p192 : Jet.Dense.pack ((grid021F.drop 192).take 4) 6251 51 1 4 f14v196 = f14v192 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q192 : Jet.Dense.pack (grid021F.drop 192) 6251 51 1 4 0 = f14v192 :=
  Jet.Dense.suffix (start := 192) (count := 4) f14q196 f14p192

noncomputable def f14v188 : Nat := sevenBlock! grid021F 6251 51 1 4 188 4 f14v192

private theorem f14p188 : Jet.Dense.pack ((grid021F.drop 188).take 4) 6251 51 1 4 f14v192 = f14v188 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q188 : Jet.Dense.pack (grid021F.drop 188) 6251 51 1 4 0 = f14v188 :=
  Jet.Dense.suffix (start := 188) (count := 4) f14q192 f14p188

noncomputable def f14v184 : Nat := sevenBlock! grid021F 6251 51 1 4 184 4 f14v188

private theorem f14p184 : Jet.Dense.pack ((grid021F.drop 184).take 4) 6251 51 1 4 f14v188 = f14v184 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q184 : Jet.Dense.pack (grid021F.drop 184) 6251 51 1 4 0 = f14v184 :=
  Jet.Dense.suffix (start := 184) (count := 4) f14q188 f14p184

noncomputable def f14v180 : Nat := sevenBlock! grid021F 6251 51 1 4 180 4 f14v184

private theorem f14p180 : Jet.Dense.pack ((grid021F.drop 180).take 4) 6251 51 1 4 f14v184 = f14v180 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q180 : Jet.Dense.pack (grid021F.drop 180) 6251 51 1 4 0 = f14v180 :=
  Jet.Dense.suffix (start := 180) (count := 4) f14q184 f14p180

noncomputable def f14v176 : Nat := sevenBlock! grid021F 6251 51 1 4 176 4 f14v180

private theorem f14p176 : Jet.Dense.pack ((grid021F.drop 176).take 4) 6251 51 1 4 f14v180 = f14v176 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q176 : Jet.Dense.pack (grid021F.drop 176) 6251 51 1 4 0 = f14v176 :=
  Jet.Dense.suffix (start := 176) (count := 4) f14q180 f14p176

noncomputable def f14v172 : Nat := sevenBlock! grid021F 6251 51 1 4 172 4 f14v176

private theorem f14p172 : Jet.Dense.pack ((grid021F.drop 172).take 4) 6251 51 1 4 f14v176 = f14v172 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q172 : Jet.Dense.pack (grid021F.drop 172) 6251 51 1 4 0 = f14v172 :=
  Jet.Dense.suffix (start := 172) (count := 4) f14q176 f14p172

noncomputable def f14v168 : Nat := sevenBlock! grid021F 6251 51 1 4 168 4 f14v172

private theorem f14p168 : Jet.Dense.pack ((grid021F.drop 168).take 4) 6251 51 1 4 f14v172 = f14v168 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q168 : Jet.Dense.pack (grid021F.drop 168) 6251 51 1 4 0 = f14v168 :=
  Jet.Dense.suffix (start := 168) (count := 4) f14q172 f14p168

noncomputable def f14v164 : Nat := sevenBlock! grid021F 6251 51 1 4 164 4 f14v168

private theorem f14p164 : Jet.Dense.pack ((grid021F.drop 164).take 4) 6251 51 1 4 f14v168 = f14v164 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q164 : Jet.Dense.pack (grid021F.drop 164) 6251 51 1 4 0 = f14v164 :=
  Jet.Dense.suffix (start := 164) (count := 4) f14q168 f14p164

noncomputable def f14v160 : Nat := sevenBlock! grid021F 6251 51 1 4 160 4 f14v164

private theorem f14p160 : Jet.Dense.pack ((grid021F.drop 160).take 4) 6251 51 1 4 f14v164 = f14v160 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q160 : Jet.Dense.pack (grid021F.drop 160) 6251 51 1 4 0 = f14v160 :=
  Jet.Dense.suffix (start := 160) (count := 4) f14q164 f14p160

noncomputable def f14v156 : Nat := sevenBlock! grid021F 6251 51 1 4 156 4 f14v160

private theorem f14p156 : Jet.Dense.pack ((grid021F.drop 156).take 4) 6251 51 1 4 f14v160 = f14v156 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q156 : Jet.Dense.pack (grid021F.drop 156) 6251 51 1 4 0 = f14v156 :=
  Jet.Dense.suffix (start := 156) (count := 4) f14q160 f14p156

noncomputable def f14v152 : Nat := sevenBlock! grid021F 6251 51 1 4 152 4 f14v156

private theorem f14p152 : Jet.Dense.pack ((grid021F.drop 152).take 4) 6251 51 1 4 f14v156 = f14v152 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q152 : Jet.Dense.pack (grid021F.drop 152) 6251 51 1 4 0 = f14v152 :=
  Jet.Dense.suffix (start := 152) (count := 4) f14q156 f14p152

noncomputable def f14v148 : Nat := sevenBlock! grid021F 6251 51 1 4 148 4 f14v152

private theorem f14p148 : Jet.Dense.pack ((grid021F.drop 148).take 4) 6251 51 1 4 f14v152 = f14v148 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q148 : Jet.Dense.pack (grid021F.drop 148) 6251 51 1 4 0 = f14v148 :=
  Jet.Dense.suffix (start := 148) (count := 4) f14q152 f14p148

noncomputable def f14v144 : Nat := sevenBlock! grid021F 6251 51 1 4 144 4 f14v148

private theorem f14p144 : Jet.Dense.pack ((grid021F.drop 144).take 4) 6251 51 1 4 f14v148 = f14v144 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q144 : Jet.Dense.pack (grid021F.drop 144) 6251 51 1 4 0 = f14v144 :=
  Jet.Dense.suffix (start := 144) (count := 4) f14q148 f14p144

noncomputable def f14v140 : Nat := sevenBlock! grid021F 6251 51 1 4 140 4 f14v144

private theorem f14p140 : Jet.Dense.pack ((grid021F.drop 140).take 4) 6251 51 1 4 f14v144 = f14v140 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q140 : Jet.Dense.pack (grid021F.drop 140) 6251 51 1 4 0 = f14v140 :=
  Jet.Dense.suffix (start := 140) (count := 4) f14q144 f14p140

noncomputable def f14v136 : Nat := sevenBlock! grid021F 6251 51 1 4 136 4 f14v140

private theorem f14p136 : Jet.Dense.pack ((grid021F.drop 136).take 4) 6251 51 1 4 f14v140 = f14v136 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q136 : Jet.Dense.pack (grid021F.drop 136) 6251 51 1 4 0 = f14v136 :=
  Jet.Dense.suffix (start := 136) (count := 4) f14q140 f14p136

noncomputable def f14v132 : Nat := sevenBlock! grid021F 6251 51 1 4 132 4 f14v136

private theorem f14p132 : Jet.Dense.pack ((grid021F.drop 132).take 4) 6251 51 1 4 f14v136 = f14v132 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q132 : Jet.Dense.pack (grid021F.drop 132) 6251 51 1 4 0 = f14v132 :=
  Jet.Dense.suffix (start := 132) (count := 4) f14q136 f14p132

noncomputable def f14v128 : Nat := sevenBlock! grid021F 6251 51 1 4 128 4 f14v132

private theorem f14p128 : Jet.Dense.pack ((grid021F.drop 128).take 4) 6251 51 1 4 f14v132 = f14v128 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q128 : Jet.Dense.pack (grid021F.drop 128) 6251 51 1 4 0 = f14v128 :=
  Jet.Dense.suffix (start := 128) (count := 4) f14q132 f14p128

noncomputable def f14v124 : Nat := sevenBlock! grid021F 6251 51 1 4 124 4 f14v128

private theorem f14p124 : Jet.Dense.pack ((grid021F.drop 124).take 4) 6251 51 1 4 f14v128 = f14v124 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f14q124 : Jet.Dense.pack (grid021F.drop 124) 6251 51 1 4 0 = f14v124 :=
  Jet.Dense.suffix (start := 124) (count := 4) f14q128 f14p124

end Erdos699.Seven
