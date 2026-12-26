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

noncomputable def f31v244 : Nat := sevenBlock! grid021F 6251 52 3 1 244 3 0

private theorem f31q244 : Jet.Dense.pack (grid021F.drop 244) 6251 52 3 1 0 = f31v244 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f31v240 : Nat := sevenBlock! grid021F 6251 52 3 1 240 4 f31v244

private theorem f31p240 : Jet.Dense.pack ((grid021F.drop 240).take 4) 6251 52 3 1 f31v244 = f31v240 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q240 : Jet.Dense.pack (grid021F.drop 240) 6251 52 3 1 0 = f31v240 :=
  Jet.Dense.suffix (start := 240) (count := 4) f31q244 f31p240

noncomputable def f31v236 : Nat := sevenBlock! grid021F 6251 52 3 1 236 4 f31v240

private theorem f31p236 : Jet.Dense.pack ((grid021F.drop 236).take 4) 6251 52 3 1 f31v240 = f31v236 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q236 : Jet.Dense.pack (grid021F.drop 236) 6251 52 3 1 0 = f31v236 :=
  Jet.Dense.suffix (start := 236) (count := 4) f31q240 f31p236

noncomputable def f31v232 : Nat := sevenBlock! grid021F 6251 52 3 1 232 4 f31v236

private theorem f31p232 : Jet.Dense.pack ((grid021F.drop 232).take 4) 6251 52 3 1 f31v236 = f31v232 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q232 : Jet.Dense.pack (grid021F.drop 232) 6251 52 3 1 0 = f31v232 :=
  Jet.Dense.suffix (start := 232) (count := 4) f31q236 f31p232

noncomputable def f31v228 : Nat := sevenBlock! grid021F 6251 52 3 1 228 4 f31v232

private theorem f31p228 : Jet.Dense.pack ((grid021F.drop 228).take 4) 6251 52 3 1 f31v232 = f31v228 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q228 : Jet.Dense.pack (grid021F.drop 228) 6251 52 3 1 0 = f31v228 :=
  Jet.Dense.suffix (start := 228) (count := 4) f31q232 f31p228

noncomputable def f31v224 : Nat := sevenBlock! grid021F 6251 52 3 1 224 4 f31v228

private theorem f31p224 : Jet.Dense.pack ((grid021F.drop 224).take 4) 6251 52 3 1 f31v228 = f31v224 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q224 : Jet.Dense.pack (grid021F.drop 224) 6251 52 3 1 0 = f31v224 :=
  Jet.Dense.suffix (start := 224) (count := 4) f31q228 f31p224

noncomputable def f31v220 : Nat := sevenBlock! grid021F 6251 52 3 1 220 4 f31v224

private theorem f31p220 : Jet.Dense.pack ((grid021F.drop 220).take 4) 6251 52 3 1 f31v224 = f31v220 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q220 : Jet.Dense.pack (grid021F.drop 220) 6251 52 3 1 0 = f31v220 :=
  Jet.Dense.suffix (start := 220) (count := 4) f31q224 f31p220

noncomputable def f31v216 : Nat := sevenBlock! grid021F 6251 52 3 1 216 4 f31v220

private theorem f31p216 : Jet.Dense.pack ((grid021F.drop 216).take 4) 6251 52 3 1 f31v220 = f31v216 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q216 : Jet.Dense.pack (grid021F.drop 216) 6251 52 3 1 0 = f31v216 :=
  Jet.Dense.suffix (start := 216) (count := 4) f31q220 f31p216

noncomputable def f31v212 : Nat := sevenBlock! grid021F 6251 52 3 1 212 4 f31v216

private theorem f31p212 : Jet.Dense.pack ((grid021F.drop 212).take 4) 6251 52 3 1 f31v216 = f31v212 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q212 : Jet.Dense.pack (grid021F.drop 212) 6251 52 3 1 0 = f31v212 :=
  Jet.Dense.suffix (start := 212) (count := 4) f31q216 f31p212

noncomputable def f31v208 : Nat := sevenBlock! grid021F 6251 52 3 1 208 4 f31v212

private theorem f31p208 : Jet.Dense.pack ((grid021F.drop 208).take 4) 6251 52 3 1 f31v212 = f31v208 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q208 : Jet.Dense.pack (grid021F.drop 208) 6251 52 3 1 0 = f31v208 :=
  Jet.Dense.suffix (start := 208) (count := 4) f31q212 f31p208

noncomputable def f31v204 : Nat := sevenBlock! grid021F 6251 52 3 1 204 4 f31v208

private theorem f31p204 : Jet.Dense.pack ((grid021F.drop 204).take 4) 6251 52 3 1 f31v208 = f31v204 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q204 : Jet.Dense.pack (grid021F.drop 204) 6251 52 3 1 0 = f31v204 :=
  Jet.Dense.suffix (start := 204) (count := 4) f31q208 f31p204

noncomputable def f31v200 : Nat := sevenBlock! grid021F 6251 52 3 1 200 4 f31v204

private theorem f31p200 : Jet.Dense.pack ((grid021F.drop 200).take 4) 6251 52 3 1 f31v204 = f31v200 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q200 : Jet.Dense.pack (grid021F.drop 200) 6251 52 3 1 0 = f31v200 :=
  Jet.Dense.suffix (start := 200) (count := 4) f31q204 f31p200

noncomputable def f31v196 : Nat := sevenBlock! grid021F 6251 52 3 1 196 4 f31v200

private theorem f31p196 : Jet.Dense.pack ((grid021F.drop 196).take 4) 6251 52 3 1 f31v200 = f31v196 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q196 : Jet.Dense.pack (grid021F.drop 196) 6251 52 3 1 0 = f31v196 :=
  Jet.Dense.suffix (start := 196) (count := 4) f31q200 f31p196

noncomputable def f31v192 : Nat := sevenBlock! grid021F 6251 52 3 1 192 4 f31v196

private theorem f31p192 : Jet.Dense.pack ((grid021F.drop 192).take 4) 6251 52 3 1 f31v196 = f31v192 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q192 : Jet.Dense.pack (grid021F.drop 192) 6251 52 3 1 0 = f31v192 :=
  Jet.Dense.suffix (start := 192) (count := 4) f31q196 f31p192

noncomputable def f31v188 : Nat := sevenBlock! grid021F 6251 52 3 1 188 4 f31v192

private theorem f31p188 : Jet.Dense.pack ((grid021F.drop 188).take 4) 6251 52 3 1 f31v192 = f31v188 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q188 : Jet.Dense.pack (grid021F.drop 188) 6251 52 3 1 0 = f31v188 :=
  Jet.Dense.suffix (start := 188) (count := 4) f31q192 f31p188

noncomputable def f31v184 : Nat := sevenBlock! grid021F 6251 52 3 1 184 4 f31v188

private theorem f31p184 : Jet.Dense.pack ((grid021F.drop 184).take 4) 6251 52 3 1 f31v188 = f31v184 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q184 : Jet.Dense.pack (grid021F.drop 184) 6251 52 3 1 0 = f31v184 :=
  Jet.Dense.suffix (start := 184) (count := 4) f31q188 f31p184

noncomputable def f31v180 : Nat := sevenBlock! grid021F 6251 52 3 1 180 4 f31v184

private theorem f31p180 : Jet.Dense.pack ((grid021F.drop 180).take 4) 6251 52 3 1 f31v184 = f31v180 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q180 : Jet.Dense.pack (grid021F.drop 180) 6251 52 3 1 0 = f31v180 :=
  Jet.Dense.suffix (start := 180) (count := 4) f31q184 f31p180

noncomputable def f31v176 : Nat := sevenBlock! grid021F 6251 52 3 1 176 4 f31v180

private theorem f31p176 : Jet.Dense.pack ((grid021F.drop 176).take 4) 6251 52 3 1 f31v180 = f31v176 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q176 : Jet.Dense.pack (grid021F.drop 176) 6251 52 3 1 0 = f31v176 :=
  Jet.Dense.suffix (start := 176) (count := 4) f31q180 f31p176

noncomputable def f31v172 : Nat := sevenBlock! grid021F 6251 52 3 1 172 4 f31v176

private theorem f31p172 : Jet.Dense.pack ((grid021F.drop 172).take 4) 6251 52 3 1 f31v176 = f31v172 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q172 : Jet.Dense.pack (grid021F.drop 172) 6251 52 3 1 0 = f31v172 :=
  Jet.Dense.suffix (start := 172) (count := 4) f31q176 f31p172

noncomputable def f31v168 : Nat := sevenBlock! grid021F 6251 52 3 1 168 4 f31v172

private theorem f31p168 : Jet.Dense.pack ((grid021F.drop 168).take 4) 6251 52 3 1 f31v172 = f31v168 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q168 : Jet.Dense.pack (grid021F.drop 168) 6251 52 3 1 0 = f31v168 :=
  Jet.Dense.suffix (start := 168) (count := 4) f31q172 f31p168

noncomputable def f31v164 : Nat := sevenBlock! grid021F 6251 52 3 1 164 4 f31v168

private theorem f31p164 : Jet.Dense.pack ((grid021F.drop 164).take 4) 6251 52 3 1 f31v168 = f31v164 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q164 : Jet.Dense.pack (grid021F.drop 164) 6251 52 3 1 0 = f31v164 :=
  Jet.Dense.suffix (start := 164) (count := 4) f31q168 f31p164

noncomputable def f31v160 : Nat := sevenBlock! grid021F 6251 52 3 1 160 4 f31v164

private theorem f31p160 : Jet.Dense.pack ((grid021F.drop 160).take 4) 6251 52 3 1 f31v164 = f31v160 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q160 : Jet.Dense.pack (grid021F.drop 160) 6251 52 3 1 0 = f31v160 :=
  Jet.Dense.suffix (start := 160) (count := 4) f31q164 f31p160

noncomputable def f31v156 : Nat := sevenBlock! grid021F 6251 52 3 1 156 4 f31v160

private theorem f31p156 : Jet.Dense.pack ((grid021F.drop 156).take 4) 6251 52 3 1 f31v160 = f31v156 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q156 : Jet.Dense.pack (grid021F.drop 156) 6251 52 3 1 0 = f31v156 :=
  Jet.Dense.suffix (start := 156) (count := 4) f31q160 f31p156

noncomputable def f31v152 : Nat := sevenBlock! grid021F 6251 52 3 1 152 4 f31v156

private theorem f31p152 : Jet.Dense.pack ((grid021F.drop 152).take 4) 6251 52 3 1 f31v156 = f31v152 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q152 : Jet.Dense.pack (grid021F.drop 152) 6251 52 3 1 0 = f31v152 :=
  Jet.Dense.suffix (start := 152) (count := 4) f31q156 f31p152

noncomputable def f31v148 : Nat := sevenBlock! grid021F 6251 52 3 1 148 4 f31v152

private theorem f31p148 : Jet.Dense.pack ((grid021F.drop 148).take 4) 6251 52 3 1 f31v152 = f31v148 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q148 : Jet.Dense.pack (grid021F.drop 148) 6251 52 3 1 0 = f31v148 :=
  Jet.Dense.suffix (start := 148) (count := 4) f31q152 f31p148

noncomputable def f31v144 : Nat := sevenBlock! grid021F 6251 52 3 1 144 4 f31v148

private theorem f31p144 : Jet.Dense.pack ((grid021F.drop 144).take 4) 6251 52 3 1 f31v148 = f31v144 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q144 : Jet.Dense.pack (grid021F.drop 144) 6251 52 3 1 0 = f31v144 :=
  Jet.Dense.suffix (start := 144) (count := 4) f31q148 f31p144

noncomputable def f31v140 : Nat := sevenBlock! grid021F 6251 52 3 1 140 4 f31v144

private theorem f31p140 : Jet.Dense.pack ((grid021F.drop 140).take 4) 6251 52 3 1 f31v144 = f31v140 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q140 : Jet.Dense.pack (grid021F.drop 140) 6251 52 3 1 0 = f31v140 :=
  Jet.Dense.suffix (start := 140) (count := 4) f31q144 f31p140

noncomputable def f31v136 : Nat := sevenBlock! grid021F 6251 52 3 1 136 4 f31v140

private theorem f31p136 : Jet.Dense.pack ((grid021F.drop 136).take 4) 6251 52 3 1 f31v140 = f31v136 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q136 : Jet.Dense.pack (grid021F.drop 136) 6251 52 3 1 0 = f31v136 :=
  Jet.Dense.suffix (start := 136) (count := 4) f31q140 f31p136

noncomputable def f31v132 : Nat := sevenBlock! grid021F 6251 52 3 1 132 4 f31v136

private theorem f31p132 : Jet.Dense.pack ((grid021F.drop 132).take 4) 6251 52 3 1 f31v136 = f31v132 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q132 : Jet.Dense.pack (grid021F.drop 132) 6251 52 3 1 0 = f31v132 :=
  Jet.Dense.suffix (start := 132) (count := 4) f31q136 f31p132

noncomputable def f31v128 : Nat := sevenBlock! grid021F 6251 52 3 1 128 4 f31v132

private theorem f31p128 : Jet.Dense.pack ((grid021F.drop 128).take 4) 6251 52 3 1 f31v132 = f31v128 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q128 : Jet.Dense.pack (grid021F.drop 128) 6251 52 3 1 0 = f31v128 :=
  Jet.Dense.suffix (start := 128) (count := 4) f31q132 f31p128

noncomputable def f31v124 : Nat := sevenBlock! grid021F 6251 52 3 1 124 4 f31v128

private theorem f31p124 : Jet.Dense.pack ((grid021F.drop 124).take 4) 6251 52 3 1 f31v128 = f31v124 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f31q124 : Jet.Dense.pack (grid021F.drop 124) 6251 52 3 1 0 = f31v124 :=
  Jet.Dense.suffix (start := 124) (count := 4) f31q128 f31p124

end Erdos699.Seven
