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

noncomputable def f13v244 : Nat := sevenBlock! grid021F 6251 52 1 3 244 3 0

private theorem f13q244 : Jet.Dense.pack (grid021F.drop 244) 6251 52 1 3 0 = f13v244 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f13v240 : Nat := sevenBlock! grid021F 6251 52 1 3 240 4 f13v244

private theorem f13p240 : Jet.Dense.pack ((grid021F.drop 240).take 4) 6251 52 1 3 f13v244 = f13v240 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q240 : Jet.Dense.pack (grid021F.drop 240) 6251 52 1 3 0 = f13v240 :=
  Jet.Dense.suffix (start := 240) (count := 4) f13q244 f13p240

noncomputable def f13v236 : Nat := sevenBlock! grid021F 6251 52 1 3 236 4 f13v240

private theorem f13p236 : Jet.Dense.pack ((grid021F.drop 236).take 4) 6251 52 1 3 f13v240 = f13v236 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q236 : Jet.Dense.pack (grid021F.drop 236) 6251 52 1 3 0 = f13v236 :=
  Jet.Dense.suffix (start := 236) (count := 4) f13q240 f13p236

noncomputable def f13v232 : Nat := sevenBlock! grid021F 6251 52 1 3 232 4 f13v236

private theorem f13p232 : Jet.Dense.pack ((grid021F.drop 232).take 4) 6251 52 1 3 f13v236 = f13v232 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q232 : Jet.Dense.pack (grid021F.drop 232) 6251 52 1 3 0 = f13v232 :=
  Jet.Dense.suffix (start := 232) (count := 4) f13q236 f13p232

noncomputable def f13v228 : Nat := sevenBlock! grid021F 6251 52 1 3 228 4 f13v232

private theorem f13p228 : Jet.Dense.pack ((grid021F.drop 228).take 4) 6251 52 1 3 f13v232 = f13v228 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q228 : Jet.Dense.pack (grid021F.drop 228) 6251 52 1 3 0 = f13v228 :=
  Jet.Dense.suffix (start := 228) (count := 4) f13q232 f13p228

noncomputable def f13v224 : Nat := sevenBlock! grid021F 6251 52 1 3 224 4 f13v228

private theorem f13p224 : Jet.Dense.pack ((grid021F.drop 224).take 4) 6251 52 1 3 f13v228 = f13v224 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q224 : Jet.Dense.pack (grid021F.drop 224) 6251 52 1 3 0 = f13v224 :=
  Jet.Dense.suffix (start := 224) (count := 4) f13q228 f13p224

noncomputable def f13v220 : Nat := sevenBlock! grid021F 6251 52 1 3 220 4 f13v224

private theorem f13p220 : Jet.Dense.pack ((grid021F.drop 220).take 4) 6251 52 1 3 f13v224 = f13v220 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q220 : Jet.Dense.pack (grid021F.drop 220) 6251 52 1 3 0 = f13v220 :=
  Jet.Dense.suffix (start := 220) (count := 4) f13q224 f13p220

noncomputable def f13v216 : Nat := sevenBlock! grid021F 6251 52 1 3 216 4 f13v220

private theorem f13p216 : Jet.Dense.pack ((grid021F.drop 216).take 4) 6251 52 1 3 f13v220 = f13v216 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q216 : Jet.Dense.pack (grid021F.drop 216) 6251 52 1 3 0 = f13v216 :=
  Jet.Dense.suffix (start := 216) (count := 4) f13q220 f13p216

noncomputable def f13v212 : Nat := sevenBlock! grid021F 6251 52 1 3 212 4 f13v216

private theorem f13p212 : Jet.Dense.pack ((grid021F.drop 212).take 4) 6251 52 1 3 f13v216 = f13v212 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q212 : Jet.Dense.pack (grid021F.drop 212) 6251 52 1 3 0 = f13v212 :=
  Jet.Dense.suffix (start := 212) (count := 4) f13q216 f13p212

noncomputable def f13v208 : Nat := sevenBlock! grid021F 6251 52 1 3 208 4 f13v212

private theorem f13p208 : Jet.Dense.pack ((grid021F.drop 208).take 4) 6251 52 1 3 f13v212 = f13v208 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q208 : Jet.Dense.pack (grid021F.drop 208) 6251 52 1 3 0 = f13v208 :=
  Jet.Dense.suffix (start := 208) (count := 4) f13q212 f13p208

noncomputable def f13v204 : Nat := sevenBlock! grid021F 6251 52 1 3 204 4 f13v208

private theorem f13p204 : Jet.Dense.pack ((grid021F.drop 204).take 4) 6251 52 1 3 f13v208 = f13v204 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q204 : Jet.Dense.pack (grid021F.drop 204) 6251 52 1 3 0 = f13v204 :=
  Jet.Dense.suffix (start := 204) (count := 4) f13q208 f13p204

noncomputable def f13v200 : Nat := sevenBlock! grid021F 6251 52 1 3 200 4 f13v204

private theorem f13p200 : Jet.Dense.pack ((grid021F.drop 200).take 4) 6251 52 1 3 f13v204 = f13v200 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q200 : Jet.Dense.pack (grid021F.drop 200) 6251 52 1 3 0 = f13v200 :=
  Jet.Dense.suffix (start := 200) (count := 4) f13q204 f13p200

noncomputable def f13v196 : Nat := sevenBlock! grid021F 6251 52 1 3 196 4 f13v200

private theorem f13p196 : Jet.Dense.pack ((grid021F.drop 196).take 4) 6251 52 1 3 f13v200 = f13v196 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q196 : Jet.Dense.pack (grid021F.drop 196) 6251 52 1 3 0 = f13v196 :=
  Jet.Dense.suffix (start := 196) (count := 4) f13q200 f13p196

noncomputable def f13v192 : Nat := sevenBlock! grid021F 6251 52 1 3 192 4 f13v196

private theorem f13p192 : Jet.Dense.pack ((grid021F.drop 192).take 4) 6251 52 1 3 f13v196 = f13v192 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q192 : Jet.Dense.pack (grid021F.drop 192) 6251 52 1 3 0 = f13v192 :=
  Jet.Dense.suffix (start := 192) (count := 4) f13q196 f13p192

noncomputable def f13v188 : Nat := sevenBlock! grid021F 6251 52 1 3 188 4 f13v192

private theorem f13p188 : Jet.Dense.pack ((grid021F.drop 188).take 4) 6251 52 1 3 f13v192 = f13v188 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q188 : Jet.Dense.pack (grid021F.drop 188) 6251 52 1 3 0 = f13v188 :=
  Jet.Dense.suffix (start := 188) (count := 4) f13q192 f13p188

noncomputable def f13v184 : Nat := sevenBlock! grid021F 6251 52 1 3 184 4 f13v188

private theorem f13p184 : Jet.Dense.pack ((grid021F.drop 184).take 4) 6251 52 1 3 f13v188 = f13v184 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q184 : Jet.Dense.pack (grid021F.drop 184) 6251 52 1 3 0 = f13v184 :=
  Jet.Dense.suffix (start := 184) (count := 4) f13q188 f13p184

noncomputable def f13v180 : Nat := sevenBlock! grid021F 6251 52 1 3 180 4 f13v184

private theorem f13p180 : Jet.Dense.pack ((grid021F.drop 180).take 4) 6251 52 1 3 f13v184 = f13v180 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q180 : Jet.Dense.pack (grid021F.drop 180) 6251 52 1 3 0 = f13v180 :=
  Jet.Dense.suffix (start := 180) (count := 4) f13q184 f13p180

noncomputable def f13v176 : Nat := sevenBlock! grid021F 6251 52 1 3 176 4 f13v180

private theorem f13p176 : Jet.Dense.pack ((grid021F.drop 176).take 4) 6251 52 1 3 f13v180 = f13v176 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q176 : Jet.Dense.pack (grid021F.drop 176) 6251 52 1 3 0 = f13v176 :=
  Jet.Dense.suffix (start := 176) (count := 4) f13q180 f13p176

noncomputable def f13v172 : Nat := sevenBlock! grid021F 6251 52 1 3 172 4 f13v176

private theorem f13p172 : Jet.Dense.pack ((grid021F.drop 172).take 4) 6251 52 1 3 f13v176 = f13v172 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q172 : Jet.Dense.pack (grid021F.drop 172) 6251 52 1 3 0 = f13v172 :=
  Jet.Dense.suffix (start := 172) (count := 4) f13q176 f13p172

noncomputable def f13v168 : Nat := sevenBlock! grid021F 6251 52 1 3 168 4 f13v172

private theorem f13p168 : Jet.Dense.pack ((grid021F.drop 168).take 4) 6251 52 1 3 f13v172 = f13v168 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q168 : Jet.Dense.pack (grid021F.drop 168) 6251 52 1 3 0 = f13v168 :=
  Jet.Dense.suffix (start := 168) (count := 4) f13q172 f13p168

noncomputable def f13v164 : Nat := sevenBlock! grid021F 6251 52 1 3 164 4 f13v168

private theorem f13p164 : Jet.Dense.pack ((grid021F.drop 164).take 4) 6251 52 1 3 f13v168 = f13v164 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q164 : Jet.Dense.pack (grid021F.drop 164) 6251 52 1 3 0 = f13v164 :=
  Jet.Dense.suffix (start := 164) (count := 4) f13q168 f13p164

noncomputable def f13v160 : Nat := sevenBlock! grid021F 6251 52 1 3 160 4 f13v164

private theorem f13p160 : Jet.Dense.pack ((grid021F.drop 160).take 4) 6251 52 1 3 f13v164 = f13v160 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q160 : Jet.Dense.pack (grid021F.drop 160) 6251 52 1 3 0 = f13v160 :=
  Jet.Dense.suffix (start := 160) (count := 4) f13q164 f13p160

noncomputable def f13v156 : Nat := sevenBlock! grid021F 6251 52 1 3 156 4 f13v160

private theorem f13p156 : Jet.Dense.pack ((grid021F.drop 156).take 4) 6251 52 1 3 f13v160 = f13v156 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q156 : Jet.Dense.pack (grid021F.drop 156) 6251 52 1 3 0 = f13v156 :=
  Jet.Dense.suffix (start := 156) (count := 4) f13q160 f13p156

noncomputable def f13v152 : Nat := sevenBlock! grid021F 6251 52 1 3 152 4 f13v156

private theorem f13p152 : Jet.Dense.pack ((grid021F.drop 152).take 4) 6251 52 1 3 f13v156 = f13v152 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q152 : Jet.Dense.pack (grid021F.drop 152) 6251 52 1 3 0 = f13v152 :=
  Jet.Dense.suffix (start := 152) (count := 4) f13q156 f13p152

noncomputable def f13v148 : Nat := sevenBlock! grid021F 6251 52 1 3 148 4 f13v152

private theorem f13p148 : Jet.Dense.pack ((grid021F.drop 148).take 4) 6251 52 1 3 f13v152 = f13v148 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q148 : Jet.Dense.pack (grid021F.drop 148) 6251 52 1 3 0 = f13v148 :=
  Jet.Dense.suffix (start := 148) (count := 4) f13q152 f13p148

noncomputable def f13v144 : Nat := sevenBlock! grid021F 6251 52 1 3 144 4 f13v148

private theorem f13p144 : Jet.Dense.pack ((grid021F.drop 144).take 4) 6251 52 1 3 f13v148 = f13v144 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q144 : Jet.Dense.pack (grid021F.drop 144) 6251 52 1 3 0 = f13v144 :=
  Jet.Dense.suffix (start := 144) (count := 4) f13q148 f13p144

noncomputable def f13v140 : Nat := sevenBlock! grid021F 6251 52 1 3 140 4 f13v144

private theorem f13p140 : Jet.Dense.pack ((grid021F.drop 140).take 4) 6251 52 1 3 f13v144 = f13v140 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q140 : Jet.Dense.pack (grid021F.drop 140) 6251 52 1 3 0 = f13v140 :=
  Jet.Dense.suffix (start := 140) (count := 4) f13q144 f13p140

noncomputable def f13v136 : Nat := sevenBlock! grid021F 6251 52 1 3 136 4 f13v140

private theorem f13p136 : Jet.Dense.pack ((grid021F.drop 136).take 4) 6251 52 1 3 f13v140 = f13v136 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q136 : Jet.Dense.pack (grid021F.drop 136) 6251 52 1 3 0 = f13v136 :=
  Jet.Dense.suffix (start := 136) (count := 4) f13q140 f13p136

noncomputable def f13v132 : Nat := sevenBlock! grid021F 6251 52 1 3 132 4 f13v136

private theorem f13p132 : Jet.Dense.pack ((grid021F.drop 132).take 4) 6251 52 1 3 f13v136 = f13v132 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q132 : Jet.Dense.pack (grid021F.drop 132) 6251 52 1 3 0 = f13v132 :=
  Jet.Dense.suffix (start := 132) (count := 4) f13q136 f13p132

noncomputable def f13v128 : Nat := sevenBlock! grid021F 6251 52 1 3 128 4 f13v132

private theorem f13p128 : Jet.Dense.pack ((grid021F.drop 128).take 4) 6251 52 1 3 f13v132 = f13v128 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q128 : Jet.Dense.pack (grid021F.drop 128) 6251 52 1 3 0 = f13v128 :=
  Jet.Dense.suffix (start := 128) (count := 4) f13q132 f13p128

noncomputable def f13v124 : Nat := sevenBlock! grid021F 6251 52 1 3 124 4 f13v128

private theorem f13p124 : Jet.Dense.pack ((grid021F.drop 124).take 4) 6251 52 1 3 f13v128 = f13v124 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f13q124 : Jet.Dense.pack (grid021F.drop 124) 6251 52 1 3 0 = f13v124 :=
  Jet.Dense.suffix (start := 124) (count := 4) f13q128 f13p124

end Erdos699.Seven
