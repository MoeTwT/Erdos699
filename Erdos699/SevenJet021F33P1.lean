module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F33P0

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f33v204 : Nat := sevenBlock! grid021F 6251 72 3 3 204 2 f33v206

private theorem f33p204 : Jet.Dense.pack ((grid021F.drop 204).take 2) 6251 72 3 3 f33v206 = f33v204 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q204 : Jet.Dense.pack (grid021F.drop 204) 6251 72 3 3 0 = f33v204 :=
  Jet.Dense.suffix (start := 204) (count := 2) f33q206 f33p204

noncomputable def f33v202 : Nat := sevenBlock! grid021F 6251 72 3 3 202 2 f33v204

private theorem f33p202 : Jet.Dense.pack ((grid021F.drop 202).take 2) 6251 72 3 3 f33v204 = f33v202 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q202 : Jet.Dense.pack (grid021F.drop 202) 6251 72 3 3 0 = f33v202 :=
  Jet.Dense.suffix (start := 202) (count := 2) f33q204 f33p202

noncomputable def f33v200 : Nat := sevenBlock! grid021F 6251 72 3 3 200 2 f33v202

private theorem f33p200 : Jet.Dense.pack ((grid021F.drop 200).take 2) 6251 72 3 3 f33v202 = f33v200 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q200 : Jet.Dense.pack (grid021F.drop 200) 6251 72 3 3 0 = f33v200 :=
  Jet.Dense.suffix (start := 200) (count := 2) f33q202 f33p200

noncomputable def f33v198 : Nat := sevenBlock! grid021F 6251 72 3 3 198 2 f33v200

private theorem f33p198 : Jet.Dense.pack ((grid021F.drop 198).take 2) 6251 72 3 3 f33v200 = f33v198 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q198 : Jet.Dense.pack (grid021F.drop 198) 6251 72 3 3 0 = f33v198 :=
  Jet.Dense.suffix (start := 198) (count := 2) f33q200 f33p198

noncomputable def f33v196 : Nat := sevenBlock! grid021F 6251 72 3 3 196 2 f33v198

private theorem f33p196 : Jet.Dense.pack ((grid021F.drop 196).take 2) 6251 72 3 3 f33v198 = f33v196 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q196 : Jet.Dense.pack (grid021F.drop 196) 6251 72 3 3 0 = f33v196 :=
  Jet.Dense.suffix (start := 196) (count := 2) f33q198 f33p196

noncomputable def f33v194 : Nat := sevenBlock! grid021F 6251 72 3 3 194 2 f33v196

private theorem f33p194 : Jet.Dense.pack ((grid021F.drop 194).take 2) 6251 72 3 3 f33v196 = f33v194 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q194 : Jet.Dense.pack (grid021F.drop 194) 6251 72 3 3 0 = f33v194 :=
  Jet.Dense.suffix (start := 194) (count := 2) f33q196 f33p194

noncomputable def f33v192 : Nat := sevenBlock! grid021F 6251 72 3 3 192 2 f33v194

private theorem f33p192 : Jet.Dense.pack ((grid021F.drop 192).take 2) 6251 72 3 3 f33v194 = f33v192 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q192 : Jet.Dense.pack (grid021F.drop 192) 6251 72 3 3 0 = f33v192 :=
  Jet.Dense.suffix (start := 192) (count := 2) f33q194 f33p192

noncomputable def f33v190 : Nat := sevenBlock! grid021F 6251 72 3 3 190 2 f33v192

private theorem f33p190 : Jet.Dense.pack ((grid021F.drop 190).take 2) 6251 72 3 3 f33v192 = f33v190 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q190 : Jet.Dense.pack (grid021F.drop 190) 6251 72 3 3 0 = f33v190 :=
  Jet.Dense.suffix (start := 190) (count := 2) f33q192 f33p190

noncomputable def f33v188 : Nat := sevenBlock! grid021F 6251 72 3 3 188 2 f33v190

private theorem f33p188 : Jet.Dense.pack ((grid021F.drop 188).take 2) 6251 72 3 3 f33v190 = f33v188 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q188 : Jet.Dense.pack (grid021F.drop 188) 6251 72 3 3 0 = f33v188 :=
  Jet.Dense.suffix (start := 188) (count := 2) f33q190 f33p188

noncomputable def f33v186 : Nat := sevenBlock! grid021F 6251 72 3 3 186 2 f33v188

private theorem f33p186 : Jet.Dense.pack ((grid021F.drop 186).take 2) 6251 72 3 3 f33v188 = f33v186 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q186 : Jet.Dense.pack (grid021F.drop 186) 6251 72 3 3 0 = f33v186 :=
  Jet.Dense.suffix (start := 186) (count := 2) f33q188 f33p186

noncomputable def f33v184 : Nat := sevenBlock! grid021F 6251 72 3 3 184 2 f33v186

private theorem f33p184 : Jet.Dense.pack ((grid021F.drop 184).take 2) 6251 72 3 3 f33v186 = f33v184 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q184 : Jet.Dense.pack (grid021F.drop 184) 6251 72 3 3 0 = f33v184 :=
  Jet.Dense.suffix (start := 184) (count := 2) f33q186 f33p184

noncomputable def f33v182 : Nat := sevenBlock! grid021F 6251 72 3 3 182 2 f33v184

private theorem f33p182 : Jet.Dense.pack ((grid021F.drop 182).take 2) 6251 72 3 3 f33v184 = f33v182 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q182 : Jet.Dense.pack (grid021F.drop 182) 6251 72 3 3 0 = f33v182 :=
  Jet.Dense.suffix (start := 182) (count := 2) f33q184 f33p182

noncomputable def f33v180 : Nat := sevenBlock! grid021F 6251 72 3 3 180 2 f33v182

private theorem f33p180 : Jet.Dense.pack ((grid021F.drop 180).take 2) 6251 72 3 3 f33v182 = f33v180 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q180 : Jet.Dense.pack (grid021F.drop 180) 6251 72 3 3 0 = f33v180 :=
  Jet.Dense.suffix (start := 180) (count := 2) f33q182 f33p180

noncomputable def f33v178 : Nat := sevenBlock! grid021F 6251 72 3 3 178 2 f33v180

private theorem f33p178 : Jet.Dense.pack ((grid021F.drop 178).take 2) 6251 72 3 3 f33v180 = f33v178 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q178 : Jet.Dense.pack (grid021F.drop 178) 6251 72 3 3 0 = f33v178 :=
  Jet.Dense.suffix (start := 178) (count := 2) f33q180 f33p178

noncomputable def f33v176 : Nat := sevenBlock! grid021F 6251 72 3 3 176 2 f33v178

private theorem f33p176 : Jet.Dense.pack ((grid021F.drop 176).take 2) 6251 72 3 3 f33v178 = f33v176 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q176 : Jet.Dense.pack (grid021F.drop 176) 6251 72 3 3 0 = f33v176 :=
  Jet.Dense.suffix (start := 176) (count := 2) f33q178 f33p176

noncomputable def f33v174 : Nat := sevenBlock! grid021F 6251 72 3 3 174 2 f33v176

private theorem f33p174 : Jet.Dense.pack ((grid021F.drop 174).take 2) 6251 72 3 3 f33v176 = f33v174 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q174 : Jet.Dense.pack (grid021F.drop 174) 6251 72 3 3 0 = f33v174 :=
  Jet.Dense.suffix (start := 174) (count := 2) f33q176 f33p174

noncomputable def f33v172 : Nat := sevenBlock! grid021F 6251 72 3 3 172 2 f33v174

private theorem f33p172 : Jet.Dense.pack ((grid021F.drop 172).take 2) 6251 72 3 3 f33v174 = f33v172 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q172 : Jet.Dense.pack (grid021F.drop 172) 6251 72 3 3 0 = f33v172 :=
  Jet.Dense.suffix (start := 172) (count := 2) f33q174 f33p172

noncomputable def f33v170 : Nat := sevenBlock! grid021F 6251 72 3 3 170 2 f33v172

private theorem f33p170 : Jet.Dense.pack ((grid021F.drop 170).take 2) 6251 72 3 3 f33v172 = f33v170 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q170 : Jet.Dense.pack (grid021F.drop 170) 6251 72 3 3 0 = f33v170 :=
  Jet.Dense.suffix (start := 170) (count := 2) f33q172 f33p170

noncomputable def f33v168 : Nat := sevenBlock! grid021F 6251 72 3 3 168 2 f33v170

private theorem f33p168 : Jet.Dense.pack ((grid021F.drop 168).take 2) 6251 72 3 3 f33v170 = f33v168 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q168 : Jet.Dense.pack (grid021F.drop 168) 6251 72 3 3 0 = f33v168 :=
  Jet.Dense.suffix (start := 168) (count := 2) f33q170 f33p168

noncomputable def f33v166 : Nat := sevenBlock! grid021F 6251 72 3 3 166 2 f33v168

private theorem f33p166 : Jet.Dense.pack ((grid021F.drop 166).take 2) 6251 72 3 3 f33v168 = f33v166 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q166 : Jet.Dense.pack (grid021F.drop 166) 6251 72 3 3 0 = f33v166 :=
  Jet.Dense.suffix (start := 166) (count := 2) f33q168 f33p166

noncomputable def f33v164 : Nat := sevenBlock! grid021F 6251 72 3 3 164 2 f33v166

private theorem f33p164 : Jet.Dense.pack ((grid021F.drop 164).take 2) 6251 72 3 3 f33v166 = f33v164 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f33q164 : Jet.Dense.pack (grid021F.drop 164) 6251 72 3 3 0 = f33v164 :=
  Jet.Dense.suffix (start := 164) (count := 2) f33q166 f33p164

end Erdos699.Seven
