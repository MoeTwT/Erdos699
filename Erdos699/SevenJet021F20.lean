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

noncomputable def f20v238 : Nat := sevenBlock! grid021F 6251 25 2 0 238 9 0

private theorem f20q238 : Jet.Dense.pack (grid021F.drop 238) 6251 25 2 0 0 = f20v238 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f20v221 : Nat := sevenBlock! grid021F 6251 25 2 0 221 17 f20v238

private theorem f20p221 : Jet.Dense.pack ((grid021F.drop 221).take 17) 6251 25 2 0 f20v238 = f20v221 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f20q221 : Jet.Dense.pack (grid021F.drop 221) 6251 25 2 0 0 = f20v221 :=
  Jet.Dense.suffix (start := 221) (count := 17) f20q238 f20p221

noncomputable def f20v204 : Nat := sevenBlock! grid021F 6251 25 2 0 204 17 f20v221

private theorem f20p204 : Jet.Dense.pack ((grid021F.drop 204).take 17) 6251 25 2 0 f20v221 = f20v204 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f20q204 : Jet.Dense.pack (grid021F.drop 204) 6251 25 2 0 0 = f20v204 :=
  Jet.Dense.suffix (start := 204) (count := 17) f20q221 f20p204

noncomputable def f20v187 : Nat := sevenBlock! grid021F 6251 25 2 0 187 17 f20v204

private theorem f20p187 : Jet.Dense.pack ((grid021F.drop 187).take 17) 6251 25 2 0 f20v204 = f20v187 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f20q187 : Jet.Dense.pack (grid021F.drop 187) 6251 25 2 0 0 = f20v187 :=
  Jet.Dense.suffix (start := 187) (count := 17) f20q204 f20p187

noncomputable def f20v170 : Nat := sevenBlock! grid021F 6251 25 2 0 170 17 f20v187

private theorem f20p170 : Jet.Dense.pack ((grid021F.drop 170).take 17) 6251 25 2 0 f20v187 = f20v170 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f20q170 : Jet.Dense.pack (grid021F.drop 170) 6251 25 2 0 0 = f20v170 :=
  Jet.Dense.suffix (start := 170) (count := 17) f20q187 f20p170

noncomputable def f20v153 : Nat := sevenBlock! grid021F 6251 25 2 0 153 17 f20v170

private theorem f20p153 : Jet.Dense.pack ((grid021F.drop 153).take 17) 6251 25 2 0 f20v170 = f20v153 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f20q153 : Jet.Dense.pack (grid021F.drop 153) 6251 25 2 0 0 = f20v153 :=
  Jet.Dense.suffix (start := 153) (count := 17) f20q170 f20p153

noncomputable def f20v136 : Nat := sevenBlock! grid021F 6251 25 2 0 136 17 f20v153

private theorem f20p136 : Jet.Dense.pack ((grid021F.drop 136).take 17) 6251 25 2 0 f20v153 = f20v136 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f20q136 : Jet.Dense.pack (grid021F.drop 136) 6251 25 2 0 0 = f20v136 :=
  Jet.Dense.suffix (start := 136) (count := 17) f20q153 f20p136

noncomputable def f20v119 : Nat := sevenBlock! grid021F 6251 25 2 0 119 17 f20v136

private theorem f20p119 : Jet.Dense.pack ((grid021F.drop 119).take 17) 6251 25 2 0 f20v136 = f20v119 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f20q119 : Jet.Dense.pack (grid021F.drop 119) 6251 25 2 0 0 = f20v119 :=
  Jet.Dense.suffix (start := 119) (count := 17) f20q136 f20p119

noncomputable def f20v102 : Nat := sevenBlock! grid021F 6251 25 2 0 102 17 f20v119

private theorem f20p102 : Jet.Dense.pack ((grid021F.drop 102).take 17) 6251 25 2 0 f20v119 = f20v102 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f20q102 : Jet.Dense.pack (grid021F.drop 102) 6251 25 2 0 0 = f20v102 :=
  Jet.Dense.suffix (start := 102) (count := 17) f20q119 f20p102

noncomputable def f20v85 : Nat := sevenBlock! grid021F 6251 25 2 0 85 17 f20v102

private theorem f20p85 : Jet.Dense.pack ((grid021F.drop 85).take 17) 6251 25 2 0 f20v102 = f20v85 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f20q85 : Jet.Dense.pack (grid021F.drop 85) 6251 25 2 0 0 = f20v85 :=
  Jet.Dense.suffix (start := 85) (count := 17) f20q102 f20p85

noncomputable def f20v68 : Nat := sevenBlock! grid021F 6251 25 2 0 68 17 f20v85

private theorem f20p68 : Jet.Dense.pack ((grid021F.drop 68).take 17) 6251 25 2 0 f20v85 = f20v68 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f20q68 : Jet.Dense.pack (grid021F.drop 68) 6251 25 2 0 0 = f20v68 :=
  Jet.Dense.suffix (start := 68) (count := 17) f20q85 f20p68

noncomputable def f20v51 : Nat := sevenBlock! grid021F 6251 25 2 0 51 17 f20v68

private theorem f20p51 : Jet.Dense.pack ((grid021F.drop 51).take 17) 6251 25 2 0 f20v68 = f20v51 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f20q51 : Jet.Dense.pack (grid021F.drop 51) 6251 25 2 0 0 = f20v51 :=
  Jet.Dense.suffix (start := 51) (count := 17) f20q68 f20p51

noncomputable def f20v34 : Nat := sevenBlock! grid021F 6251 25 2 0 34 17 f20v51

private theorem f20p34 : Jet.Dense.pack ((grid021F.drop 34).take 17) 6251 25 2 0 f20v51 = f20v34 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f20q34 : Jet.Dense.pack (grid021F.drop 34) 6251 25 2 0 0 = f20v34 :=
  Jet.Dense.suffix (start := 34) (count := 17) f20q51 f20p34

noncomputable def f20v17 : Nat := sevenBlock! grid021F 6251 25 2 0 17 17 f20v34

private theorem f20p17 : Jet.Dense.pack ((grid021F.drop 17).take 17) 6251 25 2 0 f20v34 = f20v17 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f20q17 : Jet.Dense.pack (grid021F.drop 17) 6251 25 2 0 0 = f20v17 :=
  Jet.Dense.suffix (start := 17) (count := 17) f20q34 f20p17

private theorem f20p0 : Jet.Dense.pack (grid021F.take 17) 6251 25 2 0 f20v17 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F20 : Jet.Dense.pack grid021F 6251 25 2 0 0 = 0 :=
  Jet.Dense.first (count := 17) f20q17 f20p0

end Erdos699.Seven
