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

noncomputable def f51v238 : Nat := sevenBlock! grid021F 6251 25 5 1 238 9 0

private theorem f51q238 : Jet.Dense.pack (grid021F.drop 238) 6251 25 5 1 0 = f51v238 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f51v221 : Nat := sevenBlock! grid021F 6251 25 5 1 221 17 f51v238

private theorem f51p221 : Jet.Dense.pack ((grid021F.drop 221).take 17) 6251 25 5 1 f51v238 = f51v221 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f51q221 : Jet.Dense.pack (grid021F.drop 221) 6251 25 5 1 0 = f51v221 :=
  Jet.Dense.suffix (start := 221) (count := 17) f51q238 f51p221

noncomputable def f51v204 : Nat := sevenBlock! grid021F 6251 25 5 1 204 17 f51v221

private theorem f51p204 : Jet.Dense.pack ((grid021F.drop 204).take 17) 6251 25 5 1 f51v221 = f51v204 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f51q204 : Jet.Dense.pack (grid021F.drop 204) 6251 25 5 1 0 = f51v204 :=
  Jet.Dense.suffix (start := 204) (count := 17) f51q221 f51p204

noncomputable def f51v187 : Nat := sevenBlock! grid021F 6251 25 5 1 187 17 f51v204

private theorem f51p187 : Jet.Dense.pack ((grid021F.drop 187).take 17) 6251 25 5 1 f51v204 = f51v187 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f51q187 : Jet.Dense.pack (grid021F.drop 187) 6251 25 5 1 0 = f51v187 :=
  Jet.Dense.suffix (start := 187) (count := 17) f51q204 f51p187

noncomputable def f51v170 : Nat := sevenBlock! grid021F 6251 25 5 1 170 17 f51v187

private theorem f51p170 : Jet.Dense.pack ((grid021F.drop 170).take 17) 6251 25 5 1 f51v187 = f51v170 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f51q170 : Jet.Dense.pack (grid021F.drop 170) 6251 25 5 1 0 = f51v170 :=
  Jet.Dense.suffix (start := 170) (count := 17) f51q187 f51p170

noncomputable def f51v153 : Nat := sevenBlock! grid021F 6251 25 5 1 153 17 f51v170

private theorem f51p153 : Jet.Dense.pack ((grid021F.drop 153).take 17) 6251 25 5 1 f51v170 = f51v153 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f51q153 : Jet.Dense.pack (grid021F.drop 153) 6251 25 5 1 0 = f51v153 :=
  Jet.Dense.suffix (start := 153) (count := 17) f51q170 f51p153

noncomputable def f51v136 : Nat := sevenBlock! grid021F 6251 25 5 1 136 17 f51v153

private theorem f51p136 : Jet.Dense.pack ((grid021F.drop 136).take 17) 6251 25 5 1 f51v153 = f51v136 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f51q136 : Jet.Dense.pack (grid021F.drop 136) 6251 25 5 1 0 = f51v136 :=
  Jet.Dense.suffix (start := 136) (count := 17) f51q153 f51p136

noncomputable def f51v119 : Nat := sevenBlock! grid021F 6251 25 5 1 119 17 f51v136

private theorem f51p119 : Jet.Dense.pack ((grid021F.drop 119).take 17) 6251 25 5 1 f51v136 = f51v119 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f51q119 : Jet.Dense.pack (grid021F.drop 119) 6251 25 5 1 0 = f51v119 :=
  Jet.Dense.suffix (start := 119) (count := 17) f51q136 f51p119

noncomputable def f51v102 : Nat := sevenBlock! grid021F 6251 25 5 1 102 17 f51v119

private theorem f51p102 : Jet.Dense.pack ((grid021F.drop 102).take 17) 6251 25 5 1 f51v119 = f51v102 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f51q102 : Jet.Dense.pack (grid021F.drop 102) 6251 25 5 1 0 = f51v102 :=
  Jet.Dense.suffix (start := 102) (count := 17) f51q119 f51p102

noncomputable def f51v85 : Nat := sevenBlock! grid021F 6251 25 5 1 85 17 f51v102

private theorem f51p85 : Jet.Dense.pack ((grid021F.drop 85).take 17) 6251 25 5 1 f51v102 = f51v85 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f51q85 : Jet.Dense.pack (grid021F.drop 85) 6251 25 5 1 0 = f51v85 :=
  Jet.Dense.suffix (start := 85) (count := 17) f51q102 f51p85

noncomputable def f51v68 : Nat := sevenBlock! grid021F 6251 25 5 1 68 17 f51v85

private theorem f51p68 : Jet.Dense.pack ((grid021F.drop 68).take 17) 6251 25 5 1 f51v85 = f51v68 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f51q68 : Jet.Dense.pack (grid021F.drop 68) 6251 25 5 1 0 = f51v68 :=
  Jet.Dense.suffix (start := 68) (count := 17) f51q85 f51p68

noncomputable def f51v51 : Nat := sevenBlock! grid021F 6251 25 5 1 51 17 f51v68

private theorem f51p51 : Jet.Dense.pack ((grid021F.drop 51).take 17) 6251 25 5 1 f51v68 = f51v51 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f51q51 : Jet.Dense.pack (grid021F.drop 51) 6251 25 5 1 0 = f51v51 :=
  Jet.Dense.suffix (start := 51) (count := 17) f51q68 f51p51

noncomputable def f51v34 : Nat := sevenBlock! grid021F 6251 25 5 1 34 17 f51v51

private theorem f51p34 : Jet.Dense.pack ((grid021F.drop 34).take 17) 6251 25 5 1 f51v51 = f51v34 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f51q34 : Jet.Dense.pack (grid021F.drop 34) 6251 25 5 1 0 = f51v34 :=
  Jet.Dense.suffix (start := 34) (count := 17) f51q51 f51p34

noncomputable def f51v17 : Nat := sevenBlock! grid021F 6251 25 5 1 17 17 f51v34

private theorem f51p17 : Jet.Dense.pack ((grid021F.drop 17).take 17) 6251 25 5 1 f51v34 = f51v17 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f51q17 : Jet.Dense.pack (grid021F.drop 17) 6251 25 5 1 0 = f51v17 :=
  Jet.Dense.suffix (start := 17) (count := 17) f51q34 f51p17

private theorem f51p0 : Jet.Dense.pack (grid021F.take 17) 6251 25 5 1 f51v17 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F51 : Jet.Dense.pack grid021F 6251 25 5 1 0 = 0 :=
  Jet.Dense.first (count := 17) f51q17 f51p0

end Erdos699.Seven
