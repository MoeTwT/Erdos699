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

noncomputable def f02v238 : Nat := sevenBlock! grid021F 6251 25 0 2 238 9 0

private theorem f02q238 : Jet.Dense.pack (grid021F.drop 238) 6251 25 0 2 0 = f02v238 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f02v221 : Nat := sevenBlock! grid021F 6251 25 0 2 221 17 f02v238

private theorem f02p221 : Jet.Dense.pack ((grid021F.drop 221).take 17) 6251 25 0 2 f02v238 = f02v221 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f02q221 : Jet.Dense.pack (grid021F.drop 221) 6251 25 0 2 0 = f02v221 :=
  Jet.Dense.suffix (start := 221) (count := 17) f02q238 f02p221

noncomputable def f02v204 : Nat := sevenBlock! grid021F 6251 25 0 2 204 17 f02v221

private theorem f02p204 : Jet.Dense.pack ((grid021F.drop 204).take 17) 6251 25 0 2 f02v221 = f02v204 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f02q204 : Jet.Dense.pack (grid021F.drop 204) 6251 25 0 2 0 = f02v204 :=
  Jet.Dense.suffix (start := 204) (count := 17) f02q221 f02p204

noncomputable def f02v187 : Nat := sevenBlock! grid021F 6251 25 0 2 187 17 f02v204

private theorem f02p187 : Jet.Dense.pack ((grid021F.drop 187).take 17) 6251 25 0 2 f02v204 = f02v187 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f02q187 : Jet.Dense.pack (grid021F.drop 187) 6251 25 0 2 0 = f02v187 :=
  Jet.Dense.suffix (start := 187) (count := 17) f02q204 f02p187

noncomputable def f02v170 : Nat := sevenBlock! grid021F 6251 25 0 2 170 17 f02v187

private theorem f02p170 : Jet.Dense.pack ((grid021F.drop 170).take 17) 6251 25 0 2 f02v187 = f02v170 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f02q170 : Jet.Dense.pack (grid021F.drop 170) 6251 25 0 2 0 = f02v170 :=
  Jet.Dense.suffix (start := 170) (count := 17) f02q187 f02p170

noncomputable def f02v153 : Nat := sevenBlock! grid021F 6251 25 0 2 153 17 f02v170

private theorem f02p153 : Jet.Dense.pack ((grid021F.drop 153).take 17) 6251 25 0 2 f02v170 = f02v153 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f02q153 : Jet.Dense.pack (grid021F.drop 153) 6251 25 0 2 0 = f02v153 :=
  Jet.Dense.suffix (start := 153) (count := 17) f02q170 f02p153

noncomputable def f02v136 : Nat := sevenBlock! grid021F 6251 25 0 2 136 17 f02v153

private theorem f02p136 : Jet.Dense.pack ((grid021F.drop 136).take 17) 6251 25 0 2 f02v153 = f02v136 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f02q136 : Jet.Dense.pack (grid021F.drop 136) 6251 25 0 2 0 = f02v136 :=
  Jet.Dense.suffix (start := 136) (count := 17) f02q153 f02p136

noncomputable def f02v119 : Nat := sevenBlock! grid021F 6251 25 0 2 119 17 f02v136

private theorem f02p119 : Jet.Dense.pack ((grid021F.drop 119).take 17) 6251 25 0 2 f02v136 = f02v119 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f02q119 : Jet.Dense.pack (grid021F.drop 119) 6251 25 0 2 0 = f02v119 :=
  Jet.Dense.suffix (start := 119) (count := 17) f02q136 f02p119

noncomputable def f02v102 : Nat := sevenBlock! grid021F 6251 25 0 2 102 17 f02v119

private theorem f02p102 : Jet.Dense.pack ((grid021F.drop 102).take 17) 6251 25 0 2 f02v119 = f02v102 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f02q102 : Jet.Dense.pack (grid021F.drop 102) 6251 25 0 2 0 = f02v102 :=
  Jet.Dense.suffix (start := 102) (count := 17) f02q119 f02p102

noncomputable def f02v85 : Nat := sevenBlock! grid021F 6251 25 0 2 85 17 f02v102

private theorem f02p85 : Jet.Dense.pack ((grid021F.drop 85).take 17) 6251 25 0 2 f02v102 = f02v85 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f02q85 : Jet.Dense.pack (grid021F.drop 85) 6251 25 0 2 0 = f02v85 :=
  Jet.Dense.suffix (start := 85) (count := 17) f02q102 f02p85

noncomputable def f02v68 : Nat := sevenBlock! grid021F 6251 25 0 2 68 17 f02v85

private theorem f02p68 : Jet.Dense.pack ((grid021F.drop 68).take 17) 6251 25 0 2 f02v85 = f02v68 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f02q68 : Jet.Dense.pack (grid021F.drop 68) 6251 25 0 2 0 = f02v68 :=
  Jet.Dense.suffix (start := 68) (count := 17) f02q85 f02p68

noncomputable def f02v51 : Nat := sevenBlock! grid021F 6251 25 0 2 51 17 f02v68

private theorem f02p51 : Jet.Dense.pack ((grid021F.drop 51).take 17) 6251 25 0 2 f02v68 = f02v51 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f02q51 : Jet.Dense.pack (grid021F.drop 51) 6251 25 0 2 0 = f02v51 :=
  Jet.Dense.suffix (start := 51) (count := 17) f02q68 f02p51

noncomputable def f02v34 : Nat := sevenBlock! grid021F 6251 25 0 2 34 17 f02v51

private theorem f02p34 : Jet.Dense.pack ((grid021F.drop 34).take 17) 6251 25 0 2 f02v51 = f02v34 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f02q34 : Jet.Dense.pack (grid021F.drop 34) 6251 25 0 2 0 = f02v34 :=
  Jet.Dense.suffix (start := 34) (count := 17) f02q51 f02p34

noncomputable def f02v17 : Nat := sevenBlock! grid021F 6251 25 0 2 17 17 f02v34

private theorem f02p17 : Jet.Dense.pack ((grid021F.drop 17).take 17) 6251 25 0 2 f02v34 = f02v17 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f02q17 : Jet.Dense.pack (grid021F.drop 17) 6251 25 0 2 0 = f02v17 :=
  Jet.Dense.suffix (start := 17) (count := 17) f02q34 f02p17

private theorem f02p0 : Jet.Dense.pack (grid021F.take 17) 6251 25 0 2 f02v17 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F02 : Jet.Dense.pack grid021F 6251 25 0 2 0 = 0 :=
  Jet.Dense.first (count := 17) f02q17 f02p0

end Erdos699.Seven
