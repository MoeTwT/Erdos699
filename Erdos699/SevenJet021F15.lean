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

noncomputable def f15v238 : Nat := sevenBlock! grid021F 6251 25 1 5 238 9 0

private theorem f15q238 : Jet.Dense.pack (grid021F.drop 238) 6251 25 1 5 0 = f15v238 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f15v221 : Nat := sevenBlock! grid021F 6251 25 1 5 221 17 f15v238

private theorem f15p221 : Jet.Dense.pack ((grid021F.drop 221).take 17) 6251 25 1 5 f15v238 = f15v221 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f15q221 : Jet.Dense.pack (grid021F.drop 221) 6251 25 1 5 0 = f15v221 :=
  Jet.Dense.suffix (start := 221) (count := 17) f15q238 f15p221

noncomputable def f15v204 : Nat := sevenBlock! grid021F 6251 25 1 5 204 17 f15v221

private theorem f15p204 : Jet.Dense.pack ((grid021F.drop 204).take 17) 6251 25 1 5 f15v221 = f15v204 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f15q204 : Jet.Dense.pack (grid021F.drop 204) 6251 25 1 5 0 = f15v204 :=
  Jet.Dense.suffix (start := 204) (count := 17) f15q221 f15p204

noncomputable def f15v187 : Nat := sevenBlock! grid021F 6251 25 1 5 187 17 f15v204

private theorem f15p187 : Jet.Dense.pack ((grid021F.drop 187).take 17) 6251 25 1 5 f15v204 = f15v187 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f15q187 : Jet.Dense.pack (grid021F.drop 187) 6251 25 1 5 0 = f15v187 :=
  Jet.Dense.suffix (start := 187) (count := 17) f15q204 f15p187

noncomputable def f15v170 : Nat := sevenBlock! grid021F 6251 25 1 5 170 17 f15v187

private theorem f15p170 : Jet.Dense.pack ((grid021F.drop 170).take 17) 6251 25 1 5 f15v187 = f15v170 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f15q170 : Jet.Dense.pack (grid021F.drop 170) 6251 25 1 5 0 = f15v170 :=
  Jet.Dense.suffix (start := 170) (count := 17) f15q187 f15p170

noncomputable def f15v153 : Nat := sevenBlock! grid021F 6251 25 1 5 153 17 f15v170

private theorem f15p153 : Jet.Dense.pack ((grid021F.drop 153).take 17) 6251 25 1 5 f15v170 = f15v153 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f15q153 : Jet.Dense.pack (grid021F.drop 153) 6251 25 1 5 0 = f15v153 :=
  Jet.Dense.suffix (start := 153) (count := 17) f15q170 f15p153

noncomputable def f15v136 : Nat := sevenBlock! grid021F 6251 25 1 5 136 17 f15v153

private theorem f15p136 : Jet.Dense.pack ((grid021F.drop 136).take 17) 6251 25 1 5 f15v153 = f15v136 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f15q136 : Jet.Dense.pack (grid021F.drop 136) 6251 25 1 5 0 = f15v136 :=
  Jet.Dense.suffix (start := 136) (count := 17) f15q153 f15p136

noncomputable def f15v119 : Nat := sevenBlock! grid021F 6251 25 1 5 119 17 f15v136

private theorem f15p119 : Jet.Dense.pack ((grid021F.drop 119).take 17) 6251 25 1 5 f15v136 = f15v119 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f15q119 : Jet.Dense.pack (grid021F.drop 119) 6251 25 1 5 0 = f15v119 :=
  Jet.Dense.suffix (start := 119) (count := 17) f15q136 f15p119

noncomputable def f15v102 : Nat := sevenBlock! grid021F 6251 25 1 5 102 17 f15v119

private theorem f15p102 : Jet.Dense.pack ((grid021F.drop 102).take 17) 6251 25 1 5 f15v119 = f15v102 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f15q102 : Jet.Dense.pack (grid021F.drop 102) 6251 25 1 5 0 = f15v102 :=
  Jet.Dense.suffix (start := 102) (count := 17) f15q119 f15p102

noncomputable def f15v85 : Nat := sevenBlock! grid021F 6251 25 1 5 85 17 f15v102

private theorem f15p85 : Jet.Dense.pack ((grid021F.drop 85).take 17) 6251 25 1 5 f15v102 = f15v85 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f15q85 : Jet.Dense.pack (grid021F.drop 85) 6251 25 1 5 0 = f15v85 :=
  Jet.Dense.suffix (start := 85) (count := 17) f15q102 f15p85

noncomputable def f15v68 : Nat := sevenBlock! grid021F 6251 25 1 5 68 17 f15v85

private theorem f15p68 : Jet.Dense.pack ((grid021F.drop 68).take 17) 6251 25 1 5 f15v85 = f15v68 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f15q68 : Jet.Dense.pack (grid021F.drop 68) 6251 25 1 5 0 = f15v68 :=
  Jet.Dense.suffix (start := 68) (count := 17) f15q85 f15p68

noncomputable def f15v51 : Nat := sevenBlock! grid021F 6251 25 1 5 51 17 f15v68

private theorem f15p51 : Jet.Dense.pack ((grid021F.drop 51).take 17) 6251 25 1 5 f15v68 = f15v51 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f15q51 : Jet.Dense.pack (grid021F.drop 51) 6251 25 1 5 0 = f15v51 :=
  Jet.Dense.suffix (start := 51) (count := 17) f15q68 f15p51

noncomputable def f15v34 : Nat := sevenBlock! grid021F 6251 25 1 5 34 17 f15v51

private theorem f15p34 : Jet.Dense.pack ((grid021F.drop 34).take 17) 6251 25 1 5 f15v51 = f15v34 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f15q34 : Jet.Dense.pack (grid021F.drop 34) 6251 25 1 5 0 = f15v34 :=
  Jet.Dense.suffix (start := 34) (count := 17) f15q51 f15p34

noncomputable def f15v17 : Nat := sevenBlock! grid021F 6251 25 1 5 17 17 f15v34

private theorem f15p17 : Jet.Dense.pack ((grid021F.drop 17).take 17) 6251 25 1 5 f15v34 = f15v17 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f15q17 : Jet.Dense.pack (grid021F.drop 17) 6251 25 1 5 0 = f15v17 :=
  Jet.Dense.suffix (start := 17) (count := 17) f15q34 f15p17

private theorem f15p0 : Jet.Dense.pack (grid021F.take 17) 6251 25 1 5 f15v17 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F15 : Jet.Dense.pack grid021F 6251 25 1 5 0 = 0 :=
  Jet.Dense.first (count := 17) f15q17 f15p0

end Erdos699.Seven
