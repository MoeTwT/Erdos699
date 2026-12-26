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

noncomputable def f50v224 : Nat := sevenBlock! grid021F 6251 16 5 0 224 23 0

private theorem f50q224 : Jet.Dense.pack (grid021F.drop 224) 6251 16 5 0 0 = f50v224 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f50v196 : Nat := sevenBlock! grid021F 6251 16 5 0 196 28 f50v224

private theorem f50p196 : Jet.Dense.pack ((grid021F.drop 196).take 28) 6251 16 5 0 f50v224 = f50v196 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f50q196 : Jet.Dense.pack (grid021F.drop 196) 6251 16 5 0 0 = f50v196 :=
  Jet.Dense.suffix (start := 196) (count := 28) f50q224 f50p196

noncomputable def f50v168 : Nat := sevenBlock! grid021F 6251 16 5 0 168 28 f50v196

private theorem f50p168 : Jet.Dense.pack ((grid021F.drop 168).take 28) 6251 16 5 0 f50v196 = f50v168 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f50q168 : Jet.Dense.pack (grid021F.drop 168) 6251 16 5 0 0 = f50v168 :=
  Jet.Dense.suffix (start := 168) (count := 28) f50q196 f50p168

noncomputable def f50v140 : Nat := sevenBlock! grid021F 6251 16 5 0 140 28 f50v168

private theorem f50p140 : Jet.Dense.pack ((grid021F.drop 140).take 28) 6251 16 5 0 f50v168 = f50v140 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f50q140 : Jet.Dense.pack (grid021F.drop 140) 6251 16 5 0 0 = f50v140 :=
  Jet.Dense.suffix (start := 140) (count := 28) f50q168 f50p140

noncomputable def f50v112 : Nat := sevenBlock! grid021F 6251 16 5 0 112 28 f50v140

private theorem f50p112 : Jet.Dense.pack ((grid021F.drop 112).take 28) 6251 16 5 0 f50v140 = f50v112 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f50q112 : Jet.Dense.pack (grid021F.drop 112) 6251 16 5 0 0 = f50v112 :=
  Jet.Dense.suffix (start := 112) (count := 28) f50q140 f50p112

noncomputable def f50v84 : Nat := sevenBlock! grid021F 6251 16 5 0 84 28 f50v112

private theorem f50p84 : Jet.Dense.pack ((grid021F.drop 84).take 28) 6251 16 5 0 f50v112 = f50v84 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f50q84 : Jet.Dense.pack (grid021F.drop 84) 6251 16 5 0 0 = f50v84 :=
  Jet.Dense.suffix (start := 84) (count := 28) f50q112 f50p84

noncomputable def f50v56 : Nat := sevenBlock! grid021F 6251 16 5 0 56 28 f50v84

private theorem f50p56 : Jet.Dense.pack ((grid021F.drop 56).take 28) 6251 16 5 0 f50v84 = f50v56 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f50q56 : Jet.Dense.pack (grid021F.drop 56) 6251 16 5 0 0 = f50v56 :=
  Jet.Dense.suffix (start := 56) (count := 28) f50q84 f50p56

noncomputable def f50v28 : Nat := sevenBlock! grid021F 6251 16 5 0 28 28 f50v56

private theorem f50p28 : Jet.Dense.pack ((grid021F.drop 28).take 28) 6251 16 5 0 f50v56 = f50v28 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f50q28 : Jet.Dense.pack (grid021F.drop 28) 6251 16 5 0 0 = f50v28 :=
  Jet.Dense.suffix (start := 28) (count := 28) f50q56 f50p28

private theorem f50p0 : Jet.Dense.pack (grid021F.take 28) 6251 16 5 0 f50v28 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F50 : Jet.Dense.pack grid021F 6251 16 5 0 0 = 0 :=
  Jet.Dense.first (count := 28) f50q28 f50p0

end Erdos699.Seven
