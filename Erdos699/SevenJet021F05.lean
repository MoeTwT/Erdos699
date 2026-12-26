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

noncomputable def f05v224 : Nat := sevenBlock! grid021F 6251 16 0 5 224 23 0

private theorem f05q224 : Jet.Dense.pack (grid021F.drop 224) 6251 16 0 5 0 = f05v224 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f05v196 : Nat := sevenBlock! grid021F 6251 16 0 5 196 28 f05v224

private theorem f05p196 : Jet.Dense.pack ((grid021F.drop 196).take 28) 6251 16 0 5 f05v224 = f05v196 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f05q196 : Jet.Dense.pack (grid021F.drop 196) 6251 16 0 5 0 = f05v196 :=
  Jet.Dense.suffix (start := 196) (count := 28) f05q224 f05p196

noncomputable def f05v168 : Nat := sevenBlock! grid021F 6251 16 0 5 168 28 f05v196

private theorem f05p168 : Jet.Dense.pack ((grid021F.drop 168).take 28) 6251 16 0 5 f05v196 = f05v168 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f05q168 : Jet.Dense.pack (grid021F.drop 168) 6251 16 0 5 0 = f05v168 :=
  Jet.Dense.suffix (start := 168) (count := 28) f05q196 f05p168

noncomputable def f05v140 : Nat := sevenBlock! grid021F 6251 16 0 5 140 28 f05v168

private theorem f05p140 : Jet.Dense.pack ((grid021F.drop 140).take 28) 6251 16 0 5 f05v168 = f05v140 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f05q140 : Jet.Dense.pack (grid021F.drop 140) 6251 16 0 5 0 = f05v140 :=
  Jet.Dense.suffix (start := 140) (count := 28) f05q168 f05p140

noncomputable def f05v112 : Nat := sevenBlock! grid021F 6251 16 0 5 112 28 f05v140

private theorem f05p112 : Jet.Dense.pack ((grid021F.drop 112).take 28) 6251 16 0 5 f05v140 = f05v112 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f05q112 : Jet.Dense.pack (grid021F.drop 112) 6251 16 0 5 0 = f05v112 :=
  Jet.Dense.suffix (start := 112) (count := 28) f05q140 f05p112

noncomputable def f05v84 : Nat := sevenBlock! grid021F 6251 16 0 5 84 28 f05v112

private theorem f05p84 : Jet.Dense.pack ((grid021F.drop 84).take 28) 6251 16 0 5 f05v112 = f05v84 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f05q84 : Jet.Dense.pack (grid021F.drop 84) 6251 16 0 5 0 = f05v84 :=
  Jet.Dense.suffix (start := 84) (count := 28) f05q112 f05p84

noncomputable def f05v56 : Nat := sevenBlock! grid021F 6251 16 0 5 56 28 f05v84

private theorem f05p56 : Jet.Dense.pack ((grid021F.drop 56).take 28) 6251 16 0 5 f05v84 = f05v56 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f05q56 : Jet.Dense.pack (grid021F.drop 56) 6251 16 0 5 0 = f05v56 :=
  Jet.Dense.suffix (start := 56) (count := 28) f05q84 f05p56

noncomputable def f05v28 : Nat := sevenBlock! grid021F 6251 16 0 5 28 28 f05v56

private theorem f05p28 : Jet.Dense.pack ((grid021F.drop 28).take 28) 6251 16 0 5 f05v56 = f05v28 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f05q28 : Jet.Dense.pack (grid021F.drop 28) 6251 16 0 5 0 = f05v28 :=
  Jet.Dense.suffix (start := 28) (count := 28) f05q56 f05p28

private theorem f05p0 : Jet.Dense.pack (grid021F.take 28) 6251 16 0 5 f05v28 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F05 : Jet.Dense.pack grid021F 6251 16 0 5 0 = 0 :=
  Jet.Dense.first (count := 28) f05q28 f05p0

end Erdos699.Seven
