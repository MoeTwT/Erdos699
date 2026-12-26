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

noncomputable def f11v234 : Nat := sevenBlock! grid021F 6251 24 1 1 234 13 0

private theorem f11q234 : Jet.Dense.pack (grid021F.drop 234) 6251 24 1 1 0 = f11v234 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f11v216 : Nat := sevenBlock! grid021F 6251 24 1 1 216 18 f11v234

private theorem f11p216 : Jet.Dense.pack ((grid021F.drop 216).take 18) 6251 24 1 1 f11v234 = f11v216 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f11q216 : Jet.Dense.pack (grid021F.drop 216) 6251 24 1 1 0 = f11v216 :=
  Jet.Dense.suffix (start := 216) (count := 18) f11q234 f11p216

noncomputable def f11v198 : Nat := sevenBlock! grid021F 6251 24 1 1 198 18 f11v216

private theorem f11p198 : Jet.Dense.pack ((grid021F.drop 198).take 18) 6251 24 1 1 f11v216 = f11v198 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f11q198 : Jet.Dense.pack (grid021F.drop 198) 6251 24 1 1 0 = f11v198 :=
  Jet.Dense.suffix (start := 198) (count := 18) f11q216 f11p198

noncomputable def f11v180 : Nat := sevenBlock! grid021F 6251 24 1 1 180 18 f11v198

private theorem f11p180 : Jet.Dense.pack ((grid021F.drop 180).take 18) 6251 24 1 1 f11v198 = f11v180 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f11q180 : Jet.Dense.pack (grid021F.drop 180) 6251 24 1 1 0 = f11v180 :=
  Jet.Dense.suffix (start := 180) (count := 18) f11q198 f11p180

noncomputable def f11v162 : Nat := sevenBlock! grid021F 6251 24 1 1 162 18 f11v180

private theorem f11p162 : Jet.Dense.pack ((grid021F.drop 162).take 18) 6251 24 1 1 f11v180 = f11v162 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f11q162 : Jet.Dense.pack (grid021F.drop 162) 6251 24 1 1 0 = f11v162 :=
  Jet.Dense.suffix (start := 162) (count := 18) f11q180 f11p162

noncomputable def f11v144 : Nat := sevenBlock! grid021F 6251 24 1 1 144 18 f11v162

private theorem f11p144 : Jet.Dense.pack ((grid021F.drop 144).take 18) 6251 24 1 1 f11v162 = f11v144 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f11q144 : Jet.Dense.pack (grid021F.drop 144) 6251 24 1 1 0 = f11v144 :=
  Jet.Dense.suffix (start := 144) (count := 18) f11q162 f11p144

noncomputable def f11v126 : Nat := sevenBlock! grid021F 6251 24 1 1 126 18 f11v144

private theorem f11p126 : Jet.Dense.pack ((grid021F.drop 126).take 18) 6251 24 1 1 f11v144 = f11v126 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f11q126 : Jet.Dense.pack (grid021F.drop 126) 6251 24 1 1 0 = f11v126 :=
  Jet.Dense.suffix (start := 126) (count := 18) f11q144 f11p126

noncomputable def f11v108 : Nat := sevenBlock! grid021F 6251 24 1 1 108 18 f11v126

private theorem f11p108 : Jet.Dense.pack ((grid021F.drop 108).take 18) 6251 24 1 1 f11v126 = f11v108 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f11q108 : Jet.Dense.pack (grid021F.drop 108) 6251 24 1 1 0 = f11v108 :=
  Jet.Dense.suffix (start := 108) (count := 18) f11q126 f11p108

noncomputable def f11v90 : Nat := sevenBlock! grid021F 6251 24 1 1 90 18 f11v108

private theorem f11p90 : Jet.Dense.pack ((grid021F.drop 90).take 18) 6251 24 1 1 f11v108 = f11v90 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f11q90 : Jet.Dense.pack (grid021F.drop 90) 6251 24 1 1 0 = f11v90 :=
  Jet.Dense.suffix (start := 90) (count := 18) f11q108 f11p90

noncomputable def f11v72 : Nat := sevenBlock! grid021F 6251 24 1 1 72 18 f11v90

private theorem f11p72 : Jet.Dense.pack ((grid021F.drop 72).take 18) 6251 24 1 1 f11v90 = f11v72 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f11q72 : Jet.Dense.pack (grid021F.drop 72) 6251 24 1 1 0 = f11v72 :=
  Jet.Dense.suffix (start := 72) (count := 18) f11q90 f11p72

noncomputable def f11v54 : Nat := sevenBlock! grid021F 6251 24 1 1 54 18 f11v72

private theorem f11p54 : Jet.Dense.pack ((grid021F.drop 54).take 18) 6251 24 1 1 f11v72 = f11v54 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f11q54 : Jet.Dense.pack (grid021F.drop 54) 6251 24 1 1 0 = f11v54 :=
  Jet.Dense.suffix (start := 54) (count := 18) f11q72 f11p54

noncomputable def f11v36 : Nat := sevenBlock! grid021F 6251 24 1 1 36 18 f11v54

private theorem f11p36 : Jet.Dense.pack ((grid021F.drop 36).take 18) 6251 24 1 1 f11v54 = f11v36 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f11q36 : Jet.Dense.pack (grid021F.drop 36) 6251 24 1 1 0 = f11v36 :=
  Jet.Dense.suffix (start := 36) (count := 18) f11q54 f11p36

noncomputable def f11v18 : Nat := sevenBlock! grid021F 6251 24 1 1 18 18 f11v36

private theorem f11p18 : Jet.Dense.pack ((grid021F.drop 18).take 18) 6251 24 1 1 f11v36 = f11v18 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f11q18 : Jet.Dense.pack (grid021F.drop 18) 6251 24 1 1 0 = f11v18 :=
  Jet.Dense.suffix (start := 18) (count := 18) f11q36 f11p18

private theorem f11p0 : Jet.Dense.pack (grid021F.take 18) 6251 24 1 1 f11v18 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F11 : Jet.Dense.pack grid021F 6251 24 1 1 0 = 0 :=
  Jet.Dense.first (count := 18) f11q18 f11p0

end Erdos699.Seven
