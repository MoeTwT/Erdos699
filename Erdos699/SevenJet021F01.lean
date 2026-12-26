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

noncomputable def f01v243 : Nat := sevenBlock! grid021F 6251 35 0 1 243 4 0

private theorem f01q243 : Jet.Dense.pack (grid021F.drop 243) 6251 35 0 1 0 = f01v243 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f01v234 : Nat := sevenBlock! grid021F 6251 35 0 1 234 9 f01v243

private theorem f01p234 : Jet.Dense.pack ((grid021F.drop 234).take 9) 6251 35 0 1 f01v243 = f01v234 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q234 : Jet.Dense.pack (grid021F.drop 234) 6251 35 0 1 0 = f01v234 :=
  Jet.Dense.suffix (start := 234) (count := 9) f01q243 f01p234

noncomputable def f01v225 : Nat := sevenBlock! grid021F 6251 35 0 1 225 9 f01v234

private theorem f01p225 : Jet.Dense.pack ((grid021F.drop 225).take 9) 6251 35 0 1 f01v234 = f01v225 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q225 : Jet.Dense.pack (grid021F.drop 225) 6251 35 0 1 0 = f01v225 :=
  Jet.Dense.suffix (start := 225) (count := 9) f01q234 f01p225

noncomputable def f01v216 : Nat := sevenBlock! grid021F 6251 35 0 1 216 9 f01v225

private theorem f01p216 : Jet.Dense.pack ((grid021F.drop 216).take 9) 6251 35 0 1 f01v225 = f01v216 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q216 : Jet.Dense.pack (grid021F.drop 216) 6251 35 0 1 0 = f01v216 :=
  Jet.Dense.suffix (start := 216) (count := 9) f01q225 f01p216

noncomputable def f01v207 : Nat := sevenBlock! grid021F 6251 35 0 1 207 9 f01v216

private theorem f01p207 : Jet.Dense.pack ((grid021F.drop 207).take 9) 6251 35 0 1 f01v216 = f01v207 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q207 : Jet.Dense.pack (grid021F.drop 207) 6251 35 0 1 0 = f01v207 :=
  Jet.Dense.suffix (start := 207) (count := 9) f01q216 f01p207

noncomputable def f01v198 : Nat := sevenBlock! grid021F 6251 35 0 1 198 9 f01v207

private theorem f01p198 : Jet.Dense.pack ((grid021F.drop 198).take 9) 6251 35 0 1 f01v207 = f01v198 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q198 : Jet.Dense.pack (grid021F.drop 198) 6251 35 0 1 0 = f01v198 :=
  Jet.Dense.suffix (start := 198) (count := 9) f01q207 f01p198

noncomputable def f01v189 : Nat := sevenBlock! grid021F 6251 35 0 1 189 9 f01v198

private theorem f01p189 : Jet.Dense.pack ((grid021F.drop 189).take 9) 6251 35 0 1 f01v198 = f01v189 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q189 : Jet.Dense.pack (grid021F.drop 189) 6251 35 0 1 0 = f01v189 :=
  Jet.Dense.suffix (start := 189) (count := 9) f01q198 f01p189

noncomputable def f01v180 : Nat := sevenBlock! grid021F 6251 35 0 1 180 9 f01v189

private theorem f01p180 : Jet.Dense.pack ((grid021F.drop 180).take 9) 6251 35 0 1 f01v189 = f01v180 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q180 : Jet.Dense.pack (grid021F.drop 180) 6251 35 0 1 0 = f01v180 :=
  Jet.Dense.suffix (start := 180) (count := 9) f01q189 f01p180

noncomputable def f01v171 : Nat := sevenBlock! grid021F 6251 35 0 1 171 9 f01v180

private theorem f01p171 : Jet.Dense.pack ((grid021F.drop 171).take 9) 6251 35 0 1 f01v180 = f01v171 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q171 : Jet.Dense.pack (grid021F.drop 171) 6251 35 0 1 0 = f01v171 :=
  Jet.Dense.suffix (start := 171) (count := 9) f01q180 f01p171

noncomputable def f01v162 : Nat := sevenBlock! grid021F 6251 35 0 1 162 9 f01v171

private theorem f01p162 : Jet.Dense.pack ((grid021F.drop 162).take 9) 6251 35 0 1 f01v171 = f01v162 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q162 : Jet.Dense.pack (grid021F.drop 162) 6251 35 0 1 0 = f01v162 :=
  Jet.Dense.suffix (start := 162) (count := 9) f01q171 f01p162

noncomputable def f01v153 : Nat := sevenBlock! grid021F 6251 35 0 1 153 9 f01v162

private theorem f01p153 : Jet.Dense.pack ((grid021F.drop 153).take 9) 6251 35 0 1 f01v162 = f01v153 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q153 : Jet.Dense.pack (grid021F.drop 153) 6251 35 0 1 0 = f01v153 :=
  Jet.Dense.suffix (start := 153) (count := 9) f01q162 f01p153

noncomputable def f01v144 : Nat := sevenBlock! grid021F 6251 35 0 1 144 9 f01v153

private theorem f01p144 : Jet.Dense.pack ((grid021F.drop 144).take 9) 6251 35 0 1 f01v153 = f01v144 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q144 : Jet.Dense.pack (grid021F.drop 144) 6251 35 0 1 0 = f01v144 :=
  Jet.Dense.suffix (start := 144) (count := 9) f01q153 f01p144

noncomputable def f01v135 : Nat := sevenBlock! grid021F 6251 35 0 1 135 9 f01v144

private theorem f01p135 : Jet.Dense.pack ((grid021F.drop 135).take 9) 6251 35 0 1 f01v144 = f01v135 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q135 : Jet.Dense.pack (grid021F.drop 135) 6251 35 0 1 0 = f01v135 :=
  Jet.Dense.suffix (start := 135) (count := 9) f01q144 f01p135

noncomputable def f01v126 : Nat := sevenBlock! grid021F 6251 35 0 1 126 9 f01v135

private theorem f01p126 : Jet.Dense.pack ((grid021F.drop 126).take 9) 6251 35 0 1 f01v135 = f01v126 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q126 : Jet.Dense.pack (grid021F.drop 126) 6251 35 0 1 0 = f01v126 :=
  Jet.Dense.suffix (start := 126) (count := 9) f01q135 f01p126

noncomputable def f01v117 : Nat := sevenBlock! grid021F 6251 35 0 1 117 9 f01v126

private theorem f01p117 : Jet.Dense.pack ((grid021F.drop 117).take 9) 6251 35 0 1 f01v126 = f01v117 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q117 : Jet.Dense.pack (grid021F.drop 117) 6251 35 0 1 0 = f01v117 :=
  Jet.Dense.suffix (start := 117) (count := 9) f01q126 f01p117

noncomputable def f01v108 : Nat := sevenBlock! grid021F 6251 35 0 1 108 9 f01v117

private theorem f01p108 : Jet.Dense.pack ((grid021F.drop 108).take 9) 6251 35 0 1 f01v117 = f01v108 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q108 : Jet.Dense.pack (grid021F.drop 108) 6251 35 0 1 0 = f01v108 :=
  Jet.Dense.suffix (start := 108) (count := 9) f01q117 f01p108

noncomputable def f01v99 : Nat := sevenBlock! grid021F 6251 35 0 1 99 9 f01v108

private theorem f01p99 : Jet.Dense.pack ((grid021F.drop 99).take 9) 6251 35 0 1 f01v108 = f01v99 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q99 : Jet.Dense.pack (grid021F.drop 99) 6251 35 0 1 0 = f01v99 :=
  Jet.Dense.suffix (start := 99) (count := 9) f01q108 f01p99

noncomputable def f01v90 : Nat := sevenBlock! grid021F 6251 35 0 1 90 9 f01v99

private theorem f01p90 : Jet.Dense.pack ((grid021F.drop 90).take 9) 6251 35 0 1 f01v99 = f01v90 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q90 : Jet.Dense.pack (grid021F.drop 90) 6251 35 0 1 0 = f01v90 :=
  Jet.Dense.suffix (start := 90) (count := 9) f01q99 f01p90

noncomputable def f01v81 : Nat := sevenBlock! grid021F 6251 35 0 1 81 9 f01v90

private theorem f01p81 : Jet.Dense.pack ((grid021F.drop 81).take 9) 6251 35 0 1 f01v90 = f01v81 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q81 : Jet.Dense.pack (grid021F.drop 81) 6251 35 0 1 0 = f01v81 :=
  Jet.Dense.suffix (start := 81) (count := 9) f01q90 f01p81

noncomputable def f01v72 : Nat := sevenBlock! grid021F 6251 35 0 1 72 9 f01v81

private theorem f01p72 : Jet.Dense.pack ((grid021F.drop 72).take 9) 6251 35 0 1 f01v81 = f01v72 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q72 : Jet.Dense.pack (grid021F.drop 72) 6251 35 0 1 0 = f01v72 :=
  Jet.Dense.suffix (start := 72) (count := 9) f01q81 f01p72

noncomputable def f01v63 : Nat := sevenBlock! grid021F 6251 35 0 1 63 9 f01v72

private theorem f01p63 : Jet.Dense.pack ((grid021F.drop 63).take 9) 6251 35 0 1 f01v72 = f01v63 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q63 : Jet.Dense.pack (grid021F.drop 63) 6251 35 0 1 0 = f01v63 :=
  Jet.Dense.suffix (start := 63) (count := 9) f01q72 f01p63

noncomputable def f01v54 : Nat := sevenBlock! grid021F 6251 35 0 1 54 9 f01v63

private theorem f01p54 : Jet.Dense.pack ((grid021F.drop 54).take 9) 6251 35 0 1 f01v63 = f01v54 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q54 : Jet.Dense.pack (grid021F.drop 54) 6251 35 0 1 0 = f01v54 :=
  Jet.Dense.suffix (start := 54) (count := 9) f01q63 f01p54

noncomputable def f01v45 : Nat := sevenBlock! grid021F 6251 35 0 1 45 9 f01v54

private theorem f01p45 : Jet.Dense.pack ((grid021F.drop 45).take 9) 6251 35 0 1 f01v54 = f01v45 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q45 : Jet.Dense.pack (grid021F.drop 45) 6251 35 0 1 0 = f01v45 :=
  Jet.Dense.suffix (start := 45) (count := 9) f01q54 f01p45

noncomputable def f01v36 : Nat := sevenBlock! grid021F 6251 35 0 1 36 9 f01v45

private theorem f01p36 : Jet.Dense.pack ((grid021F.drop 36).take 9) 6251 35 0 1 f01v45 = f01v36 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q36 : Jet.Dense.pack (grid021F.drop 36) 6251 35 0 1 0 = f01v36 :=
  Jet.Dense.suffix (start := 36) (count := 9) f01q45 f01p36

noncomputable def f01v27 : Nat := sevenBlock! grid021F 6251 35 0 1 27 9 f01v36

private theorem f01p27 : Jet.Dense.pack ((grid021F.drop 27).take 9) 6251 35 0 1 f01v36 = f01v27 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q27 : Jet.Dense.pack (grid021F.drop 27) 6251 35 0 1 0 = f01v27 :=
  Jet.Dense.suffix (start := 27) (count := 9) f01q36 f01p27

noncomputable def f01v18 : Nat := sevenBlock! grid021F 6251 35 0 1 18 9 f01v27

private theorem f01p18 : Jet.Dense.pack ((grid021F.drop 18).take 9) 6251 35 0 1 f01v27 = f01v18 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q18 : Jet.Dense.pack (grid021F.drop 18) 6251 35 0 1 0 = f01v18 :=
  Jet.Dense.suffix (start := 18) (count := 9) f01q27 f01p18

noncomputable def f01v9 : Nat := sevenBlock! grid021F 6251 35 0 1 9 9 f01v18

private theorem f01p9 : Jet.Dense.pack ((grid021F.drop 9).take 9) 6251 35 0 1 f01v18 = f01v9 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f01q9 : Jet.Dense.pack (grid021F.drop 9) 6251 35 0 1 0 = f01v9 :=
  Jet.Dense.suffix (start := 9) (count := 9) f01q18 f01p9

private theorem f01p0 : Jet.Dense.pack (grid021F.take 9) 6251 35 0 1 f01v9 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F01 : Jet.Dense.pack grid021F 6251 35 0 1 0 = 0 :=
  Jet.Dense.first (count := 9) f01q9 f01p0

end Erdos699.Seven
