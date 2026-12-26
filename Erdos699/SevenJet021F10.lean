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

noncomputable def f10v243 : Nat := sevenBlock! grid021F 6251 35 1 0 243 4 0

private theorem f10q243 : Jet.Dense.pack (grid021F.drop 243) 6251 35 1 0 0 = f10v243 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f10v234 : Nat := sevenBlock! grid021F 6251 35 1 0 234 9 f10v243

private theorem f10p234 : Jet.Dense.pack ((grid021F.drop 234).take 9) 6251 35 1 0 f10v243 = f10v234 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q234 : Jet.Dense.pack (grid021F.drop 234) 6251 35 1 0 0 = f10v234 :=
  Jet.Dense.suffix (start := 234) (count := 9) f10q243 f10p234

noncomputable def f10v225 : Nat := sevenBlock! grid021F 6251 35 1 0 225 9 f10v234

private theorem f10p225 : Jet.Dense.pack ((grid021F.drop 225).take 9) 6251 35 1 0 f10v234 = f10v225 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q225 : Jet.Dense.pack (grid021F.drop 225) 6251 35 1 0 0 = f10v225 :=
  Jet.Dense.suffix (start := 225) (count := 9) f10q234 f10p225

noncomputable def f10v216 : Nat := sevenBlock! grid021F 6251 35 1 0 216 9 f10v225

private theorem f10p216 : Jet.Dense.pack ((grid021F.drop 216).take 9) 6251 35 1 0 f10v225 = f10v216 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q216 : Jet.Dense.pack (grid021F.drop 216) 6251 35 1 0 0 = f10v216 :=
  Jet.Dense.suffix (start := 216) (count := 9) f10q225 f10p216

noncomputable def f10v207 : Nat := sevenBlock! grid021F 6251 35 1 0 207 9 f10v216

private theorem f10p207 : Jet.Dense.pack ((grid021F.drop 207).take 9) 6251 35 1 0 f10v216 = f10v207 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q207 : Jet.Dense.pack (grid021F.drop 207) 6251 35 1 0 0 = f10v207 :=
  Jet.Dense.suffix (start := 207) (count := 9) f10q216 f10p207

noncomputable def f10v198 : Nat := sevenBlock! grid021F 6251 35 1 0 198 9 f10v207

private theorem f10p198 : Jet.Dense.pack ((grid021F.drop 198).take 9) 6251 35 1 0 f10v207 = f10v198 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q198 : Jet.Dense.pack (grid021F.drop 198) 6251 35 1 0 0 = f10v198 :=
  Jet.Dense.suffix (start := 198) (count := 9) f10q207 f10p198

noncomputable def f10v189 : Nat := sevenBlock! grid021F 6251 35 1 0 189 9 f10v198

private theorem f10p189 : Jet.Dense.pack ((grid021F.drop 189).take 9) 6251 35 1 0 f10v198 = f10v189 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q189 : Jet.Dense.pack (grid021F.drop 189) 6251 35 1 0 0 = f10v189 :=
  Jet.Dense.suffix (start := 189) (count := 9) f10q198 f10p189

noncomputable def f10v180 : Nat := sevenBlock! grid021F 6251 35 1 0 180 9 f10v189

private theorem f10p180 : Jet.Dense.pack ((grid021F.drop 180).take 9) 6251 35 1 0 f10v189 = f10v180 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q180 : Jet.Dense.pack (grid021F.drop 180) 6251 35 1 0 0 = f10v180 :=
  Jet.Dense.suffix (start := 180) (count := 9) f10q189 f10p180

noncomputable def f10v171 : Nat := sevenBlock! grid021F 6251 35 1 0 171 9 f10v180

private theorem f10p171 : Jet.Dense.pack ((grid021F.drop 171).take 9) 6251 35 1 0 f10v180 = f10v171 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q171 : Jet.Dense.pack (grid021F.drop 171) 6251 35 1 0 0 = f10v171 :=
  Jet.Dense.suffix (start := 171) (count := 9) f10q180 f10p171

noncomputable def f10v162 : Nat := sevenBlock! grid021F 6251 35 1 0 162 9 f10v171

private theorem f10p162 : Jet.Dense.pack ((grid021F.drop 162).take 9) 6251 35 1 0 f10v171 = f10v162 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q162 : Jet.Dense.pack (grid021F.drop 162) 6251 35 1 0 0 = f10v162 :=
  Jet.Dense.suffix (start := 162) (count := 9) f10q171 f10p162

noncomputable def f10v153 : Nat := sevenBlock! grid021F 6251 35 1 0 153 9 f10v162

private theorem f10p153 : Jet.Dense.pack ((grid021F.drop 153).take 9) 6251 35 1 0 f10v162 = f10v153 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q153 : Jet.Dense.pack (grid021F.drop 153) 6251 35 1 0 0 = f10v153 :=
  Jet.Dense.suffix (start := 153) (count := 9) f10q162 f10p153

noncomputable def f10v144 : Nat := sevenBlock! grid021F 6251 35 1 0 144 9 f10v153

private theorem f10p144 : Jet.Dense.pack ((grid021F.drop 144).take 9) 6251 35 1 0 f10v153 = f10v144 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q144 : Jet.Dense.pack (grid021F.drop 144) 6251 35 1 0 0 = f10v144 :=
  Jet.Dense.suffix (start := 144) (count := 9) f10q153 f10p144

noncomputable def f10v135 : Nat := sevenBlock! grid021F 6251 35 1 0 135 9 f10v144

private theorem f10p135 : Jet.Dense.pack ((grid021F.drop 135).take 9) 6251 35 1 0 f10v144 = f10v135 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q135 : Jet.Dense.pack (grid021F.drop 135) 6251 35 1 0 0 = f10v135 :=
  Jet.Dense.suffix (start := 135) (count := 9) f10q144 f10p135

noncomputable def f10v126 : Nat := sevenBlock! grid021F 6251 35 1 0 126 9 f10v135

private theorem f10p126 : Jet.Dense.pack ((grid021F.drop 126).take 9) 6251 35 1 0 f10v135 = f10v126 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q126 : Jet.Dense.pack (grid021F.drop 126) 6251 35 1 0 0 = f10v126 :=
  Jet.Dense.suffix (start := 126) (count := 9) f10q135 f10p126

noncomputable def f10v117 : Nat := sevenBlock! grid021F 6251 35 1 0 117 9 f10v126

private theorem f10p117 : Jet.Dense.pack ((grid021F.drop 117).take 9) 6251 35 1 0 f10v126 = f10v117 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q117 : Jet.Dense.pack (grid021F.drop 117) 6251 35 1 0 0 = f10v117 :=
  Jet.Dense.suffix (start := 117) (count := 9) f10q126 f10p117

noncomputable def f10v108 : Nat := sevenBlock! grid021F 6251 35 1 0 108 9 f10v117

private theorem f10p108 : Jet.Dense.pack ((grid021F.drop 108).take 9) 6251 35 1 0 f10v117 = f10v108 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q108 : Jet.Dense.pack (grid021F.drop 108) 6251 35 1 0 0 = f10v108 :=
  Jet.Dense.suffix (start := 108) (count := 9) f10q117 f10p108

noncomputable def f10v99 : Nat := sevenBlock! grid021F 6251 35 1 0 99 9 f10v108

private theorem f10p99 : Jet.Dense.pack ((grid021F.drop 99).take 9) 6251 35 1 0 f10v108 = f10v99 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q99 : Jet.Dense.pack (grid021F.drop 99) 6251 35 1 0 0 = f10v99 :=
  Jet.Dense.suffix (start := 99) (count := 9) f10q108 f10p99

noncomputable def f10v90 : Nat := sevenBlock! grid021F 6251 35 1 0 90 9 f10v99

private theorem f10p90 : Jet.Dense.pack ((grid021F.drop 90).take 9) 6251 35 1 0 f10v99 = f10v90 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q90 : Jet.Dense.pack (grid021F.drop 90) 6251 35 1 0 0 = f10v90 :=
  Jet.Dense.suffix (start := 90) (count := 9) f10q99 f10p90

noncomputable def f10v81 : Nat := sevenBlock! grid021F 6251 35 1 0 81 9 f10v90

private theorem f10p81 : Jet.Dense.pack ((grid021F.drop 81).take 9) 6251 35 1 0 f10v90 = f10v81 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q81 : Jet.Dense.pack (grid021F.drop 81) 6251 35 1 0 0 = f10v81 :=
  Jet.Dense.suffix (start := 81) (count := 9) f10q90 f10p81

noncomputable def f10v72 : Nat := sevenBlock! grid021F 6251 35 1 0 72 9 f10v81

private theorem f10p72 : Jet.Dense.pack ((grid021F.drop 72).take 9) 6251 35 1 0 f10v81 = f10v72 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q72 : Jet.Dense.pack (grid021F.drop 72) 6251 35 1 0 0 = f10v72 :=
  Jet.Dense.suffix (start := 72) (count := 9) f10q81 f10p72

noncomputable def f10v63 : Nat := sevenBlock! grid021F 6251 35 1 0 63 9 f10v72

private theorem f10p63 : Jet.Dense.pack ((grid021F.drop 63).take 9) 6251 35 1 0 f10v72 = f10v63 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q63 : Jet.Dense.pack (grid021F.drop 63) 6251 35 1 0 0 = f10v63 :=
  Jet.Dense.suffix (start := 63) (count := 9) f10q72 f10p63

noncomputable def f10v54 : Nat := sevenBlock! grid021F 6251 35 1 0 54 9 f10v63

private theorem f10p54 : Jet.Dense.pack ((grid021F.drop 54).take 9) 6251 35 1 0 f10v63 = f10v54 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q54 : Jet.Dense.pack (grid021F.drop 54) 6251 35 1 0 0 = f10v54 :=
  Jet.Dense.suffix (start := 54) (count := 9) f10q63 f10p54

noncomputable def f10v45 : Nat := sevenBlock! grid021F 6251 35 1 0 45 9 f10v54

private theorem f10p45 : Jet.Dense.pack ((grid021F.drop 45).take 9) 6251 35 1 0 f10v54 = f10v45 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q45 : Jet.Dense.pack (grid021F.drop 45) 6251 35 1 0 0 = f10v45 :=
  Jet.Dense.suffix (start := 45) (count := 9) f10q54 f10p45

noncomputable def f10v36 : Nat := sevenBlock! grid021F 6251 35 1 0 36 9 f10v45

private theorem f10p36 : Jet.Dense.pack ((grid021F.drop 36).take 9) 6251 35 1 0 f10v45 = f10v36 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q36 : Jet.Dense.pack (grid021F.drop 36) 6251 35 1 0 0 = f10v36 :=
  Jet.Dense.suffix (start := 36) (count := 9) f10q45 f10p36

noncomputable def f10v27 : Nat := sevenBlock! grid021F 6251 35 1 0 27 9 f10v36

private theorem f10p27 : Jet.Dense.pack ((grid021F.drop 27).take 9) 6251 35 1 0 f10v36 = f10v27 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q27 : Jet.Dense.pack (grid021F.drop 27) 6251 35 1 0 0 = f10v27 :=
  Jet.Dense.suffix (start := 27) (count := 9) f10q36 f10p27

noncomputable def f10v18 : Nat := sevenBlock! grid021F 6251 35 1 0 18 9 f10v27

private theorem f10p18 : Jet.Dense.pack ((grid021F.drop 18).take 9) 6251 35 1 0 f10v27 = f10v18 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q18 : Jet.Dense.pack (grid021F.drop 18) 6251 35 1 0 0 = f10v18 :=
  Jet.Dense.suffix (start := 18) (count := 9) f10q27 f10p18

noncomputable def f10v9 : Nat := sevenBlock! grid021F 6251 35 1 0 9 9 f10v18

private theorem f10p9 : Jet.Dense.pack ((grid021F.drop 9).take 9) 6251 35 1 0 f10v18 = f10v9 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f10q9 : Jet.Dense.pack (grid021F.drop 9) 6251 35 1 0 0 = f10v9 :=
  Jet.Dense.suffix (start := 9) (count := 9) f10q18 f10p9

private theorem f10p0 : Jet.Dense.pack (grid021F.take 9) 6251 35 1 0 f10v9 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F10 : Jet.Dense.pack grid021F 6251 35 1 0 0 = 0 :=
  Jet.Dense.first (count := 9) f10q9 f10p0

end Erdos699.Seven
