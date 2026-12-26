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

noncomputable def f04v245 : Nat := sevenBlock! grid021F 6251 48 0 4 245 2 0

private theorem f04q245 : Jet.Dense.pack (grid021F.drop 245) 6251 48 0 4 0 = f04v245 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f04v240 : Nat := sevenBlock! grid021F 6251 48 0 4 240 5 f04v245

private theorem f04p240 : Jet.Dense.pack ((grid021F.drop 240).take 5) 6251 48 0 4 f04v245 = f04v240 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q240 : Jet.Dense.pack (grid021F.drop 240) 6251 48 0 4 0 = f04v240 :=
  Jet.Dense.suffix (start := 240) (count := 5) f04q245 f04p240

noncomputable def f04v235 : Nat := sevenBlock! grid021F 6251 48 0 4 235 5 f04v240

private theorem f04p235 : Jet.Dense.pack ((grid021F.drop 235).take 5) 6251 48 0 4 f04v240 = f04v235 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q235 : Jet.Dense.pack (grid021F.drop 235) 6251 48 0 4 0 = f04v235 :=
  Jet.Dense.suffix (start := 235) (count := 5) f04q240 f04p235

noncomputable def f04v230 : Nat := sevenBlock! grid021F 6251 48 0 4 230 5 f04v235

private theorem f04p230 : Jet.Dense.pack ((grid021F.drop 230).take 5) 6251 48 0 4 f04v235 = f04v230 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q230 : Jet.Dense.pack (grid021F.drop 230) 6251 48 0 4 0 = f04v230 :=
  Jet.Dense.suffix (start := 230) (count := 5) f04q235 f04p230

noncomputable def f04v225 : Nat := sevenBlock! grid021F 6251 48 0 4 225 5 f04v230

private theorem f04p225 : Jet.Dense.pack ((grid021F.drop 225).take 5) 6251 48 0 4 f04v230 = f04v225 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q225 : Jet.Dense.pack (grid021F.drop 225) 6251 48 0 4 0 = f04v225 :=
  Jet.Dense.suffix (start := 225) (count := 5) f04q230 f04p225

noncomputable def f04v220 : Nat := sevenBlock! grid021F 6251 48 0 4 220 5 f04v225

private theorem f04p220 : Jet.Dense.pack ((grid021F.drop 220).take 5) 6251 48 0 4 f04v225 = f04v220 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q220 : Jet.Dense.pack (grid021F.drop 220) 6251 48 0 4 0 = f04v220 :=
  Jet.Dense.suffix (start := 220) (count := 5) f04q225 f04p220

noncomputable def f04v215 : Nat := sevenBlock! grid021F 6251 48 0 4 215 5 f04v220

private theorem f04p215 : Jet.Dense.pack ((grid021F.drop 215).take 5) 6251 48 0 4 f04v220 = f04v215 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q215 : Jet.Dense.pack (grid021F.drop 215) 6251 48 0 4 0 = f04v215 :=
  Jet.Dense.suffix (start := 215) (count := 5) f04q220 f04p215

noncomputable def f04v210 : Nat := sevenBlock! grid021F 6251 48 0 4 210 5 f04v215

private theorem f04p210 : Jet.Dense.pack ((grid021F.drop 210).take 5) 6251 48 0 4 f04v215 = f04v210 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q210 : Jet.Dense.pack (grid021F.drop 210) 6251 48 0 4 0 = f04v210 :=
  Jet.Dense.suffix (start := 210) (count := 5) f04q215 f04p210

noncomputable def f04v205 : Nat := sevenBlock! grid021F 6251 48 0 4 205 5 f04v210

private theorem f04p205 : Jet.Dense.pack ((grid021F.drop 205).take 5) 6251 48 0 4 f04v210 = f04v205 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q205 : Jet.Dense.pack (grid021F.drop 205) 6251 48 0 4 0 = f04v205 :=
  Jet.Dense.suffix (start := 205) (count := 5) f04q210 f04p205

noncomputable def f04v200 : Nat := sevenBlock! grid021F 6251 48 0 4 200 5 f04v205

private theorem f04p200 : Jet.Dense.pack ((grid021F.drop 200).take 5) 6251 48 0 4 f04v205 = f04v200 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q200 : Jet.Dense.pack (grid021F.drop 200) 6251 48 0 4 0 = f04v200 :=
  Jet.Dense.suffix (start := 200) (count := 5) f04q205 f04p200

noncomputable def f04v195 : Nat := sevenBlock! grid021F 6251 48 0 4 195 5 f04v200

private theorem f04p195 : Jet.Dense.pack ((grid021F.drop 195).take 5) 6251 48 0 4 f04v200 = f04v195 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q195 : Jet.Dense.pack (grid021F.drop 195) 6251 48 0 4 0 = f04v195 :=
  Jet.Dense.suffix (start := 195) (count := 5) f04q200 f04p195

noncomputable def f04v190 : Nat := sevenBlock! grid021F 6251 48 0 4 190 5 f04v195

private theorem f04p190 : Jet.Dense.pack ((grid021F.drop 190).take 5) 6251 48 0 4 f04v195 = f04v190 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q190 : Jet.Dense.pack (grid021F.drop 190) 6251 48 0 4 0 = f04v190 :=
  Jet.Dense.suffix (start := 190) (count := 5) f04q195 f04p190

noncomputable def f04v185 : Nat := sevenBlock! grid021F 6251 48 0 4 185 5 f04v190

private theorem f04p185 : Jet.Dense.pack ((grid021F.drop 185).take 5) 6251 48 0 4 f04v190 = f04v185 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q185 : Jet.Dense.pack (grid021F.drop 185) 6251 48 0 4 0 = f04v185 :=
  Jet.Dense.suffix (start := 185) (count := 5) f04q190 f04p185

noncomputable def f04v180 : Nat := sevenBlock! grid021F 6251 48 0 4 180 5 f04v185

private theorem f04p180 : Jet.Dense.pack ((grid021F.drop 180).take 5) 6251 48 0 4 f04v185 = f04v180 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q180 : Jet.Dense.pack (grid021F.drop 180) 6251 48 0 4 0 = f04v180 :=
  Jet.Dense.suffix (start := 180) (count := 5) f04q185 f04p180

noncomputable def f04v175 : Nat := sevenBlock! grid021F 6251 48 0 4 175 5 f04v180

private theorem f04p175 : Jet.Dense.pack ((grid021F.drop 175).take 5) 6251 48 0 4 f04v180 = f04v175 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q175 : Jet.Dense.pack (grid021F.drop 175) 6251 48 0 4 0 = f04v175 :=
  Jet.Dense.suffix (start := 175) (count := 5) f04q180 f04p175

noncomputable def f04v170 : Nat := sevenBlock! grid021F 6251 48 0 4 170 5 f04v175

private theorem f04p170 : Jet.Dense.pack ((grid021F.drop 170).take 5) 6251 48 0 4 f04v175 = f04v170 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q170 : Jet.Dense.pack (grid021F.drop 170) 6251 48 0 4 0 = f04v170 :=
  Jet.Dense.suffix (start := 170) (count := 5) f04q175 f04p170

noncomputable def f04v165 : Nat := sevenBlock! grid021F 6251 48 0 4 165 5 f04v170

private theorem f04p165 : Jet.Dense.pack ((grid021F.drop 165).take 5) 6251 48 0 4 f04v170 = f04v165 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q165 : Jet.Dense.pack (grid021F.drop 165) 6251 48 0 4 0 = f04v165 :=
  Jet.Dense.suffix (start := 165) (count := 5) f04q170 f04p165

noncomputable def f04v160 : Nat := sevenBlock! grid021F 6251 48 0 4 160 5 f04v165

private theorem f04p160 : Jet.Dense.pack ((grid021F.drop 160).take 5) 6251 48 0 4 f04v165 = f04v160 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q160 : Jet.Dense.pack (grid021F.drop 160) 6251 48 0 4 0 = f04v160 :=
  Jet.Dense.suffix (start := 160) (count := 5) f04q165 f04p160

noncomputable def f04v155 : Nat := sevenBlock! grid021F 6251 48 0 4 155 5 f04v160

private theorem f04p155 : Jet.Dense.pack ((grid021F.drop 155).take 5) 6251 48 0 4 f04v160 = f04v155 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q155 : Jet.Dense.pack (grid021F.drop 155) 6251 48 0 4 0 = f04v155 :=
  Jet.Dense.suffix (start := 155) (count := 5) f04q160 f04p155

noncomputable def f04v150 : Nat := sevenBlock! grid021F 6251 48 0 4 150 5 f04v155

private theorem f04p150 : Jet.Dense.pack ((grid021F.drop 150).take 5) 6251 48 0 4 f04v155 = f04v150 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q150 : Jet.Dense.pack (grid021F.drop 150) 6251 48 0 4 0 = f04v150 :=
  Jet.Dense.suffix (start := 150) (count := 5) f04q155 f04p150

noncomputable def f04v145 : Nat := sevenBlock! grid021F 6251 48 0 4 145 5 f04v150

private theorem f04p145 : Jet.Dense.pack ((grid021F.drop 145).take 5) 6251 48 0 4 f04v150 = f04v145 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q145 : Jet.Dense.pack (grid021F.drop 145) 6251 48 0 4 0 = f04v145 :=
  Jet.Dense.suffix (start := 145) (count := 5) f04q150 f04p145

noncomputable def f04v140 : Nat := sevenBlock! grid021F 6251 48 0 4 140 5 f04v145

private theorem f04p140 : Jet.Dense.pack ((grid021F.drop 140).take 5) 6251 48 0 4 f04v145 = f04v140 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q140 : Jet.Dense.pack (grid021F.drop 140) 6251 48 0 4 0 = f04v140 :=
  Jet.Dense.suffix (start := 140) (count := 5) f04q145 f04p140

noncomputable def f04v135 : Nat := sevenBlock! grid021F 6251 48 0 4 135 5 f04v140

private theorem f04p135 : Jet.Dense.pack ((grid021F.drop 135).take 5) 6251 48 0 4 f04v140 = f04v135 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q135 : Jet.Dense.pack (grid021F.drop 135) 6251 48 0 4 0 = f04v135 :=
  Jet.Dense.suffix (start := 135) (count := 5) f04q140 f04p135

noncomputable def f04v130 : Nat := sevenBlock! grid021F 6251 48 0 4 130 5 f04v135

private theorem f04p130 : Jet.Dense.pack ((grid021F.drop 130).take 5) 6251 48 0 4 f04v135 = f04v130 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q130 : Jet.Dense.pack (grid021F.drop 130) 6251 48 0 4 0 = f04v130 :=
  Jet.Dense.suffix (start := 130) (count := 5) f04q135 f04p130

noncomputable def f04v125 : Nat := sevenBlock! grid021F 6251 48 0 4 125 5 f04v130

private theorem f04p125 : Jet.Dense.pack ((grid021F.drop 125).take 5) 6251 48 0 4 f04v130 = f04v125 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q125 : Jet.Dense.pack (grid021F.drop 125) 6251 48 0 4 0 = f04v125 :=
  Jet.Dense.suffix (start := 125) (count := 5) f04q130 f04p125

noncomputable def f04v120 : Nat := sevenBlock! grid021F 6251 48 0 4 120 5 f04v125

private theorem f04p120 : Jet.Dense.pack ((grid021F.drop 120).take 5) 6251 48 0 4 f04v125 = f04v120 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q120 : Jet.Dense.pack (grid021F.drop 120) 6251 48 0 4 0 = f04v120 :=
  Jet.Dense.suffix (start := 120) (count := 5) f04q125 f04p120

noncomputable def f04v115 : Nat := sevenBlock! grid021F 6251 48 0 4 115 5 f04v120

private theorem f04p115 : Jet.Dense.pack ((grid021F.drop 115).take 5) 6251 48 0 4 f04v120 = f04v115 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q115 : Jet.Dense.pack (grid021F.drop 115) 6251 48 0 4 0 = f04v115 :=
  Jet.Dense.suffix (start := 115) (count := 5) f04q120 f04p115

noncomputable def f04v110 : Nat := sevenBlock! grid021F 6251 48 0 4 110 5 f04v115

private theorem f04p110 : Jet.Dense.pack ((grid021F.drop 110).take 5) 6251 48 0 4 f04v115 = f04v110 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q110 : Jet.Dense.pack (grid021F.drop 110) 6251 48 0 4 0 = f04v110 :=
  Jet.Dense.suffix (start := 110) (count := 5) f04q115 f04p110

noncomputable def f04v105 : Nat := sevenBlock! grid021F 6251 48 0 4 105 5 f04v110

private theorem f04p105 : Jet.Dense.pack ((grid021F.drop 105).take 5) 6251 48 0 4 f04v110 = f04v105 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q105 : Jet.Dense.pack (grid021F.drop 105) 6251 48 0 4 0 = f04v105 :=
  Jet.Dense.suffix (start := 105) (count := 5) f04q110 f04p105

noncomputable def f04v100 : Nat := sevenBlock! grid021F 6251 48 0 4 100 5 f04v105

private theorem f04p100 : Jet.Dense.pack ((grid021F.drop 100).take 5) 6251 48 0 4 f04v105 = f04v100 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q100 : Jet.Dense.pack (grid021F.drop 100) 6251 48 0 4 0 = f04v100 :=
  Jet.Dense.suffix (start := 100) (count := 5) f04q105 f04p100

noncomputable def f04v95 : Nat := sevenBlock! grid021F 6251 48 0 4 95 5 f04v100

private theorem f04p95 : Jet.Dense.pack ((grid021F.drop 95).take 5) 6251 48 0 4 f04v100 = f04v95 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q95 : Jet.Dense.pack (grid021F.drop 95) 6251 48 0 4 0 = f04v95 :=
  Jet.Dense.suffix (start := 95) (count := 5) f04q100 f04p95

noncomputable def f04v90 : Nat := sevenBlock! grid021F 6251 48 0 4 90 5 f04v95

private theorem f04p90 : Jet.Dense.pack ((grid021F.drop 90).take 5) 6251 48 0 4 f04v95 = f04v90 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q90 : Jet.Dense.pack (grid021F.drop 90) 6251 48 0 4 0 = f04v90 :=
  Jet.Dense.suffix (start := 90) (count := 5) f04q95 f04p90

noncomputable def f04v85 : Nat := sevenBlock! grid021F 6251 48 0 4 85 5 f04v90

private theorem f04p85 : Jet.Dense.pack ((grid021F.drop 85).take 5) 6251 48 0 4 f04v90 = f04v85 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q85 : Jet.Dense.pack (grid021F.drop 85) 6251 48 0 4 0 = f04v85 :=
  Jet.Dense.suffix (start := 85) (count := 5) f04q90 f04p85

noncomputable def f04v80 : Nat := sevenBlock! grid021F 6251 48 0 4 80 5 f04v85

private theorem f04p80 : Jet.Dense.pack ((grid021F.drop 80).take 5) 6251 48 0 4 f04v85 = f04v80 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q80 : Jet.Dense.pack (grid021F.drop 80) 6251 48 0 4 0 = f04v80 :=
  Jet.Dense.suffix (start := 80) (count := 5) f04q85 f04p80

noncomputable def f04v75 : Nat := sevenBlock! grid021F 6251 48 0 4 75 5 f04v80

private theorem f04p75 : Jet.Dense.pack ((grid021F.drop 75).take 5) 6251 48 0 4 f04v80 = f04v75 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q75 : Jet.Dense.pack (grid021F.drop 75) 6251 48 0 4 0 = f04v75 :=
  Jet.Dense.suffix (start := 75) (count := 5) f04q80 f04p75

noncomputable def f04v70 : Nat := sevenBlock! grid021F 6251 48 0 4 70 5 f04v75

private theorem f04p70 : Jet.Dense.pack ((grid021F.drop 70).take 5) 6251 48 0 4 f04v75 = f04v70 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q70 : Jet.Dense.pack (grid021F.drop 70) 6251 48 0 4 0 = f04v70 :=
  Jet.Dense.suffix (start := 70) (count := 5) f04q75 f04p70

noncomputable def f04v65 : Nat := sevenBlock! grid021F 6251 48 0 4 65 5 f04v70

private theorem f04p65 : Jet.Dense.pack ((grid021F.drop 65).take 5) 6251 48 0 4 f04v70 = f04v65 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q65 : Jet.Dense.pack (grid021F.drop 65) 6251 48 0 4 0 = f04v65 :=
  Jet.Dense.suffix (start := 65) (count := 5) f04q70 f04p65

noncomputable def f04v60 : Nat := sevenBlock! grid021F 6251 48 0 4 60 5 f04v65

private theorem f04p60 : Jet.Dense.pack ((grid021F.drop 60).take 5) 6251 48 0 4 f04v65 = f04v60 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q60 : Jet.Dense.pack (grid021F.drop 60) 6251 48 0 4 0 = f04v60 :=
  Jet.Dense.suffix (start := 60) (count := 5) f04q65 f04p60

noncomputable def f04v55 : Nat := sevenBlock! grid021F 6251 48 0 4 55 5 f04v60

private theorem f04p55 : Jet.Dense.pack ((grid021F.drop 55).take 5) 6251 48 0 4 f04v60 = f04v55 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q55 : Jet.Dense.pack (grid021F.drop 55) 6251 48 0 4 0 = f04v55 :=
  Jet.Dense.suffix (start := 55) (count := 5) f04q60 f04p55

noncomputable def f04v50 : Nat := sevenBlock! grid021F 6251 48 0 4 50 5 f04v55

private theorem f04p50 : Jet.Dense.pack ((grid021F.drop 50).take 5) 6251 48 0 4 f04v55 = f04v50 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q50 : Jet.Dense.pack (grid021F.drop 50) 6251 48 0 4 0 = f04v50 :=
  Jet.Dense.suffix (start := 50) (count := 5) f04q55 f04p50

noncomputable def f04v45 : Nat := sevenBlock! grid021F 6251 48 0 4 45 5 f04v50

private theorem f04p45 : Jet.Dense.pack ((grid021F.drop 45).take 5) 6251 48 0 4 f04v50 = f04v45 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q45 : Jet.Dense.pack (grid021F.drop 45) 6251 48 0 4 0 = f04v45 :=
  Jet.Dense.suffix (start := 45) (count := 5) f04q50 f04p45

noncomputable def f04v40 : Nat := sevenBlock! grid021F 6251 48 0 4 40 5 f04v45

private theorem f04p40 : Jet.Dense.pack ((grid021F.drop 40).take 5) 6251 48 0 4 f04v45 = f04v40 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q40 : Jet.Dense.pack (grid021F.drop 40) 6251 48 0 4 0 = f04v40 :=
  Jet.Dense.suffix (start := 40) (count := 5) f04q45 f04p40

noncomputable def f04v35 : Nat := sevenBlock! grid021F 6251 48 0 4 35 5 f04v40

private theorem f04p35 : Jet.Dense.pack ((grid021F.drop 35).take 5) 6251 48 0 4 f04v40 = f04v35 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q35 : Jet.Dense.pack (grid021F.drop 35) 6251 48 0 4 0 = f04v35 :=
  Jet.Dense.suffix (start := 35) (count := 5) f04q40 f04p35

noncomputable def f04v30 : Nat := sevenBlock! grid021F 6251 48 0 4 30 5 f04v35

private theorem f04p30 : Jet.Dense.pack ((grid021F.drop 30).take 5) 6251 48 0 4 f04v35 = f04v30 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q30 : Jet.Dense.pack (grid021F.drop 30) 6251 48 0 4 0 = f04v30 :=
  Jet.Dense.suffix (start := 30) (count := 5) f04q35 f04p30

noncomputable def f04v25 : Nat := sevenBlock! grid021F 6251 48 0 4 25 5 f04v30

private theorem f04p25 : Jet.Dense.pack ((grid021F.drop 25).take 5) 6251 48 0 4 f04v30 = f04v25 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q25 : Jet.Dense.pack (grid021F.drop 25) 6251 48 0 4 0 = f04v25 :=
  Jet.Dense.suffix (start := 25) (count := 5) f04q30 f04p25

noncomputable def f04v20 : Nat := sevenBlock! grid021F 6251 48 0 4 20 5 f04v25

private theorem f04p20 : Jet.Dense.pack ((grid021F.drop 20).take 5) 6251 48 0 4 f04v25 = f04v20 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q20 : Jet.Dense.pack (grid021F.drop 20) 6251 48 0 4 0 = f04v20 :=
  Jet.Dense.suffix (start := 20) (count := 5) f04q25 f04p20

noncomputable def f04v15 : Nat := sevenBlock! grid021F 6251 48 0 4 15 5 f04v20

private theorem f04p15 : Jet.Dense.pack ((grid021F.drop 15).take 5) 6251 48 0 4 f04v20 = f04v15 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q15 : Jet.Dense.pack (grid021F.drop 15) 6251 48 0 4 0 = f04v15 :=
  Jet.Dense.suffix (start := 15) (count := 5) f04q20 f04p15

noncomputable def f04v10 : Nat := sevenBlock! grid021F 6251 48 0 4 10 5 f04v15

private theorem f04p10 : Jet.Dense.pack ((grid021F.drop 10).take 5) 6251 48 0 4 f04v15 = f04v10 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q10 : Jet.Dense.pack (grid021F.drop 10) 6251 48 0 4 0 = f04v10 :=
  Jet.Dense.suffix (start := 10) (count := 5) f04q15 f04p10

noncomputable def f04v5 : Nat := sevenBlock! grid021F 6251 48 0 4 5 5 f04v10

private theorem f04p5 : Jet.Dense.pack ((grid021F.drop 5).take 5) 6251 48 0 4 f04v10 = f04v5 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f04q5 : Jet.Dense.pack (grid021F.drop 5) 6251 48 0 4 0 = f04v5 :=
  Jet.Dense.suffix (start := 5) (count := 5) f04q10 f04p5

private theorem f04p0 : Jet.Dense.pack (grid021F.take 5) 6251 48 0 4 f04v5 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F04 : Jet.Dense.pack grid021F 6251 48 0 4 0 = 0 :=
  Jet.Dense.first (count := 5) f04q5 f04p0

end Erdos699.Seven
