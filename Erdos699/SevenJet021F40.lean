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

noncomputable def f40v245 : Nat := sevenBlock! grid021F 6251 48 4 0 245 2 0

private theorem f40q245 : Jet.Dense.pack (grid021F.drop 245) 6251 48 4 0 0 = f40v245 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f40v240 : Nat := sevenBlock! grid021F 6251 48 4 0 240 5 f40v245

private theorem f40p240 : Jet.Dense.pack ((grid021F.drop 240).take 5) 6251 48 4 0 f40v245 = f40v240 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q240 : Jet.Dense.pack (grid021F.drop 240) 6251 48 4 0 0 = f40v240 :=
  Jet.Dense.suffix (start := 240) (count := 5) f40q245 f40p240

noncomputable def f40v235 : Nat := sevenBlock! grid021F 6251 48 4 0 235 5 f40v240

private theorem f40p235 : Jet.Dense.pack ((grid021F.drop 235).take 5) 6251 48 4 0 f40v240 = f40v235 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q235 : Jet.Dense.pack (grid021F.drop 235) 6251 48 4 0 0 = f40v235 :=
  Jet.Dense.suffix (start := 235) (count := 5) f40q240 f40p235

noncomputable def f40v230 : Nat := sevenBlock! grid021F 6251 48 4 0 230 5 f40v235

private theorem f40p230 : Jet.Dense.pack ((grid021F.drop 230).take 5) 6251 48 4 0 f40v235 = f40v230 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q230 : Jet.Dense.pack (grid021F.drop 230) 6251 48 4 0 0 = f40v230 :=
  Jet.Dense.suffix (start := 230) (count := 5) f40q235 f40p230

noncomputable def f40v225 : Nat := sevenBlock! grid021F 6251 48 4 0 225 5 f40v230

private theorem f40p225 : Jet.Dense.pack ((grid021F.drop 225).take 5) 6251 48 4 0 f40v230 = f40v225 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q225 : Jet.Dense.pack (grid021F.drop 225) 6251 48 4 0 0 = f40v225 :=
  Jet.Dense.suffix (start := 225) (count := 5) f40q230 f40p225

noncomputable def f40v220 : Nat := sevenBlock! grid021F 6251 48 4 0 220 5 f40v225

private theorem f40p220 : Jet.Dense.pack ((grid021F.drop 220).take 5) 6251 48 4 0 f40v225 = f40v220 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q220 : Jet.Dense.pack (grid021F.drop 220) 6251 48 4 0 0 = f40v220 :=
  Jet.Dense.suffix (start := 220) (count := 5) f40q225 f40p220

noncomputable def f40v215 : Nat := sevenBlock! grid021F 6251 48 4 0 215 5 f40v220

private theorem f40p215 : Jet.Dense.pack ((grid021F.drop 215).take 5) 6251 48 4 0 f40v220 = f40v215 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q215 : Jet.Dense.pack (grid021F.drop 215) 6251 48 4 0 0 = f40v215 :=
  Jet.Dense.suffix (start := 215) (count := 5) f40q220 f40p215

noncomputable def f40v210 : Nat := sevenBlock! grid021F 6251 48 4 0 210 5 f40v215

private theorem f40p210 : Jet.Dense.pack ((grid021F.drop 210).take 5) 6251 48 4 0 f40v215 = f40v210 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q210 : Jet.Dense.pack (grid021F.drop 210) 6251 48 4 0 0 = f40v210 :=
  Jet.Dense.suffix (start := 210) (count := 5) f40q215 f40p210

noncomputable def f40v205 : Nat := sevenBlock! grid021F 6251 48 4 0 205 5 f40v210

private theorem f40p205 : Jet.Dense.pack ((grid021F.drop 205).take 5) 6251 48 4 0 f40v210 = f40v205 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q205 : Jet.Dense.pack (grid021F.drop 205) 6251 48 4 0 0 = f40v205 :=
  Jet.Dense.suffix (start := 205) (count := 5) f40q210 f40p205

noncomputable def f40v200 : Nat := sevenBlock! grid021F 6251 48 4 0 200 5 f40v205

private theorem f40p200 : Jet.Dense.pack ((grid021F.drop 200).take 5) 6251 48 4 0 f40v205 = f40v200 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q200 : Jet.Dense.pack (grid021F.drop 200) 6251 48 4 0 0 = f40v200 :=
  Jet.Dense.suffix (start := 200) (count := 5) f40q205 f40p200

noncomputable def f40v195 : Nat := sevenBlock! grid021F 6251 48 4 0 195 5 f40v200

private theorem f40p195 : Jet.Dense.pack ((grid021F.drop 195).take 5) 6251 48 4 0 f40v200 = f40v195 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q195 : Jet.Dense.pack (grid021F.drop 195) 6251 48 4 0 0 = f40v195 :=
  Jet.Dense.suffix (start := 195) (count := 5) f40q200 f40p195

noncomputable def f40v190 : Nat := sevenBlock! grid021F 6251 48 4 0 190 5 f40v195

private theorem f40p190 : Jet.Dense.pack ((grid021F.drop 190).take 5) 6251 48 4 0 f40v195 = f40v190 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q190 : Jet.Dense.pack (grid021F.drop 190) 6251 48 4 0 0 = f40v190 :=
  Jet.Dense.suffix (start := 190) (count := 5) f40q195 f40p190

noncomputable def f40v185 : Nat := sevenBlock! grid021F 6251 48 4 0 185 5 f40v190

private theorem f40p185 : Jet.Dense.pack ((grid021F.drop 185).take 5) 6251 48 4 0 f40v190 = f40v185 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q185 : Jet.Dense.pack (grid021F.drop 185) 6251 48 4 0 0 = f40v185 :=
  Jet.Dense.suffix (start := 185) (count := 5) f40q190 f40p185

noncomputable def f40v180 : Nat := sevenBlock! grid021F 6251 48 4 0 180 5 f40v185

private theorem f40p180 : Jet.Dense.pack ((grid021F.drop 180).take 5) 6251 48 4 0 f40v185 = f40v180 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q180 : Jet.Dense.pack (grid021F.drop 180) 6251 48 4 0 0 = f40v180 :=
  Jet.Dense.suffix (start := 180) (count := 5) f40q185 f40p180

noncomputable def f40v175 : Nat := sevenBlock! grid021F 6251 48 4 0 175 5 f40v180

private theorem f40p175 : Jet.Dense.pack ((grid021F.drop 175).take 5) 6251 48 4 0 f40v180 = f40v175 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q175 : Jet.Dense.pack (grid021F.drop 175) 6251 48 4 0 0 = f40v175 :=
  Jet.Dense.suffix (start := 175) (count := 5) f40q180 f40p175

noncomputable def f40v170 : Nat := sevenBlock! grid021F 6251 48 4 0 170 5 f40v175

private theorem f40p170 : Jet.Dense.pack ((grid021F.drop 170).take 5) 6251 48 4 0 f40v175 = f40v170 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q170 : Jet.Dense.pack (grid021F.drop 170) 6251 48 4 0 0 = f40v170 :=
  Jet.Dense.suffix (start := 170) (count := 5) f40q175 f40p170

noncomputable def f40v165 : Nat := sevenBlock! grid021F 6251 48 4 0 165 5 f40v170

private theorem f40p165 : Jet.Dense.pack ((grid021F.drop 165).take 5) 6251 48 4 0 f40v170 = f40v165 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q165 : Jet.Dense.pack (grid021F.drop 165) 6251 48 4 0 0 = f40v165 :=
  Jet.Dense.suffix (start := 165) (count := 5) f40q170 f40p165

noncomputable def f40v160 : Nat := sevenBlock! grid021F 6251 48 4 0 160 5 f40v165

private theorem f40p160 : Jet.Dense.pack ((grid021F.drop 160).take 5) 6251 48 4 0 f40v165 = f40v160 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q160 : Jet.Dense.pack (grid021F.drop 160) 6251 48 4 0 0 = f40v160 :=
  Jet.Dense.suffix (start := 160) (count := 5) f40q165 f40p160

noncomputable def f40v155 : Nat := sevenBlock! grid021F 6251 48 4 0 155 5 f40v160

private theorem f40p155 : Jet.Dense.pack ((grid021F.drop 155).take 5) 6251 48 4 0 f40v160 = f40v155 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q155 : Jet.Dense.pack (grid021F.drop 155) 6251 48 4 0 0 = f40v155 :=
  Jet.Dense.suffix (start := 155) (count := 5) f40q160 f40p155

noncomputable def f40v150 : Nat := sevenBlock! grid021F 6251 48 4 0 150 5 f40v155

private theorem f40p150 : Jet.Dense.pack ((grid021F.drop 150).take 5) 6251 48 4 0 f40v155 = f40v150 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q150 : Jet.Dense.pack (grid021F.drop 150) 6251 48 4 0 0 = f40v150 :=
  Jet.Dense.suffix (start := 150) (count := 5) f40q155 f40p150

noncomputable def f40v145 : Nat := sevenBlock! grid021F 6251 48 4 0 145 5 f40v150

private theorem f40p145 : Jet.Dense.pack ((grid021F.drop 145).take 5) 6251 48 4 0 f40v150 = f40v145 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q145 : Jet.Dense.pack (grid021F.drop 145) 6251 48 4 0 0 = f40v145 :=
  Jet.Dense.suffix (start := 145) (count := 5) f40q150 f40p145

noncomputable def f40v140 : Nat := sevenBlock! grid021F 6251 48 4 0 140 5 f40v145

private theorem f40p140 : Jet.Dense.pack ((grid021F.drop 140).take 5) 6251 48 4 0 f40v145 = f40v140 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q140 : Jet.Dense.pack (grid021F.drop 140) 6251 48 4 0 0 = f40v140 :=
  Jet.Dense.suffix (start := 140) (count := 5) f40q145 f40p140

noncomputable def f40v135 : Nat := sevenBlock! grid021F 6251 48 4 0 135 5 f40v140

private theorem f40p135 : Jet.Dense.pack ((grid021F.drop 135).take 5) 6251 48 4 0 f40v140 = f40v135 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q135 : Jet.Dense.pack (grid021F.drop 135) 6251 48 4 0 0 = f40v135 :=
  Jet.Dense.suffix (start := 135) (count := 5) f40q140 f40p135

noncomputable def f40v130 : Nat := sevenBlock! grid021F 6251 48 4 0 130 5 f40v135

private theorem f40p130 : Jet.Dense.pack ((grid021F.drop 130).take 5) 6251 48 4 0 f40v135 = f40v130 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q130 : Jet.Dense.pack (grid021F.drop 130) 6251 48 4 0 0 = f40v130 :=
  Jet.Dense.suffix (start := 130) (count := 5) f40q135 f40p130

noncomputable def f40v125 : Nat := sevenBlock! grid021F 6251 48 4 0 125 5 f40v130

private theorem f40p125 : Jet.Dense.pack ((grid021F.drop 125).take 5) 6251 48 4 0 f40v130 = f40v125 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q125 : Jet.Dense.pack (grid021F.drop 125) 6251 48 4 0 0 = f40v125 :=
  Jet.Dense.suffix (start := 125) (count := 5) f40q130 f40p125

noncomputable def f40v120 : Nat := sevenBlock! grid021F 6251 48 4 0 120 5 f40v125

private theorem f40p120 : Jet.Dense.pack ((grid021F.drop 120).take 5) 6251 48 4 0 f40v125 = f40v120 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q120 : Jet.Dense.pack (grid021F.drop 120) 6251 48 4 0 0 = f40v120 :=
  Jet.Dense.suffix (start := 120) (count := 5) f40q125 f40p120

noncomputable def f40v115 : Nat := sevenBlock! grid021F 6251 48 4 0 115 5 f40v120

private theorem f40p115 : Jet.Dense.pack ((grid021F.drop 115).take 5) 6251 48 4 0 f40v120 = f40v115 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q115 : Jet.Dense.pack (grid021F.drop 115) 6251 48 4 0 0 = f40v115 :=
  Jet.Dense.suffix (start := 115) (count := 5) f40q120 f40p115

noncomputable def f40v110 : Nat := sevenBlock! grid021F 6251 48 4 0 110 5 f40v115

private theorem f40p110 : Jet.Dense.pack ((grid021F.drop 110).take 5) 6251 48 4 0 f40v115 = f40v110 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q110 : Jet.Dense.pack (grid021F.drop 110) 6251 48 4 0 0 = f40v110 :=
  Jet.Dense.suffix (start := 110) (count := 5) f40q115 f40p110

noncomputable def f40v105 : Nat := sevenBlock! grid021F 6251 48 4 0 105 5 f40v110

private theorem f40p105 : Jet.Dense.pack ((grid021F.drop 105).take 5) 6251 48 4 0 f40v110 = f40v105 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q105 : Jet.Dense.pack (grid021F.drop 105) 6251 48 4 0 0 = f40v105 :=
  Jet.Dense.suffix (start := 105) (count := 5) f40q110 f40p105

noncomputable def f40v100 : Nat := sevenBlock! grid021F 6251 48 4 0 100 5 f40v105

private theorem f40p100 : Jet.Dense.pack ((grid021F.drop 100).take 5) 6251 48 4 0 f40v105 = f40v100 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q100 : Jet.Dense.pack (grid021F.drop 100) 6251 48 4 0 0 = f40v100 :=
  Jet.Dense.suffix (start := 100) (count := 5) f40q105 f40p100

noncomputable def f40v95 : Nat := sevenBlock! grid021F 6251 48 4 0 95 5 f40v100

private theorem f40p95 : Jet.Dense.pack ((grid021F.drop 95).take 5) 6251 48 4 0 f40v100 = f40v95 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q95 : Jet.Dense.pack (grid021F.drop 95) 6251 48 4 0 0 = f40v95 :=
  Jet.Dense.suffix (start := 95) (count := 5) f40q100 f40p95

noncomputable def f40v90 : Nat := sevenBlock! grid021F 6251 48 4 0 90 5 f40v95

private theorem f40p90 : Jet.Dense.pack ((grid021F.drop 90).take 5) 6251 48 4 0 f40v95 = f40v90 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q90 : Jet.Dense.pack (grid021F.drop 90) 6251 48 4 0 0 = f40v90 :=
  Jet.Dense.suffix (start := 90) (count := 5) f40q95 f40p90

noncomputable def f40v85 : Nat := sevenBlock! grid021F 6251 48 4 0 85 5 f40v90

private theorem f40p85 : Jet.Dense.pack ((grid021F.drop 85).take 5) 6251 48 4 0 f40v90 = f40v85 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q85 : Jet.Dense.pack (grid021F.drop 85) 6251 48 4 0 0 = f40v85 :=
  Jet.Dense.suffix (start := 85) (count := 5) f40q90 f40p85

noncomputable def f40v80 : Nat := sevenBlock! grid021F 6251 48 4 0 80 5 f40v85

private theorem f40p80 : Jet.Dense.pack ((grid021F.drop 80).take 5) 6251 48 4 0 f40v85 = f40v80 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q80 : Jet.Dense.pack (grid021F.drop 80) 6251 48 4 0 0 = f40v80 :=
  Jet.Dense.suffix (start := 80) (count := 5) f40q85 f40p80

noncomputable def f40v75 : Nat := sevenBlock! grid021F 6251 48 4 0 75 5 f40v80

private theorem f40p75 : Jet.Dense.pack ((grid021F.drop 75).take 5) 6251 48 4 0 f40v80 = f40v75 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q75 : Jet.Dense.pack (grid021F.drop 75) 6251 48 4 0 0 = f40v75 :=
  Jet.Dense.suffix (start := 75) (count := 5) f40q80 f40p75

noncomputable def f40v70 : Nat := sevenBlock! grid021F 6251 48 4 0 70 5 f40v75

private theorem f40p70 : Jet.Dense.pack ((grid021F.drop 70).take 5) 6251 48 4 0 f40v75 = f40v70 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q70 : Jet.Dense.pack (grid021F.drop 70) 6251 48 4 0 0 = f40v70 :=
  Jet.Dense.suffix (start := 70) (count := 5) f40q75 f40p70

noncomputable def f40v65 : Nat := sevenBlock! grid021F 6251 48 4 0 65 5 f40v70

private theorem f40p65 : Jet.Dense.pack ((grid021F.drop 65).take 5) 6251 48 4 0 f40v70 = f40v65 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q65 : Jet.Dense.pack (grid021F.drop 65) 6251 48 4 0 0 = f40v65 :=
  Jet.Dense.suffix (start := 65) (count := 5) f40q70 f40p65

noncomputable def f40v60 : Nat := sevenBlock! grid021F 6251 48 4 0 60 5 f40v65

private theorem f40p60 : Jet.Dense.pack ((grid021F.drop 60).take 5) 6251 48 4 0 f40v65 = f40v60 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q60 : Jet.Dense.pack (grid021F.drop 60) 6251 48 4 0 0 = f40v60 :=
  Jet.Dense.suffix (start := 60) (count := 5) f40q65 f40p60

noncomputable def f40v55 : Nat := sevenBlock! grid021F 6251 48 4 0 55 5 f40v60

private theorem f40p55 : Jet.Dense.pack ((grid021F.drop 55).take 5) 6251 48 4 0 f40v60 = f40v55 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q55 : Jet.Dense.pack (grid021F.drop 55) 6251 48 4 0 0 = f40v55 :=
  Jet.Dense.suffix (start := 55) (count := 5) f40q60 f40p55

noncomputable def f40v50 : Nat := sevenBlock! grid021F 6251 48 4 0 50 5 f40v55

private theorem f40p50 : Jet.Dense.pack ((grid021F.drop 50).take 5) 6251 48 4 0 f40v55 = f40v50 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q50 : Jet.Dense.pack (grid021F.drop 50) 6251 48 4 0 0 = f40v50 :=
  Jet.Dense.suffix (start := 50) (count := 5) f40q55 f40p50

noncomputable def f40v45 : Nat := sevenBlock! grid021F 6251 48 4 0 45 5 f40v50

private theorem f40p45 : Jet.Dense.pack ((grid021F.drop 45).take 5) 6251 48 4 0 f40v50 = f40v45 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q45 : Jet.Dense.pack (grid021F.drop 45) 6251 48 4 0 0 = f40v45 :=
  Jet.Dense.suffix (start := 45) (count := 5) f40q50 f40p45

noncomputable def f40v40 : Nat := sevenBlock! grid021F 6251 48 4 0 40 5 f40v45

private theorem f40p40 : Jet.Dense.pack ((grid021F.drop 40).take 5) 6251 48 4 0 f40v45 = f40v40 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q40 : Jet.Dense.pack (grid021F.drop 40) 6251 48 4 0 0 = f40v40 :=
  Jet.Dense.suffix (start := 40) (count := 5) f40q45 f40p40

noncomputable def f40v35 : Nat := sevenBlock! grid021F 6251 48 4 0 35 5 f40v40

private theorem f40p35 : Jet.Dense.pack ((grid021F.drop 35).take 5) 6251 48 4 0 f40v40 = f40v35 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q35 : Jet.Dense.pack (grid021F.drop 35) 6251 48 4 0 0 = f40v35 :=
  Jet.Dense.suffix (start := 35) (count := 5) f40q40 f40p35

noncomputable def f40v30 : Nat := sevenBlock! grid021F 6251 48 4 0 30 5 f40v35

private theorem f40p30 : Jet.Dense.pack ((grid021F.drop 30).take 5) 6251 48 4 0 f40v35 = f40v30 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q30 : Jet.Dense.pack (grid021F.drop 30) 6251 48 4 0 0 = f40v30 :=
  Jet.Dense.suffix (start := 30) (count := 5) f40q35 f40p30

noncomputable def f40v25 : Nat := sevenBlock! grid021F 6251 48 4 0 25 5 f40v30

private theorem f40p25 : Jet.Dense.pack ((grid021F.drop 25).take 5) 6251 48 4 0 f40v30 = f40v25 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q25 : Jet.Dense.pack (grid021F.drop 25) 6251 48 4 0 0 = f40v25 :=
  Jet.Dense.suffix (start := 25) (count := 5) f40q30 f40p25

noncomputable def f40v20 : Nat := sevenBlock! grid021F 6251 48 4 0 20 5 f40v25

private theorem f40p20 : Jet.Dense.pack ((grid021F.drop 20).take 5) 6251 48 4 0 f40v25 = f40v20 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q20 : Jet.Dense.pack (grid021F.drop 20) 6251 48 4 0 0 = f40v20 :=
  Jet.Dense.suffix (start := 20) (count := 5) f40q25 f40p20

noncomputable def f40v15 : Nat := sevenBlock! grid021F 6251 48 4 0 15 5 f40v20

private theorem f40p15 : Jet.Dense.pack ((grid021F.drop 15).take 5) 6251 48 4 0 f40v20 = f40v15 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q15 : Jet.Dense.pack (grid021F.drop 15) 6251 48 4 0 0 = f40v15 :=
  Jet.Dense.suffix (start := 15) (count := 5) f40q20 f40p15

noncomputable def f40v10 : Nat := sevenBlock! grid021F 6251 48 4 0 10 5 f40v15

private theorem f40p10 : Jet.Dense.pack ((grid021F.drop 10).take 5) 6251 48 4 0 f40v15 = f40v10 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q10 : Jet.Dense.pack (grid021F.drop 10) 6251 48 4 0 0 = f40v10 :=
  Jet.Dense.suffix (start := 10) (count := 5) f40q15 f40p10

noncomputable def f40v5 : Nat := sevenBlock! grid021F 6251 48 4 0 5 5 f40v10

private theorem f40p5 : Jet.Dense.pack ((grid021F.drop 5).take 5) 6251 48 4 0 f40v10 = f40v5 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f40q5 : Jet.Dense.pack (grid021F.drop 5) 6251 48 4 0 0 = f40v5 :=
  Jet.Dense.suffix (start := 5) (count := 5) f40q10 f40p5

private theorem f40p0 : Jet.Dense.pack (grid021F.take 5) 6251 48 4 0 f40v5 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F40 : Jet.Dense.pack grid021F 6251 48 4 0 0 = 0 :=
  Jet.Dense.first (count := 5) f40q5 f40p0

end Erdos699.Seven
