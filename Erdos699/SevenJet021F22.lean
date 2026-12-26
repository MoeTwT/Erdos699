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

noncomputable def f22v245 : Nat := sevenBlock! grid021F 6251 46 2 2 245 2 0

private theorem f22q245 : Jet.Dense.pack (grid021F.drop 245) 6251 46 2 2 0 = f22v245 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

noncomputable def f22v240 : Nat := sevenBlock! grid021F 6251 46 2 2 240 5 f22v245

private theorem f22p240 : Jet.Dense.pack ((grid021F.drop 240).take 5) 6251 46 2 2 f22v245 = f22v240 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q240 : Jet.Dense.pack (grid021F.drop 240) 6251 46 2 2 0 = f22v240 :=
  Jet.Dense.suffix (start := 240) (count := 5) f22q245 f22p240

noncomputable def f22v235 : Nat := sevenBlock! grid021F 6251 46 2 2 235 5 f22v240

private theorem f22p235 : Jet.Dense.pack ((grid021F.drop 235).take 5) 6251 46 2 2 f22v240 = f22v235 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q235 : Jet.Dense.pack (grid021F.drop 235) 6251 46 2 2 0 = f22v235 :=
  Jet.Dense.suffix (start := 235) (count := 5) f22q240 f22p235

noncomputable def f22v230 : Nat := sevenBlock! grid021F 6251 46 2 2 230 5 f22v235

private theorem f22p230 : Jet.Dense.pack ((grid021F.drop 230).take 5) 6251 46 2 2 f22v235 = f22v230 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q230 : Jet.Dense.pack (grid021F.drop 230) 6251 46 2 2 0 = f22v230 :=
  Jet.Dense.suffix (start := 230) (count := 5) f22q235 f22p230

noncomputable def f22v225 : Nat := sevenBlock! grid021F 6251 46 2 2 225 5 f22v230

private theorem f22p225 : Jet.Dense.pack ((grid021F.drop 225).take 5) 6251 46 2 2 f22v230 = f22v225 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q225 : Jet.Dense.pack (grid021F.drop 225) 6251 46 2 2 0 = f22v225 :=
  Jet.Dense.suffix (start := 225) (count := 5) f22q230 f22p225

noncomputable def f22v220 : Nat := sevenBlock! grid021F 6251 46 2 2 220 5 f22v225

private theorem f22p220 : Jet.Dense.pack ((grid021F.drop 220).take 5) 6251 46 2 2 f22v225 = f22v220 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q220 : Jet.Dense.pack (grid021F.drop 220) 6251 46 2 2 0 = f22v220 :=
  Jet.Dense.suffix (start := 220) (count := 5) f22q225 f22p220

noncomputable def f22v215 : Nat := sevenBlock! grid021F 6251 46 2 2 215 5 f22v220

private theorem f22p215 : Jet.Dense.pack ((grid021F.drop 215).take 5) 6251 46 2 2 f22v220 = f22v215 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q215 : Jet.Dense.pack (grid021F.drop 215) 6251 46 2 2 0 = f22v215 :=
  Jet.Dense.suffix (start := 215) (count := 5) f22q220 f22p215

noncomputable def f22v210 : Nat := sevenBlock! grid021F 6251 46 2 2 210 5 f22v215

private theorem f22p210 : Jet.Dense.pack ((grid021F.drop 210).take 5) 6251 46 2 2 f22v215 = f22v210 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q210 : Jet.Dense.pack (grid021F.drop 210) 6251 46 2 2 0 = f22v210 :=
  Jet.Dense.suffix (start := 210) (count := 5) f22q215 f22p210

noncomputable def f22v205 : Nat := sevenBlock! grid021F 6251 46 2 2 205 5 f22v210

private theorem f22p205 : Jet.Dense.pack ((grid021F.drop 205).take 5) 6251 46 2 2 f22v210 = f22v205 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q205 : Jet.Dense.pack (grid021F.drop 205) 6251 46 2 2 0 = f22v205 :=
  Jet.Dense.suffix (start := 205) (count := 5) f22q210 f22p205

noncomputable def f22v200 : Nat := sevenBlock! grid021F 6251 46 2 2 200 5 f22v205

private theorem f22p200 : Jet.Dense.pack ((grid021F.drop 200).take 5) 6251 46 2 2 f22v205 = f22v200 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q200 : Jet.Dense.pack (grid021F.drop 200) 6251 46 2 2 0 = f22v200 :=
  Jet.Dense.suffix (start := 200) (count := 5) f22q205 f22p200

noncomputable def f22v195 : Nat := sevenBlock! grid021F 6251 46 2 2 195 5 f22v200

private theorem f22p195 : Jet.Dense.pack ((grid021F.drop 195).take 5) 6251 46 2 2 f22v200 = f22v195 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q195 : Jet.Dense.pack (grid021F.drop 195) 6251 46 2 2 0 = f22v195 :=
  Jet.Dense.suffix (start := 195) (count := 5) f22q200 f22p195

noncomputable def f22v190 : Nat := sevenBlock! grid021F 6251 46 2 2 190 5 f22v195

private theorem f22p190 : Jet.Dense.pack ((grid021F.drop 190).take 5) 6251 46 2 2 f22v195 = f22v190 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q190 : Jet.Dense.pack (grid021F.drop 190) 6251 46 2 2 0 = f22v190 :=
  Jet.Dense.suffix (start := 190) (count := 5) f22q195 f22p190

noncomputable def f22v185 : Nat := sevenBlock! grid021F 6251 46 2 2 185 5 f22v190

private theorem f22p185 : Jet.Dense.pack ((grid021F.drop 185).take 5) 6251 46 2 2 f22v190 = f22v185 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q185 : Jet.Dense.pack (grid021F.drop 185) 6251 46 2 2 0 = f22v185 :=
  Jet.Dense.suffix (start := 185) (count := 5) f22q190 f22p185

noncomputable def f22v180 : Nat := sevenBlock! grid021F 6251 46 2 2 180 5 f22v185

private theorem f22p180 : Jet.Dense.pack ((grid021F.drop 180).take 5) 6251 46 2 2 f22v185 = f22v180 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q180 : Jet.Dense.pack (grid021F.drop 180) 6251 46 2 2 0 = f22v180 :=
  Jet.Dense.suffix (start := 180) (count := 5) f22q185 f22p180

noncomputable def f22v175 : Nat := sevenBlock! grid021F 6251 46 2 2 175 5 f22v180

private theorem f22p175 : Jet.Dense.pack ((grid021F.drop 175).take 5) 6251 46 2 2 f22v180 = f22v175 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q175 : Jet.Dense.pack (grid021F.drop 175) 6251 46 2 2 0 = f22v175 :=
  Jet.Dense.suffix (start := 175) (count := 5) f22q180 f22p175

noncomputable def f22v170 : Nat := sevenBlock! grid021F 6251 46 2 2 170 5 f22v175

private theorem f22p170 : Jet.Dense.pack ((grid021F.drop 170).take 5) 6251 46 2 2 f22v175 = f22v170 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q170 : Jet.Dense.pack (grid021F.drop 170) 6251 46 2 2 0 = f22v170 :=
  Jet.Dense.suffix (start := 170) (count := 5) f22q175 f22p170

noncomputable def f22v165 : Nat := sevenBlock! grid021F 6251 46 2 2 165 5 f22v170

private theorem f22p165 : Jet.Dense.pack ((grid021F.drop 165).take 5) 6251 46 2 2 f22v170 = f22v165 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q165 : Jet.Dense.pack (grid021F.drop 165) 6251 46 2 2 0 = f22v165 :=
  Jet.Dense.suffix (start := 165) (count := 5) f22q170 f22p165

noncomputable def f22v160 : Nat := sevenBlock! grid021F 6251 46 2 2 160 5 f22v165

private theorem f22p160 : Jet.Dense.pack ((grid021F.drop 160).take 5) 6251 46 2 2 f22v165 = f22v160 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q160 : Jet.Dense.pack (grid021F.drop 160) 6251 46 2 2 0 = f22v160 :=
  Jet.Dense.suffix (start := 160) (count := 5) f22q165 f22p160

noncomputable def f22v155 : Nat := sevenBlock! grid021F 6251 46 2 2 155 5 f22v160

private theorem f22p155 : Jet.Dense.pack ((grid021F.drop 155).take 5) 6251 46 2 2 f22v160 = f22v155 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q155 : Jet.Dense.pack (grid021F.drop 155) 6251 46 2 2 0 = f22v155 :=
  Jet.Dense.suffix (start := 155) (count := 5) f22q160 f22p155

noncomputable def f22v150 : Nat := sevenBlock! grid021F 6251 46 2 2 150 5 f22v155

private theorem f22p150 : Jet.Dense.pack ((grid021F.drop 150).take 5) 6251 46 2 2 f22v155 = f22v150 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q150 : Jet.Dense.pack (grid021F.drop 150) 6251 46 2 2 0 = f22v150 :=
  Jet.Dense.suffix (start := 150) (count := 5) f22q155 f22p150

noncomputable def f22v145 : Nat := sevenBlock! grid021F 6251 46 2 2 145 5 f22v150

private theorem f22p145 : Jet.Dense.pack ((grid021F.drop 145).take 5) 6251 46 2 2 f22v150 = f22v145 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q145 : Jet.Dense.pack (grid021F.drop 145) 6251 46 2 2 0 = f22v145 :=
  Jet.Dense.suffix (start := 145) (count := 5) f22q150 f22p145

noncomputable def f22v140 : Nat := sevenBlock! grid021F 6251 46 2 2 140 5 f22v145

private theorem f22p140 : Jet.Dense.pack ((grid021F.drop 140).take 5) 6251 46 2 2 f22v145 = f22v140 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q140 : Jet.Dense.pack (grid021F.drop 140) 6251 46 2 2 0 = f22v140 :=
  Jet.Dense.suffix (start := 140) (count := 5) f22q145 f22p140

noncomputable def f22v135 : Nat := sevenBlock! grid021F 6251 46 2 2 135 5 f22v140

private theorem f22p135 : Jet.Dense.pack ((grid021F.drop 135).take 5) 6251 46 2 2 f22v140 = f22v135 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q135 : Jet.Dense.pack (grid021F.drop 135) 6251 46 2 2 0 = f22v135 :=
  Jet.Dense.suffix (start := 135) (count := 5) f22q140 f22p135

noncomputable def f22v130 : Nat := sevenBlock! grid021F 6251 46 2 2 130 5 f22v135

private theorem f22p130 : Jet.Dense.pack ((grid021F.drop 130).take 5) 6251 46 2 2 f22v135 = f22v130 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q130 : Jet.Dense.pack (grid021F.drop 130) 6251 46 2 2 0 = f22v130 :=
  Jet.Dense.suffix (start := 130) (count := 5) f22q135 f22p130

noncomputable def f22v125 : Nat := sevenBlock! grid021F 6251 46 2 2 125 5 f22v130

private theorem f22p125 : Jet.Dense.pack ((grid021F.drop 125).take 5) 6251 46 2 2 f22v130 = f22v125 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q125 : Jet.Dense.pack (grid021F.drop 125) 6251 46 2 2 0 = f22v125 :=
  Jet.Dense.suffix (start := 125) (count := 5) f22q130 f22p125

noncomputable def f22v120 : Nat := sevenBlock! grid021F 6251 46 2 2 120 5 f22v125

private theorem f22p120 : Jet.Dense.pack ((grid021F.drop 120).take 5) 6251 46 2 2 f22v125 = f22v120 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q120 : Jet.Dense.pack (grid021F.drop 120) 6251 46 2 2 0 = f22v120 :=
  Jet.Dense.suffix (start := 120) (count := 5) f22q125 f22p120

noncomputable def f22v115 : Nat := sevenBlock! grid021F 6251 46 2 2 115 5 f22v120

private theorem f22p115 : Jet.Dense.pack ((grid021F.drop 115).take 5) 6251 46 2 2 f22v120 = f22v115 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q115 : Jet.Dense.pack (grid021F.drop 115) 6251 46 2 2 0 = f22v115 :=
  Jet.Dense.suffix (start := 115) (count := 5) f22q120 f22p115

noncomputable def f22v110 : Nat := sevenBlock! grid021F 6251 46 2 2 110 5 f22v115

private theorem f22p110 : Jet.Dense.pack ((grid021F.drop 110).take 5) 6251 46 2 2 f22v115 = f22v110 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q110 : Jet.Dense.pack (grid021F.drop 110) 6251 46 2 2 0 = f22v110 :=
  Jet.Dense.suffix (start := 110) (count := 5) f22q115 f22p110

noncomputable def f22v105 : Nat := sevenBlock! grid021F 6251 46 2 2 105 5 f22v110

private theorem f22p105 : Jet.Dense.pack ((grid021F.drop 105).take 5) 6251 46 2 2 f22v110 = f22v105 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q105 : Jet.Dense.pack (grid021F.drop 105) 6251 46 2 2 0 = f22v105 :=
  Jet.Dense.suffix (start := 105) (count := 5) f22q110 f22p105

noncomputable def f22v100 : Nat := sevenBlock! grid021F 6251 46 2 2 100 5 f22v105

private theorem f22p100 : Jet.Dense.pack ((grid021F.drop 100).take 5) 6251 46 2 2 f22v105 = f22v100 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q100 : Jet.Dense.pack (grid021F.drop 100) 6251 46 2 2 0 = f22v100 :=
  Jet.Dense.suffix (start := 100) (count := 5) f22q105 f22p100

noncomputable def f22v95 : Nat := sevenBlock! grid021F 6251 46 2 2 95 5 f22v100

private theorem f22p95 : Jet.Dense.pack ((grid021F.drop 95).take 5) 6251 46 2 2 f22v100 = f22v95 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q95 : Jet.Dense.pack (grid021F.drop 95) 6251 46 2 2 0 = f22v95 :=
  Jet.Dense.suffix (start := 95) (count := 5) f22q100 f22p95

noncomputable def f22v90 : Nat := sevenBlock! grid021F 6251 46 2 2 90 5 f22v95

private theorem f22p90 : Jet.Dense.pack ((grid021F.drop 90).take 5) 6251 46 2 2 f22v95 = f22v90 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q90 : Jet.Dense.pack (grid021F.drop 90) 6251 46 2 2 0 = f22v90 :=
  Jet.Dense.suffix (start := 90) (count := 5) f22q95 f22p90

noncomputable def f22v85 : Nat := sevenBlock! grid021F 6251 46 2 2 85 5 f22v90

private theorem f22p85 : Jet.Dense.pack ((grid021F.drop 85).take 5) 6251 46 2 2 f22v90 = f22v85 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q85 : Jet.Dense.pack (grid021F.drop 85) 6251 46 2 2 0 = f22v85 :=
  Jet.Dense.suffix (start := 85) (count := 5) f22q90 f22p85

noncomputable def f22v80 : Nat := sevenBlock! grid021F 6251 46 2 2 80 5 f22v85

private theorem f22p80 : Jet.Dense.pack ((grid021F.drop 80).take 5) 6251 46 2 2 f22v85 = f22v80 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q80 : Jet.Dense.pack (grid021F.drop 80) 6251 46 2 2 0 = f22v80 :=
  Jet.Dense.suffix (start := 80) (count := 5) f22q85 f22p80

noncomputable def f22v75 : Nat := sevenBlock! grid021F 6251 46 2 2 75 5 f22v80

private theorem f22p75 : Jet.Dense.pack ((grid021F.drop 75).take 5) 6251 46 2 2 f22v80 = f22v75 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q75 : Jet.Dense.pack (grid021F.drop 75) 6251 46 2 2 0 = f22v75 :=
  Jet.Dense.suffix (start := 75) (count := 5) f22q80 f22p75

noncomputable def f22v70 : Nat := sevenBlock! grid021F 6251 46 2 2 70 5 f22v75

private theorem f22p70 : Jet.Dense.pack ((grid021F.drop 70).take 5) 6251 46 2 2 f22v75 = f22v70 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q70 : Jet.Dense.pack (grid021F.drop 70) 6251 46 2 2 0 = f22v70 :=
  Jet.Dense.suffix (start := 70) (count := 5) f22q75 f22p70

noncomputable def f22v65 : Nat := sevenBlock! grid021F 6251 46 2 2 65 5 f22v70

private theorem f22p65 : Jet.Dense.pack ((grid021F.drop 65).take 5) 6251 46 2 2 f22v70 = f22v65 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q65 : Jet.Dense.pack (grid021F.drop 65) 6251 46 2 2 0 = f22v65 :=
  Jet.Dense.suffix (start := 65) (count := 5) f22q70 f22p65

noncomputable def f22v60 : Nat := sevenBlock! grid021F 6251 46 2 2 60 5 f22v65

private theorem f22p60 : Jet.Dense.pack ((grid021F.drop 60).take 5) 6251 46 2 2 f22v65 = f22v60 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q60 : Jet.Dense.pack (grid021F.drop 60) 6251 46 2 2 0 = f22v60 :=
  Jet.Dense.suffix (start := 60) (count := 5) f22q65 f22p60

noncomputable def f22v55 : Nat := sevenBlock! grid021F 6251 46 2 2 55 5 f22v60

private theorem f22p55 : Jet.Dense.pack ((grid021F.drop 55).take 5) 6251 46 2 2 f22v60 = f22v55 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q55 : Jet.Dense.pack (grid021F.drop 55) 6251 46 2 2 0 = f22v55 :=
  Jet.Dense.suffix (start := 55) (count := 5) f22q60 f22p55

noncomputable def f22v50 : Nat := sevenBlock! grid021F 6251 46 2 2 50 5 f22v55

private theorem f22p50 : Jet.Dense.pack ((grid021F.drop 50).take 5) 6251 46 2 2 f22v55 = f22v50 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q50 : Jet.Dense.pack (grid021F.drop 50) 6251 46 2 2 0 = f22v50 :=
  Jet.Dense.suffix (start := 50) (count := 5) f22q55 f22p50

noncomputable def f22v45 : Nat := sevenBlock! grid021F 6251 46 2 2 45 5 f22v50

private theorem f22p45 : Jet.Dense.pack ((grid021F.drop 45).take 5) 6251 46 2 2 f22v50 = f22v45 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q45 : Jet.Dense.pack (grid021F.drop 45) 6251 46 2 2 0 = f22v45 :=
  Jet.Dense.suffix (start := 45) (count := 5) f22q50 f22p45

noncomputable def f22v40 : Nat := sevenBlock! grid021F 6251 46 2 2 40 5 f22v45

private theorem f22p40 : Jet.Dense.pack ((grid021F.drop 40).take 5) 6251 46 2 2 f22v45 = f22v40 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q40 : Jet.Dense.pack (grid021F.drop 40) 6251 46 2 2 0 = f22v40 :=
  Jet.Dense.suffix (start := 40) (count := 5) f22q45 f22p40

noncomputable def f22v35 : Nat := sevenBlock! grid021F 6251 46 2 2 35 5 f22v40

private theorem f22p35 : Jet.Dense.pack ((grid021F.drop 35).take 5) 6251 46 2 2 f22v40 = f22v35 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q35 : Jet.Dense.pack (grid021F.drop 35) 6251 46 2 2 0 = f22v35 :=
  Jet.Dense.suffix (start := 35) (count := 5) f22q40 f22p35

noncomputable def f22v30 : Nat := sevenBlock! grid021F 6251 46 2 2 30 5 f22v35

private theorem f22p30 : Jet.Dense.pack ((grid021F.drop 30).take 5) 6251 46 2 2 f22v35 = f22v30 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q30 : Jet.Dense.pack (grid021F.drop 30) 6251 46 2 2 0 = f22v30 :=
  Jet.Dense.suffix (start := 30) (count := 5) f22q35 f22p30

noncomputable def f22v25 : Nat := sevenBlock! grid021F 6251 46 2 2 25 5 f22v30

private theorem f22p25 : Jet.Dense.pack ((grid021F.drop 25).take 5) 6251 46 2 2 f22v30 = f22v25 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q25 : Jet.Dense.pack (grid021F.drop 25) 6251 46 2 2 0 = f22v25 :=
  Jet.Dense.suffix (start := 25) (count := 5) f22q30 f22p25

noncomputable def f22v20 : Nat := sevenBlock! grid021F 6251 46 2 2 20 5 f22v25

private theorem f22p20 : Jet.Dense.pack ((grid021F.drop 20).take 5) 6251 46 2 2 f22v25 = f22v20 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q20 : Jet.Dense.pack (grid021F.drop 20) 6251 46 2 2 0 = f22v20 :=
  Jet.Dense.suffix (start := 20) (count := 5) f22q25 f22p20

noncomputable def f22v15 : Nat := sevenBlock! grid021F 6251 46 2 2 15 5 f22v20

private theorem f22p15 : Jet.Dense.pack ((grid021F.drop 15).take 5) 6251 46 2 2 f22v20 = f22v15 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q15 : Jet.Dense.pack (grid021F.drop 15) 6251 46 2 2 0 = f22v15 :=
  Jet.Dense.suffix (start := 15) (count := 5) f22q20 f22p15

noncomputable def f22v10 : Nat := sevenBlock! grid021F 6251 46 2 2 10 5 f22v15

private theorem f22p10 : Jet.Dense.pack ((grid021F.drop 10).take 5) 6251 46 2 2 f22v15 = f22v10 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q10 : Jet.Dense.pack (grid021F.drop 10) 6251 46 2 2 0 = f22v10 :=
  Jet.Dense.suffix (start := 10) (count := 5) f22q15 f22p10

noncomputable def f22v5 : Nat := sevenBlock! grid021F 6251 46 2 2 5 5 f22v10

private theorem f22p5 : Jet.Dense.pack ((grid021F.drop 5).take 5) 6251 46 2 2 f22v10 = f22v5 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f22q5 : Jet.Dense.pack (grid021F.drop 5) 6251 46 2 2 0 = f22v5 :=
  Jet.Dense.suffix (start := 5) (count := 5) f22q10 f22p5

private theorem f22p0 : Jet.Dense.pack (grid021F.take 5) 6251 46 2 2 f22v5 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F22 : Jet.Dense.pack grid021F 6251 46 2 2 0 = 0 :=
  Jet.Dense.first (count := 5) f22q5 f22p0

end Erdos699.Seven
