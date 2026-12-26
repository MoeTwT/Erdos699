module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F32P0

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f32v162 : Nat := sevenBlock! grid021F 6251 56 3 2 162 3 f32v165

private theorem f32p162 : Jet.Dense.pack ((grid021F.drop 162).take 3) 6251 56 3 2 f32v165 = f32v162 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q162 : Jet.Dense.pack (grid021F.drop 162) 6251 56 3 2 0 = f32v162 :=
  Jet.Dense.suffix (start := 162) (count := 3) f32q165 f32p162

noncomputable def f32v159 : Nat := sevenBlock! grid021F 6251 56 3 2 159 3 f32v162

private theorem f32p159 : Jet.Dense.pack ((grid021F.drop 159).take 3) 6251 56 3 2 f32v162 = f32v159 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q159 : Jet.Dense.pack (grid021F.drop 159) 6251 56 3 2 0 = f32v159 :=
  Jet.Dense.suffix (start := 159) (count := 3) f32q162 f32p159

noncomputable def f32v156 : Nat := sevenBlock! grid021F 6251 56 3 2 156 3 f32v159

private theorem f32p156 : Jet.Dense.pack ((grid021F.drop 156).take 3) 6251 56 3 2 f32v159 = f32v156 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q156 : Jet.Dense.pack (grid021F.drop 156) 6251 56 3 2 0 = f32v156 :=
  Jet.Dense.suffix (start := 156) (count := 3) f32q159 f32p156

noncomputable def f32v153 : Nat := sevenBlock! grid021F 6251 56 3 2 153 3 f32v156

private theorem f32p153 : Jet.Dense.pack ((grid021F.drop 153).take 3) 6251 56 3 2 f32v156 = f32v153 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q153 : Jet.Dense.pack (grid021F.drop 153) 6251 56 3 2 0 = f32v153 :=
  Jet.Dense.suffix (start := 153) (count := 3) f32q156 f32p153

noncomputable def f32v150 : Nat := sevenBlock! grid021F 6251 56 3 2 150 3 f32v153

private theorem f32p150 : Jet.Dense.pack ((grid021F.drop 150).take 3) 6251 56 3 2 f32v153 = f32v150 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q150 : Jet.Dense.pack (grid021F.drop 150) 6251 56 3 2 0 = f32v150 :=
  Jet.Dense.suffix (start := 150) (count := 3) f32q153 f32p150

noncomputable def f32v147 : Nat := sevenBlock! grid021F 6251 56 3 2 147 3 f32v150

private theorem f32p147 : Jet.Dense.pack ((grid021F.drop 147).take 3) 6251 56 3 2 f32v150 = f32v147 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q147 : Jet.Dense.pack (grid021F.drop 147) 6251 56 3 2 0 = f32v147 :=
  Jet.Dense.suffix (start := 147) (count := 3) f32q150 f32p147

noncomputable def f32v144 : Nat := sevenBlock! grid021F 6251 56 3 2 144 3 f32v147

private theorem f32p144 : Jet.Dense.pack ((grid021F.drop 144).take 3) 6251 56 3 2 f32v147 = f32v144 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q144 : Jet.Dense.pack (grid021F.drop 144) 6251 56 3 2 0 = f32v144 :=
  Jet.Dense.suffix (start := 144) (count := 3) f32q147 f32p144

noncomputable def f32v141 : Nat := sevenBlock! grid021F 6251 56 3 2 141 3 f32v144

private theorem f32p141 : Jet.Dense.pack ((grid021F.drop 141).take 3) 6251 56 3 2 f32v144 = f32v141 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q141 : Jet.Dense.pack (grid021F.drop 141) 6251 56 3 2 0 = f32v141 :=
  Jet.Dense.suffix (start := 141) (count := 3) f32q144 f32p141

noncomputable def f32v138 : Nat := sevenBlock! grid021F 6251 56 3 2 138 3 f32v141

private theorem f32p138 : Jet.Dense.pack ((grid021F.drop 138).take 3) 6251 56 3 2 f32v141 = f32v138 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q138 : Jet.Dense.pack (grid021F.drop 138) 6251 56 3 2 0 = f32v138 :=
  Jet.Dense.suffix (start := 138) (count := 3) f32q141 f32p138

noncomputable def f32v135 : Nat := sevenBlock! grid021F 6251 56 3 2 135 3 f32v138

private theorem f32p135 : Jet.Dense.pack ((grid021F.drop 135).take 3) 6251 56 3 2 f32v138 = f32v135 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q135 : Jet.Dense.pack (grid021F.drop 135) 6251 56 3 2 0 = f32v135 :=
  Jet.Dense.suffix (start := 135) (count := 3) f32q138 f32p135

noncomputable def f32v132 : Nat := sevenBlock! grid021F 6251 56 3 2 132 3 f32v135

private theorem f32p132 : Jet.Dense.pack ((grid021F.drop 132).take 3) 6251 56 3 2 f32v135 = f32v132 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q132 : Jet.Dense.pack (grid021F.drop 132) 6251 56 3 2 0 = f32v132 :=
  Jet.Dense.suffix (start := 132) (count := 3) f32q135 f32p132

noncomputable def f32v129 : Nat := sevenBlock! grid021F 6251 56 3 2 129 3 f32v132

private theorem f32p129 : Jet.Dense.pack ((grid021F.drop 129).take 3) 6251 56 3 2 f32v132 = f32v129 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q129 : Jet.Dense.pack (grid021F.drop 129) 6251 56 3 2 0 = f32v129 :=
  Jet.Dense.suffix (start := 129) (count := 3) f32q132 f32p129

noncomputable def f32v126 : Nat := sevenBlock! grid021F 6251 56 3 2 126 3 f32v129

private theorem f32p126 : Jet.Dense.pack ((grid021F.drop 126).take 3) 6251 56 3 2 f32v129 = f32v126 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q126 : Jet.Dense.pack (grid021F.drop 126) 6251 56 3 2 0 = f32v126 :=
  Jet.Dense.suffix (start := 126) (count := 3) f32q129 f32p126

noncomputable def f32v123 : Nat := sevenBlock! grid021F 6251 56 3 2 123 3 f32v126

private theorem f32p123 : Jet.Dense.pack ((grid021F.drop 123).take 3) 6251 56 3 2 f32v126 = f32v123 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q123 : Jet.Dense.pack (grid021F.drop 123) 6251 56 3 2 0 = f32v123 :=
  Jet.Dense.suffix (start := 123) (count := 3) f32q126 f32p123

noncomputable def f32v120 : Nat := sevenBlock! grid021F 6251 56 3 2 120 3 f32v123

private theorem f32p120 : Jet.Dense.pack ((grid021F.drop 120).take 3) 6251 56 3 2 f32v123 = f32v120 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q120 : Jet.Dense.pack (grid021F.drop 120) 6251 56 3 2 0 = f32v120 :=
  Jet.Dense.suffix (start := 120) (count := 3) f32q123 f32p120

noncomputable def f32v117 : Nat := sevenBlock! grid021F 6251 56 3 2 117 3 f32v120

private theorem f32p117 : Jet.Dense.pack ((grid021F.drop 117).take 3) 6251 56 3 2 f32v120 = f32v117 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q117 : Jet.Dense.pack (grid021F.drop 117) 6251 56 3 2 0 = f32v117 :=
  Jet.Dense.suffix (start := 117) (count := 3) f32q120 f32p117

noncomputable def f32v114 : Nat := sevenBlock! grid021F 6251 56 3 2 114 3 f32v117

private theorem f32p114 : Jet.Dense.pack ((grid021F.drop 114).take 3) 6251 56 3 2 f32v117 = f32v114 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q114 : Jet.Dense.pack (grid021F.drop 114) 6251 56 3 2 0 = f32v114 :=
  Jet.Dense.suffix (start := 114) (count := 3) f32q117 f32p114

noncomputable def f32v111 : Nat := sevenBlock! grid021F 6251 56 3 2 111 3 f32v114

private theorem f32p111 : Jet.Dense.pack ((grid021F.drop 111).take 3) 6251 56 3 2 f32v114 = f32v111 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q111 : Jet.Dense.pack (grid021F.drop 111) 6251 56 3 2 0 = f32v111 :=
  Jet.Dense.suffix (start := 111) (count := 3) f32q114 f32p111

noncomputable def f32v108 : Nat := sevenBlock! grid021F 6251 56 3 2 108 3 f32v111

private theorem f32p108 : Jet.Dense.pack ((grid021F.drop 108).take 3) 6251 56 3 2 f32v111 = f32v108 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q108 : Jet.Dense.pack (grid021F.drop 108) 6251 56 3 2 0 = f32v108 :=
  Jet.Dense.suffix (start := 108) (count := 3) f32q111 f32p108

noncomputable def f32v105 : Nat := sevenBlock! grid021F 6251 56 3 2 105 3 f32v108

private theorem f32p105 : Jet.Dense.pack ((grid021F.drop 105).take 3) 6251 56 3 2 f32v108 = f32v105 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q105 : Jet.Dense.pack (grid021F.drop 105) 6251 56 3 2 0 = f32v105 :=
  Jet.Dense.suffix (start := 105) (count := 3) f32q108 f32p105

noncomputable def f32v102 : Nat := sevenBlock! grid021F 6251 56 3 2 102 3 f32v105

private theorem f32p102 : Jet.Dense.pack ((grid021F.drop 102).take 3) 6251 56 3 2 f32v105 = f32v102 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q102 : Jet.Dense.pack (grid021F.drop 102) 6251 56 3 2 0 = f32v102 :=
  Jet.Dense.suffix (start := 102) (count := 3) f32q105 f32p102

noncomputable def f32v99 : Nat := sevenBlock! grid021F 6251 56 3 2 99 3 f32v102

private theorem f32p99 : Jet.Dense.pack ((grid021F.drop 99).take 3) 6251 56 3 2 f32v102 = f32v99 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q99 : Jet.Dense.pack (grid021F.drop 99) 6251 56 3 2 0 = f32v99 :=
  Jet.Dense.suffix (start := 99) (count := 3) f32q102 f32p99

noncomputable def f32v96 : Nat := sevenBlock! grid021F 6251 56 3 2 96 3 f32v99

private theorem f32p96 : Jet.Dense.pack ((grid021F.drop 96).take 3) 6251 56 3 2 f32v99 = f32v96 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q96 : Jet.Dense.pack (grid021F.drop 96) 6251 56 3 2 0 = f32v96 :=
  Jet.Dense.suffix (start := 96) (count := 3) f32q99 f32p96

noncomputable def f32v93 : Nat := sevenBlock! grid021F 6251 56 3 2 93 3 f32v96

private theorem f32p93 : Jet.Dense.pack ((grid021F.drop 93).take 3) 6251 56 3 2 f32v96 = f32v93 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q93 : Jet.Dense.pack (grid021F.drop 93) 6251 56 3 2 0 = f32v93 :=
  Jet.Dense.suffix (start := 93) (count := 3) f32q96 f32p93

noncomputable def f32v90 : Nat := sevenBlock! grid021F 6251 56 3 2 90 3 f32v93

private theorem f32p90 : Jet.Dense.pack ((grid021F.drop 90).take 3) 6251 56 3 2 f32v93 = f32v90 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q90 : Jet.Dense.pack (grid021F.drop 90) 6251 56 3 2 0 = f32v90 :=
  Jet.Dense.suffix (start := 90) (count := 3) f32q93 f32p90

noncomputable def f32v87 : Nat := sevenBlock! grid021F 6251 56 3 2 87 3 f32v90

private theorem f32p87 : Jet.Dense.pack ((grid021F.drop 87).take 3) 6251 56 3 2 f32v90 = f32v87 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q87 : Jet.Dense.pack (grid021F.drop 87) 6251 56 3 2 0 = f32v87 :=
  Jet.Dense.suffix (start := 87) (count := 3) f32q90 f32p87

noncomputable def f32v84 : Nat := sevenBlock! grid021F 6251 56 3 2 84 3 f32v87

private theorem f32p84 : Jet.Dense.pack ((grid021F.drop 84).take 3) 6251 56 3 2 f32v87 = f32v84 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q84 : Jet.Dense.pack (grid021F.drop 84) 6251 56 3 2 0 = f32v84 :=
  Jet.Dense.suffix (start := 84) (count := 3) f32q87 f32p84

noncomputable def f32v81 : Nat := sevenBlock! grid021F 6251 56 3 2 81 3 f32v84

private theorem f32p81 : Jet.Dense.pack ((grid021F.drop 81).take 3) 6251 56 3 2 f32v84 = f32v81 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f32q81 : Jet.Dense.pack (grid021F.drop 81) 6251 56 3 2 0 = f32v81 :=
  Jet.Dense.suffix (start := 81) (count := 3) f32q84 f32p81

end Erdos699.Seven
