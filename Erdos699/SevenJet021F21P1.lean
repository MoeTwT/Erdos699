module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F21P0

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f21v162 : Nat := sevenBlock! grid021F 6251 57 2 1 162 3 f21v165

private theorem f21p162 : Jet.Dense.pack ((grid021F.drop 162).take 3) 6251 57 2 1 f21v165 = f21v162 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q162 : Jet.Dense.pack (grid021F.drop 162) 6251 57 2 1 0 = f21v162 :=
  Jet.Dense.suffix (start := 162) (count := 3) f21q165 f21p162

noncomputable def f21v159 : Nat := sevenBlock! grid021F 6251 57 2 1 159 3 f21v162

private theorem f21p159 : Jet.Dense.pack ((grid021F.drop 159).take 3) 6251 57 2 1 f21v162 = f21v159 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q159 : Jet.Dense.pack (grid021F.drop 159) 6251 57 2 1 0 = f21v159 :=
  Jet.Dense.suffix (start := 159) (count := 3) f21q162 f21p159

noncomputable def f21v156 : Nat := sevenBlock! grid021F 6251 57 2 1 156 3 f21v159

private theorem f21p156 : Jet.Dense.pack ((grid021F.drop 156).take 3) 6251 57 2 1 f21v159 = f21v156 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q156 : Jet.Dense.pack (grid021F.drop 156) 6251 57 2 1 0 = f21v156 :=
  Jet.Dense.suffix (start := 156) (count := 3) f21q159 f21p156

noncomputable def f21v153 : Nat := sevenBlock! grid021F 6251 57 2 1 153 3 f21v156

private theorem f21p153 : Jet.Dense.pack ((grid021F.drop 153).take 3) 6251 57 2 1 f21v156 = f21v153 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q153 : Jet.Dense.pack (grid021F.drop 153) 6251 57 2 1 0 = f21v153 :=
  Jet.Dense.suffix (start := 153) (count := 3) f21q156 f21p153

noncomputable def f21v150 : Nat := sevenBlock! grid021F 6251 57 2 1 150 3 f21v153

private theorem f21p150 : Jet.Dense.pack ((grid021F.drop 150).take 3) 6251 57 2 1 f21v153 = f21v150 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q150 : Jet.Dense.pack (grid021F.drop 150) 6251 57 2 1 0 = f21v150 :=
  Jet.Dense.suffix (start := 150) (count := 3) f21q153 f21p150

noncomputable def f21v147 : Nat := sevenBlock! grid021F 6251 57 2 1 147 3 f21v150

private theorem f21p147 : Jet.Dense.pack ((grid021F.drop 147).take 3) 6251 57 2 1 f21v150 = f21v147 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q147 : Jet.Dense.pack (grid021F.drop 147) 6251 57 2 1 0 = f21v147 :=
  Jet.Dense.suffix (start := 147) (count := 3) f21q150 f21p147

noncomputable def f21v144 : Nat := sevenBlock! grid021F 6251 57 2 1 144 3 f21v147

private theorem f21p144 : Jet.Dense.pack ((grid021F.drop 144).take 3) 6251 57 2 1 f21v147 = f21v144 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q144 : Jet.Dense.pack (grid021F.drop 144) 6251 57 2 1 0 = f21v144 :=
  Jet.Dense.suffix (start := 144) (count := 3) f21q147 f21p144

noncomputable def f21v141 : Nat := sevenBlock! grid021F 6251 57 2 1 141 3 f21v144

private theorem f21p141 : Jet.Dense.pack ((grid021F.drop 141).take 3) 6251 57 2 1 f21v144 = f21v141 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q141 : Jet.Dense.pack (grid021F.drop 141) 6251 57 2 1 0 = f21v141 :=
  Jet.Dense.suffix (start := 141) (count := 3) f21q144 f21p141

noncomputable def f21v138 : Nat := sevenBlock! grid021F 6251 57 2 1 138 3 f21v141

private theorem f21p138 : Jet.Dense.pack ((grid021F.drop 138).take 3) 6251 57 2 1 f21v141 = f21v138 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q138 : Jet.Dense.pack (grid021F.drop 138) 6251 57 2 1 0 = f21v138 :=
  Jet.Dense.suffix (start := 138) (count := 3) f21q141 f21p138

noncomputable def f21v135 : Nat := sevenBlock! grid021F 6251 57 2 1 135 3 f21v138

private theorem f21p135 : Jet.Dense.pack ((grid021F.drop 135).take 3) 6251 57 2 1 f21v138 = f21v135 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q135 : Jet.Dense.pack (grid021F.drop 135) 6251 57 2 1 0 = f21v135 :=
  Jet.Dense.suffix (start := 135) (count := 3) f21q138 f21p135

noncomputable def f21v132 : Nat := sevenBlock! grid021F 6251 57 2 1 132 3 f21v135

private theorem f21p132 : Jet.Dense.pack ((grid021F.drop 132).take 3) 6251 57 2 1 f21v135 = f21v132 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q132 : Jet.Dense.pack (grid021F.drop 132) 6251 57 2 1 0 = f21v132 :=
  Jet.Dense.suffix (start := 132) (count := 3) f21q135 f21p132

noncomputable def f21v129 : Nat := sevenBlock! grid021F 6251 57 2 1 129 3 f21v132

private theorem f21p129 : Jet.Dense.pack ((grid021F.drop 129).take 3) 6251 57 2 1 f21v132 = f21v129 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q129 : Jet.Dense.pack (grid021F.drop 129) 6251 57 2 1 0 = f21v129 :=
  Jet.Dense.suffix (start := 129) (count := 3) f21q132 f21p129

noncomputable def f21v126 : Nat := sevenBlock! grid021F 6251 57 2 1 126 3 f21v129

private theorem f21p126 : Jet.Dense.pack ((grid021F.drop 126).take 3) 6251 57 2 1 f21v129 = f21v126 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q126 : Jet.Dense.pack (grid021F.drop 126) 6251 57 2 1 0 = f21v126 :=
  Jet.Dense.suffix (start := 126) (count := 3) f21q129 f21p126

noncomputable def f21v123 : Nat := sevenBlock! grid021F 6251 57 2 1 123 3 f21v126

private theorem f21p123 : Jet.Dense.pack ((grid021F.drop 123).take 3) 6251 57 2 1 f21v126 = f21v123 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q123 : Jet.Dense.pack (grid021F.drop 123) 6251 57 2 1 0 = f21v123 :=
  Jet.Dense.suffix (start := 123) (count := 3) f21q126 f21p123

noncomputable def f21v120 : Nat := sevenBlock! grid021F 6251 57 2 1 120 3 f21v123

private theorem f21p120 : Jet.Dense.pack ((grid021F.drop 120).take 3) 6251 57 2 1 f21v123 = f21v120 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q120 : Jet.Dense.pack (grid021F.drop 120) 6251 57 2 1 0 = f21v120 :=
  Jet.Dense.suffix (start := 120) (count := 3) f21q123 f21p120

noncomputable def f21v117 : Nat := sevenBlock! grid021F 6251 57 2 1 117 3 f21v120

private theorem f21p117 : Jet.Dense.pack ((grid021F.drop 117).take 3) 6251 57 2 1 f21v120 = f21v117 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q117 : Jet.Dense.pack (grid021F.drop 117) 6251 57 2 1 0 = f21v117 :=
  Jet.Dense.suffix (start := 117) (count := 3) f21q120 f21p117

noncomputable def f21v114 : Nat := sevenBlock! grid021F 6251 57 2 1 114 3 f21v117

private theorem f21p114 : Jet.Dense.pack ((grid021F.drop 114).take 3) 6251 57 2 1 f21v117 = f21v114 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q114 : Jet.Dense.pack (grid021F.drop 114) 6251 57 2 1 0 = f21v114 :=
  Jet.Dense.suffix (start := 114) (count := 3) f21q117 f21p114

noncomputable def f21v111 : Nat := sevenBlock! grid021F 6251 57 2 1 111 3 f21v114

private theorem f21p111 : Jet.Dense.pack ((grid021F.drop 111).take 3) 6251 57 2 1 f21v114 = f21v111 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q111 : Jet.Dense.pack (grid021F.drop 111) 6251 57 2 1 0 = f21v111 :=
  Jet.Dense.suffix (start := 111) (count := 3) f21q114 f21p111

noncomputable def f21v108 : Nat := sevenBlock! grid021F 6251 57 2 1 108 3 f21v111

private theorem f21p108 : Jet.Dense.pack ((grid021F.drop 108).take 3) 6251 57 2 1 f21v111 = f21v108 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q108 : Jet.Dense.pack (grid021F.drop 108) 6251 57 2 1 0 = f21v108 :=
  Jet.Dense.suffix (start := 108) (count := 3) f21q111 f21p108

noncomputable def f21v105 : Nat := sevenBlock! grid021F 6251 57 2 1 105 3 f21v108

private theorem f21p105 : Jet.Dense.pack ((grid021F.drop 105).take 3) 6251 57 2 1 f21v108 = f21v105 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q105 : Jet.Dense.pack (grid021F.drop 105) 6251 57 2 1 0 = f21v105 :=
  Jet.Dense.suffix (start := 105) (count := 3) f21q108 f21p105

noncomputable def f21v102 : Nat := sevenBlock! grid021F 6251 57 2 1 102 3 f21v105

private theorem f21p102 : Jet.Dense.pack ((grid021F.drop 102).take 3) 6251 57 2 1 f21v105 = f21v102 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q102 : Jet.Dense.pack (grid021F.drop 102) 6251 57 2 1 0 = f21v102 :=
  Jet.Dense.suffix (start := 102) (count := 3) f21q105 f21p102

noncomputable def f21v99 : Nat := sevenBlock! grid021F 6251 57 2 1 99 3 f21v102

private theorem f21p99 : Jet.Dense.pack ((grid021F.drop 99).take 3) 6251 57 2 1 f21v102 = f21v99 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q99 : Jet.Dense.pack (grid021F.drop 99) 6251 57 2 1 0 = f21v99 :=
  Jet.Dense.suffix (start := 99) (count := 3) f21q102 f21p99

noncomputable def f21v96 : Nat := sevenBlock! grid021F 6251 57 2 1 96 3 f21v99

private theorem f21p96 : Jet.Dense.pack ((grid021F.drop 96).take 3) 6251 57 2 1 f21v99 = f21v96 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q96 : Jet.Dense.pack (grid021F.drop 96) 6251 57 2 1 0 = f21v96 :=
  Jet.Dense.suffix (start := 96) (count := 3) f21q99 f21p96

noncomputable def f21v93 : Nat := sevenBlock! grid021F 6251 57 2 1 93 3 f21v96

private theorem f21p93 : Jet.Dense.pack ((grid021F.drop 93).take 3) 6251 57 2 1 f21v96 = f21v93 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q93 : Jet.Dense.pack (grid021F.drop 93) 6251 57 2 1 0 = f21v93 :=
  Jet.Dense.suffix (start := 93) (count := 3) f21q96 f21p93

noncomputable def f21v90 : Nat := sevenBlock! grid021F 6251 57 2 1 90 3 f21v93

private theorem f21p90 : Jet.Dense.pack ((grid021F.drop 90).take 3) 6251 57 2 1 f21v93 = f21v90 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q90 : Jet.Dense.pack (grid021F.drop 90) 6251 57 2 1 0 = f21v90 :=
  Jet.Dense.suffix (start := 90) (count := 3) f21q93 f21p90

noncomputable def f21v87 : Nat := sevenBlock! grid021F 6251 57 2 1 87 3 f21v90

private theorem f21p87 : Jet.Dense.pack ((grid021F.drop 87).take 3) 6251 57 2 1 f21v90 = f21v87 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q87 : Jet.Dense.pack (grid021F.drop 87) 6251 57 2 1 0 = f21v87 :=
  Jet.Dense.suffix (start := 87) (count := 3) f21q90 f21p87

noncomputable def f21v84 : Nat := sevenBlock! grid021F 6251 57 2 1 84 3 f21v87

private theorem f21p84 : Jet.Dense.pack ((grid021F.drop 84).take 3) 6251 57 2 1 f21v87 = f21v84 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q84 : Jet.Dense.pack (grid021F.drop 84) 6251 57 2 1 0 = f21v84 :=
  Jet.Dense.suffix (start := 84) (count := 3) f21q87 f21p84

noncomputable def f21v81 : Nat := sevenBlock! grid021F 6251 57 2 1 81 3 f21v84

private theorem f21p81 : Jet.Dense.pack ((grid021F.drop 81).take 3) 6251 57 2 1 f21v84 = f21v81 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f21q81 : Jet.Dense.pack (grid021F.drop 81) 6251 57 2 1 0 = f21v81 :=
  Jet.Dense.suffix (start := 81) (count := 3) f21q84 f21p81

end Erdos699.Seven
