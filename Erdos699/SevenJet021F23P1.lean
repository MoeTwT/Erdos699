module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F23P0

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f23v162 : Nat := sevenBlock! grid021F 6251 56 2 3 162 3 f23v165

private theorem f23p162 : Jet.Dense.pack ((grid021F.drop 162).take 3) 6251 56 2 3 f23v165 = f23v162 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q162 : Jet.Dense.pack (grid021F.drop 162) 6251 56 2 3 0 = f23v162 :=
  Jet.Dense.suffix (start := 162) (count := 3) f23q165 f23p162

noncomputable def f23v159 : Nat := sevenBlock! grid021F 6251 56 2 3 159 3 f23v162

private theorem f23p159 : Jet.Dense.pack ((grid021F.drop 159).take 3) 6251 56 2 3 f23v162 = f23v159 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q159 : Jet.Dense.pack (grid021F.drop 159) 6251 56 2 3 0 = f23v159 :=
  Jet.Dense.suffix (start := 159) (count := 3) f23q162 f23p159

noncomputable def f23v156 : Nat := sevenBlock! grid021F 6251 56 2 3 156 3 f23v159

private theorem f23p156 : Jet.Dense.pack ((grid021F.drop 156).take 3) 6251 56 2 3 f23v159 = f23v156 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q156 : Jet.Dense.pack (grid021F.drop 156) 6251 56 2 3 0 = f23v156 :=
  Jet.Dense.suffix (start := 156) (count := 3) f23q159 f23p156

noncomputable def f23v153 : Nat := sevenBlock! grid021F 6251 56 2 3 153 3 f23v156

private theorem f23p153 : Jet.Dense.pack ((grid021F.drop 153).take 3) 6251 56 2 3 f23v156 = f23v153 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q153 : Jet.Dense.pack (grid021F.drop 153) 6251 56 2 3 0 = f23v153 :=
  Jet.Dense.suffix (start := 153) (count := 3) f23q156 f23p153

noncomputable def f23v150 : Nat := sevenBlock! grid021F 6251 56 2 3 150 3 f23v153

private theorem f23p150 : Jet.Dense.pack ((grid021F.drop 150).take 3) 6251 56 2 3 f23v153 = f23v150 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q150 : Jet.Dense.pack (grid021F.drop 150) 6251 56 2 3 0 = f23v150 :=
  Jet.Dense.suffix (start := 150) (count := 3) f23q153 f23p150

noncomputable def f23v147 : Nat := sevenBlock! grid021F 6251 56 2 3 147 3 f23v150

private theorem f23p147 : Jet.Dense.pack ((grid021F.drop 147).take 3) 6251 56 2 3 f23v150 = f23v147 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q147 : Jet.Dense.pack (grid021F.drop 147) 6251 56 2 3 0 = f23v147 :=
  Jet.Dense.suffix (start := 147) (count := 3) f23q150 f23p147

noncomputable def f23v144 : Nat := sevenBlock! grid021F 6251 56 2 3 144 3 f23v147

private theorem f23p144 : Jet.Dense.pack ((grid021F.drop 144).take 3) 6251 56 2 3 f23v147 = f23v144 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q144 : Jet.Dense.pack (grid021F.drop 144) 6251 56 2 3 0 = f23v144 :=
  Jet.Dense.suffix (start := 144) (count := 3) f23q147 f23p144

noncomputable def f23v141 : Nat := sevenBlock! grid021F 6251 56 2 3 141 3 f23v144

private theorem f23p141 : Jet.Dense.pack ((grid021F.drop 141).take 3) 6251 56 2 3 f23v144 = f23v141 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q141 : Jet.Dense.pack (grid021F.drop 141) 6251 56 2 3 0 = f23v141 :=
  Jet.Dense.suffix (start := 141) (count := 3) f23q144 f23p141

noncomputable def f23v138 : Nat := sevenBlock! grid021F 6251 56 2 3 138 3 f23v141

private theorem f23p138 : Jet.Dense.pack ((grid021F.drop 138).take 3) 6251 56 2 3 f23v141 = f23v138 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q138 : Jet.Dense.pack (grid021F.drop 138) 6251 56 2 3 0 = f23v138 :=
  Jet.Dense.suffix (start := 138) (count := 3) f23q141 f23p138

noncomputable def f23v135 : Nat := sevenBlock! grid021F 6251 56 2 3 135 3 f23v138

private theorem f23p135 : Jet.Dense.pack ((grid021F.drop 135).take 3) 6251 56 2 3 f23v138 = f23v135 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q135 : Jet.Dense.pack (grid021F.drop 135) 6251 56 2 3 0 = f23v135 :=
  Jet.Dense.suffix (start := 135) (count := 3) f23q138 f23p135

noncomputable def f23v132 : Nat := sevenBlock! grid021F 6251 56 2 3 132 3 f23v135

private theorem f23p132 : Jet.Dense.pack ((grid021F.drop 132).take 3) 6251 56 2 3 f23v135 = f23v132 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q132 : Jet.Dense.pack (grid021F.drop 132) 6251 56 2 3 0 = f23v132 :=
  Jet.Dense.suffix (start := 132) (count := 3) f23q135 f23p132

noncomputable def f23v129 : Nat := sevenBlock! grid021F 6251 56 2 3 129 3 f23v132

private theorem f23p129 : Jet.Dense.pack ((grid021F.drop 129).take 3) 6251 56 2 3 f23v132 = f23v129 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q129 : Jet.Dense.pack (grid021F.drop 129) 6251 56 2 3 0 = f23v129 :=
  Jet.Dense.suffix (start := 129) (count := 3) f23q132 f23p129

noncomputable def f23v126 : Nat := sevenBlock! grid021F 6251 56 2 3 126 3 f23v129

private theorem f23p126 : Jet.Dense.pack ((grid021F.drop 126).take 3) 6251 56 2 3 f23v129 = f23v126 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q126 : Jet.Dense.pack (grid021F.drop 126) 6251 56 2 3 0 = f23v126 :=
  Jet.Dense.suffix (start := 126) (count := 3) f23q129 f23p126

noncomputable def f23v123 : Nat := sevenBlock! grid021F 6251 56 2 3 123 3 f23v126

private theorem f23p123 : Jet.Dense.pack ((grid021F.drop 123).take 3) 6251 56 2 3 f23v126 = f23v123 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q123 : Jet.Dense.pack (grid021F.drop 123) 6251 56 2 3 0 = f23v123 :=
  Jet.Dense.suffix (start := 123) (count := 3) f23q126 f23p123

noncomputable def f23v120 : Nat := sevenBlock! grid021F 6251 56 2 3 120 3 f23v123

private theorem f23p120 : Jet.Dense.pack ((grid021F.drop 120).take 3) 6251 56 2 3 f23v123 = f23v120 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q120 : Jet.Dense.pack (grid021F.drop 120) 6251 56 2 3 0 = f23v120 :=
  Jet.Dense.suffix (start := 120) (count := 3) f23q123 f23p120

noncomputable def f23v117 : Nat := sevenBlock! grid021F 6251 56 2 3 117 3 f23v120

private theorem f23p117 : Jet.Dense.pack ((grid021F.drop 117).take 3) 6251 56 2 3 f23v120 = f23v117 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q117 : Jet.Dense.pack (grid021F.drop 117) 6251 56 2 3 0 = f23v117 :=
  Jet.Dense.suffix (start := 117) (count := 3) f23q120 f23p117

noncomputable def f23v114 : Nat := sevenBlock! grid021F 6251 56 2 3 114 3 f23v117

private theorem f23p114 : Jet.Dense.pack ((grid021F.drop 114).take 3) 6251 56 2 3 f23v117 = f23v114 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q114 : Jet.Dense.pack (grid021F.drop 114) 6251 56 2 3 0 = f23v114 :=
  Jet.Dense.suffix (start := 114) (count := 3) f23q117 f23p114

noncomputable def f23v111 : Nat := sevenBlock! grid021F 6251 56 2 3 111 3 f23v114

private theorem f23p111 : Jet.Dense.pack ((grid021F.drop 111).take 3) 6251 56 2 3 f23v114 = f23v111 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q111 : Jet.Dense.pack (grid021F.drop 111) 6251 56 2 3 0 = f23v111 :=
  Jet.Dense.suffix (start := 111) (count := 3) f23q114 f23p111

noncomputable def f23v108 : Nat := sevenBlock! grid021F 6251 56 2 3 108 3 f23v111

private theorem f23p108 : Jet.Dense.pack ((grid021F.drop 108).take 3) 6251 56 2 3 f23v111 = f23v108 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q108 : Jet.Dense.pack (grid021F.drop 108) 6251 56 2 3 0 = f23v108 :=
  Jet.Dense.suffix (start := 108) (count := 3) f23q111 f23p108

noncomputable def f23v105 : Nat := sevenBlock! grid021F 6251 56 2 3 105 3 f23v108

private theorem f23p105 : Jet.Dense.pack ((grid021F.drop 105).take 3) 6251 56 2 3 f23v108 = f23v105 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q105 : Jet.Dense.pack (grid021F.drop 105) 6251 56 2 3 0 = f23v105 :=
  Jet.Dense.suffix (start := 105) (count := 3) f23q108 f23p105

noncomputable def f23v102 : Nat := sevenBlock! grid021F 6251 56 2 3 102 3 f23v105

private theorem f23p102 : Jet.Dense.pack ((grid021F.drop 102).take 3) 6251 56 2 3 f23v105 = f23v102 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q102 : Jet.Dense.pack (grid021F.drop 102) 6251 56 2 3 0 = f23v102 :=
  Jet.Dense.suffix (start := 102) (count := 3) f23q105 f23p102

noncomputable def f23v99 : Nat := sevenBlock! grid021F 6251 56 2 3 99 3 f23v102

private theorem f23p99 : Jet.Dense.pack ((grid021F.drop 99).take 3) 6251 56 2 3 f23v102 = f23v99 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q99 : Jet.Dense.pack (grid021F.drop 99) 6251 56 2 3 0 = f23v99 :=
  Jet.Dense.suffix (start := 99) (count := 3) f23q102 f23p99

noncomputable def f23v96 : Nat := sevenBlock! grid021F 6251 56 2 3 96 3 f23v99

private theorem f23p96 : Jet.Dense.pack ((grid021F.drop 96).take 3) 6251 56 2 3 f23v99 = f23v96 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q96 : Jet.Dense.pack (grid021F.drop 96) 6251 56 2 3 0 = f23v96 :=
  Jet.Dense.suffix (start := 96) (count := 3) f23q99 f23p96

noncomputable def f23v93 : Nat := sevenBlock! grid021F 6251 56 2 3 93 3 f23v96

private theorem f23p93 : Jet.Dense.pack ((grid021F.drop 93).take 3) 6251 56 2 3 f23v96 = f23v93 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q93 : Jet.Dense.pack (grid021F.drop 93) 6251 56 2 3 0 = f23v93 :=
  Jet.Dense.suffix (start := 93) (count := 3) f23q96 f23p93

noncomputable def f23v90 : Nat := sevenBlock! grid021F 6251 56 2 3 90 3 f23v93

private theorem f23p90 : Jet.Dense.pack ((grid021F.drop 90).take 3) 6251 56 2 3 f23v93 = f23v90 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q90 : Jet.Dense.pack (grid021F.drop 90) 6251 56 2 3 0 = f23v90 :=
  Jet.Dense.suffix (start := 90) (count := 3) f23q93 f23p90

noncomputable def f23v87 : Nat := sevenBlock! grid021F 6251 56 2 3 87 3 f23v90

private theorem f23p87 : Jet.Dense.pack ((grid021F.drop 87).take 3) 6251 56 2 3 f23v90 = f23v87 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q87 : Jet.Dense.pack (grid021F.drop 87) 6251 56 2 3 0 = f23v87 :=
  Jet.Dense.suffix (start := 87) (count := 3) f23q90 f23p87

noncomputable def f23v84 : Nat := sevenBlock! grid021F 6251 56 2 3 84 3 f23v87

private theorem f23p84 : Jet.Dense.pack ((grid021F.drop 84).take 3) 6251 56 2 3 f23v87 = f23v84 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q84 : Jet.Dense.pack (grid021F.drop 84) 6251 56 2 3 0 = f23v84 :=
  Jet.Dense.suffix (start := 84) (count := 3) f23q87 f23p84

noncomputable def f23v81 : Nat := sevenBlock! grid021F 6251 56 2 3 81 3 f23v84

private theorem f23p81 : Jet.Dense.pack ((grid021F.drop 81).take 3) 6251 56 2 3 f23v84 = f23v81 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f23q81 : Jet.Dense.pack (grid021F.drop 81) 6251 56 2 3 0 = f23v81 :=
  Jet.Dense.suffix (start := 81) (count := 3) f23q84 f23p81

end Erdos699.Seven
