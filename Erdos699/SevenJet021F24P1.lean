module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F24P0

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f24v162 : Nat := sevenBlock! grid021F 6251 61 2 4 162 3 f24v165

private theorem f24p162 : Jet.Dense.pack ((grid021F.drop 162).take 3) 6251 61 2 4 f24v165 = f24v162 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q162 : Jet.Dense.pack (grid021F.drop 162) 6251 61 2 4 0 = f24v162 :=
  Jet.Dense.suffix (start := 162) (count := 3) f24q165 f24p162

noncomputable def f24v159 : Nat := sevenBlock! grid021F 6251 61 2 4 159 3 f24v162

private theorem f24p159 : Jet.Dense.pack ((grid021F.drop 159).take 3) 6251 61 2 4 f24v162 = f24v159 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q159 : Jet.Dense.pack (grid021F.drop 159) 6251 61 2 4 0 = f24v159 :=
  Jet.Dense.suffix (start := 159) (count := 3) f24q162 f24p159

noncomputable def f24v156 : Nat := sevenBlock! grid021F 6251 61 2 4 156 3 f24v159

private theorem f24p156 : Jet.Dense.pack ((grid021F.drop 156).take 3) 6251 61 2 4 f24v159 = f24v156 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q156 : Jet.Dense.pack (grid021F.drop 156) 6251 61 2 4 0 = f24v156 :=
  Jet.Dense.suffix (start := 156) (count := 3) f24q159 f24p156

noncomputable def f24v153 : Nat := sevenBlock! grid021F 6251 61 2 4 153 3 f24v156

private theorem f24p153 : Jet.Dense.pack ((grid021F.drop 153).take 3) 6251 61 2 4 f24v156 = f24v153 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q153 : Jet.Dense.pack (grid021F.drop 153) 6251 61 2 4 0 = f24v153 :=
  Jet.Dense.suffix (start := 153) (count := 3) f24q156 f24p153

noncomputable def f24v150 : Nat := sevenBlock! grid021F 6251 61 2 4 150 3 f24v153

private theorem f24p150 : Jet.Dense.pack ((grid021F.drop 150).take 3) 6251 61 2 4 f24v153 = f24v150 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q150 : Jet.Dense.pack (grid021F.drop 150) 6251 61 2 4 0 = f24v150 :=
  Jet.Dense.suffix (start := 150) (count := 3) f24q153 f24p150

noncomputable def f24v147 : Nat := sevenBlock! grid021F 6251 61 2 4 147 3 f24v150

private theorem f24p147 : Jet.Dense.pack ((grid021F.drop 147).take 3) 6251 61 2 4 f24v150 = f24v147 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q147 : Jet.Dense.pack (grid021F.drop 147) 6251 61 2 4 0 = f24v147 :=
  Jet.Dense.suffix (start := 147) (count := 3) f24q150 f24p147

noncomputable def f24v144 : Nat := sevenBlock! grid021F 6251 61 2 4 144 3 f24v147

private theorem f24p144 : Jet.Dense.pack ((grid021F.drop 144).take 3) 6251 61 2 4 f24v147 = f24v144 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q144 : Jet.Dense.pack (grid021F.drop 144) 6251 61 2 4 0 = f24v144 :=
  Jet.Dense.suffix (start := 144) (count := 3) f24q147 f24p144

noncomputable def f24v141 : Nat := sevenBlock! grid021F 6251 61 2 4 141 3 f24v144

private theorem f24p141 : Jet.Dense.pack ((grid021F.drop 141).take 3) 6251 61 2 4 f24v144 = f24v141 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q141 : Jet.Dense.pack (grid021F.drop 141) 6251 61 2 4 0 = f24v141 :=
  Jet.Dense.suffix (start := 141) (count := 3) f24q144 f24p141

noncomputable def f24v138 : Nat := sevenBlock! grid021F 6251 61 2 4 138 3 f24v141

private theorem f24p138 : Jet.Dense.pack ((grid021F.drop 138).take 3) 6251 61 2 4 f24v141 = f24v138 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q138 : Jet.Dense.pack (grid021F.drop 138) 6251 61 2 4 0 = f24v138 :=
  Jet.Dense.suffix (start := 138) (count := 3) f24q141 f24p138

noncomputable def f24v135 : Nat := sevenBlock! grid021F 6251 61 2 4 135 3 f24v138

private theorem f24p135 : Jet.Dense.pack ((grid021F.drop 135).take 3) 6251 61 2 4 f24v138 = f24v135 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q135 : Jet.Dense.pack (grid021F.drop 135) 6251 61 2 4 0 = f24v135 :=
  Jet.Dense.suffix (start := 135) (count := 3) f24q138 f24p135

noncomputable def f24v132 : Nat := sevenBlock! grid021F 6251 61 2 4 132 3 f24v135

private theorem f24p132 : Jet.Dense.pack ((grid021F.drop 132).take 3) 6251 61 2 4 f24v135 = f24v132 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q132 : Jet.Dense.pack (grid021F.drop 132) 6251 61 2 4 0 = f24v132 :=
  Jet.Dense.suffix (start := 132) (count := 3) f24q135 f24p132

noncomputable def f24v129 : Nat := sevenBlock! grid021F 6251 61 2 4 129 3 f24v132

private theorem f24p129 : Jet.Dense.pack ((grid021F.drop 129).take 3) 6251 61 2 4 f24v132 = f24v129 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q129 : Jet.Dense.pack (grid021F.drop 129) 6251 61 2 4 0 = f24v129 :=
  Jet.Dense.suffix (start := 129) (count := 3) f24q132 f24p129

noncomputable def f24v126 : Nat := sevenBlock! grid021F 6251 61 2 4 126 3 f24v129

private theorem f24p126 : Jet.Dense.pack ((grid021F.drop 126).take 3) 6251 61 2 4 f24v129 = f24v126 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q126 : Jet.Dense.pack (grid021F.drop 126) 6251 61 2 4 0 = f24v126 :=
  Jet.Dense.suffix (start := 126) (count := 3) f24q129 f24p126

noncomputable def f24v123 : Nat := sevenBlock! grid021F 6251 61 2 4 123 3 f24v126

private theorem f24p123 : Jet.Dense.pack ((grid021F.drop 123).take 3) 6251 61 2 4 f24v126 = f24v123 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q123 : Jet.Dense.pack (grid021F.drop 123) 6251 61 2 4 0 = f24v123 :=
  Jet.Dense.suffix (start := 123) (count := 3) f24q126 f24p123

noncomputable def f24v120 : Nat := sevenBlock! grid021F 6251 61 2 4 120 3 f24v123

private theorem f24p120 : Jet.Dense.pack ((grid021F.drop 120).take 3) 6251 61 2 4 f24v123 = f24v120 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q120 : Jet.Dense.pack (grid021F.drop 120) 6251 61 2 4 0 = f24v120 :=
  Jet.Dense.suffix (start := 120) (count := 3) f24q123 f24p120

noncomputable def f24v117 : Nat := sevenBlock! grid021F 6251 61 2 4 117 3 f24v120

private theorem f24p117 : Jet.Dense.pack ((grid021F.drop 117).take 3) 6251 61 2 4 f24v120 = f24v117 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q117 : Jet.Dense.pack (grid021F.drop 117) 6251 61 2 4 0 = f24v117 :=
  Jet.Dense.suffix (start := 117) (count := 3) f24q120 f24p117

noncomputable def f24v114 : Nat := sevenBlock! grid021F 6251 61 2 4 114 3 f24v117

private theorem f24p114 : Jet.Dense.pack ((grid021F.drop 114).take 3) 6251 61 2 4 f24v117 = f24v114 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q114 : Jet.Dense.pack (grid021F.drop 114) 6251 61 2 4 0 = f24v114 :=
  Jet.Dense.suffix (start := 114) (count := 3) f24q117 f24p114

noncomputable def f24v111 : Nat := sevenBlock! grid021F 6251 61 2 4 111 3 f24v114

private theorem f24p111 : Jet.Dense.pack ((grid021F.drop 111).take 3) 6251 61 2 4 f24v114 = f24v111 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q111 : Jet.Dense.pack (grid021F.drop 111) 6251 61 2 4 0 = f24v111 :=
  Jet.Dense.suffix (start := 111) (count := 3) f24q114 f24p111

noncomputable def f24v108 : Nat := sevenBlock! grid021F 6251 61 2 4 108 3 f24v111

private theorem f24p108 : Jet.Dense.pack ((grid021F.drop 108).take 3) 6251 61 2 4 f24v111 = f24v108 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q108 : Jet.Dense.pack (grid021F.drop 108) 6251 61 2 4 0 = f24v108 :=
  Jet.Dense.suffix (start := 108) (count := 3) f24q111 f24p108

noncomputable def f24v105 : Nat := sevenBlock! grid021F 6251 61 2 4 105 3 f24v108

private theorem f24p105 : Jet.Dense.pack ((grid021F.drop 105).take 3) 6251 61 2 4 f24v108 = f24v105 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q105 : Jet.Dense.pack (grid021F.drop 105) 6251 61 2 4 0 = f24v105 :=
  Jet.Dense.suffix (start := 105) (count := 3) f24q108 f24p105

noncomputable def f24v102 : Nat := sevenBlock! grid021F 6251 61 2 4 102 3 f24v105

private theorem f24p102 : Jet.Dense.pack ((grid021F.drop 102).take 3) 6251 61 2 4 f24v105 = f24v102 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q102 : Jet.Dense.pack (grid021F.drop 102) 6251 61 2 4 0 = f24v102 :=
  Jet.Dense.suffix (start := 102) (count := 3) f24q105 f24p102

noncomputable def f24v99 : Nat := sevenBlock! grid021F 6251 61 2 4 99 3 f24v102

private theorem f24p99 : Jet.Dense.pack ((grid021F.drop 99).take 3) 6251 61 2 4 f24v102 = f24v99 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q99 : Jet.Dense.pack (grid021F.drop 99) 6251 61 2 4 0 = f24v99 :=
  Jet.Dense.suffix (start := 99) (count := 3) f24q102 f24p99

noncomputable def f24v96 : Nat := sevenBlock! grid021F 6251 61 2 4 96 3 f24v99

private theorem f24p96 : Jet.Dense.pack ((grid021F.drop 96).take 3) 6251 61 2 4 f24v99 = f24v96 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q96 : Jet.Dense.pack (grid021F.drop 96) 6251 61 2 4 0 = f24v96 :=
  Jet.Dense.suffix (start := 96) (count := 3) f24q99 f24p96

noncomputable def f24v93 : Nat := sevenBlock! grid021F 6251 61 2 4 93 3 f24v96

private theorem f24p93 : Jet.Dense.pack ((grid021F.drop 93).take 3) 6251 61 2 4 f24v96 = f24v93 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q93 : Jet.Dense.pack (grid021F.drop 93) 6251 61 2 4 0 = f24v93 :=
  Jet.Dense.suffix (start := 93) (count := 3) f24q96 f24p93

noncomputable def f24v90 : Nat := sevenBlock! grid021F 6251 61 2 4 90 3 f24v93

private theorem f24p90 : Jet.Dense.pack ((grid021F.drop 90).take 3) 6251 61 2 4 f24v93 = f24v90 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q90 : Jet.Dense.pack (grid021F.drop 90) 6251 61 2 4 0 = f24v90 :=
  Jet.Dense.suffix (start := 90) (count := 3) f24q93 f24p90

noncomputable def f24v87 : Nat := sevenBlock! grid021F 6251 61 2 4 87 3 f24v90

private theorem f24p87 : Jet.Dense.pack ((grid021F.drop 87).take 3) 6251 61 2 4 f24v90 = f24v87 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q87 : Jet.Dense.pack (grid021F.drop 87) 6251 61 2 4 0 = f24v87 :=
  Jet.Dense.suffix (start := 87) (count := 3) f24q90 f24p87

noncomputable def f24v84 : Nat := sevenBlock! grid021F 6251 61 2 4 84 3 f24v87

private theorem f24p84 : Jet.Dense.pack ((grid021F.drop 84).take 3) 6251 61 2 4 f24v87 = f24v84 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q84 : Jet.Dense.pack (grid021F.drop 84) 6251 61 2 4 0 = f24v84 :=
  Jet.Dense.suffix (start := 84) (count := 3) f24q87 f24p84

noncomputable def f24v81 : Nat := sevenBlock! grid021F 6251 61 2 4 81 3 f24v84

private theorem f24p81 : Jet.Dense.pack ((grid021F.drop 81).take 3) 6251 61 2 4 f24v84 = f24v81 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f24q81 : Jet.Dense.pack (grid021F.drop 81) 6251 61 2 4 0 = f24v81 :=
  Jet.Dense.suffix (start := 81) (count := 3) f24q84 f24p81

end Erdos699.Seven
