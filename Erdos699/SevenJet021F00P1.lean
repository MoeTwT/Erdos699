module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F00P0

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f00v162 : Nat := sevenBlock! grid021F 6251 56 0 0 162 3 f00v165

private theorem f00p162 : Jet.Dense.pack ((grid021F.drop 162).take 3) 6251 56 0 0 f00v165 = f00v162 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q162 : Jet.Dense.pack (grid021F.drop 162) 6251 56 0 0 0 = f00v162 :=
  Jet.Dense.suffix (start := 162) (count := 3) f00q165 f00p162

noncomputable def f00v159 : Nat := sevenBlock! grid021F 6251 56 0 0 159 3 f00v162

private theorem f00p159 : Jet.Dense.pack ((grid021F.drop 159).take 3) 6251 56 0 0 f00v162 = f00v159 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q159 : Jet.Dense.pack (grid021F.drop 159) 6251 56 0 0 0 = f00v159 :=
  Jet.Dense.suffix (start := 159) (count := 3) f00q162 f00p159

noncomputable def f00v156 : Nat := sevenBlock! grid021F 6251 56 0 0 156 3 f00v159

private theorem f00p156 : Jet.Dense.pack ((grid021F.drop 156).take 3) 6251 56 0 0 f00v159 = f00v156 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q156 : Jet.Dense.pack (grid021F.drop 156) 6251 56 0 0 0 = f00v156 :=
  Jet.Dense.suffix (start := 156) (count := 3) f00q159 f00p156

noncomputable def f00v153 : Nat := sevenBlock! grid021F 6251 56 0 0 153 3 f00v156

private theorem f00p153 : Jet.Dense.pack ((grid021F.drop 153).take 3) 6251 56 0 0 f00v156 = f00v153 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q153 : Jet.Dense.pack (grid021F.drop 153) 6251 56 0 0 0 = f00v153 :=
  Jet.Dense.suffix (start := 153) (count := 3) f00q156 f00p153

noncomputable def f00v150 : Nat := sevenBlock! grid021F 6251 56 0 0 150 3 f00v153

private theorem f00p150 : Jet.Dense.pack ((grid021F.drop 150).take 3) 6251 56 0 0 f00v153 = f00v150 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q150 : Jet.Dense.pack (grid021F.drop 150) 6251 56 0 0 0 = f00v150 :=
  Jet.Dense.suffix (start := 150) (count := 3) f00q153 f00p150

noncomputable def f00v147 : Nat := sevenBlock! grid021F 6251 56 0 0 147 3 f00v150

private theorem f00p147 : Jet.Dense.pack ((grid021F.drop 147).take 3) 6251 56 0 0 f00v150 = f00v147 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q147 : Jet.Dense.pack (grid021F.drop 147) 6251 56 0 0 0 = f00v147 :=
  Jet.Dense.suffix (start := 147) (count := 3) f00q150 f00p147

noncomputable def f00v144 : Nat := sevenBlock! grid021F 6251 56 0 0 144 3 f00v147

private theorem f00p144 : Jet.Dense.pack ((grid021F.drop 144).take 3) 6251 56 0 0 f00v147 = f00v144 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q144 : Jet.Dense.pack (grid021F.drop 144) 6251 56 0 0 0 = f00v144 :=
  Jet.Dense.suffix (start := 144) (count := 3) f00q147 f00p144

noncomputable def f00v141 : Nat := sevenBlock! grid021F 6251 56 0 0 141 3 f00v144

private theorem f00p141 : Jet.Dense.pack ((grid021F.drop 141).take 3) 6251 56 0 0 f00v144 = f00v141 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q141 : Jet.Dense.pack (grid021F.drop 141) 6251 56 0 0 0 = f00v141 :=
  Jet.Dense.suffix (start := 141) (count := 3) f00q144 f00p141

noncomputable def f00v138 : Nat := sevenBlock! grid021F 6251 56 0 0 138 3 f00v141

private theorem f00p138 : Jet.Dense.pack ((grid021F.drop 138).take 3) 6251 56 0 0 f00v141 = f00v138 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q138 : Jet.Dense.pack (grid021F.drop 138) 6251 56 0 0 0 = f00v138 :=
  Jet.Dense.suffix (start := 138) (count := 3) f00q141 f00p138

noncomputable def f00v135 : Nat := sevenBlock! grid021F 6251 56 0 0 135 3 f00v138

private theorem f00p135 : Jet.Dense.pack ((grid021F.drop 135).take 3) 6251 56 0 0 f00v138 = f00v135 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q135 : Jet.Dense.pack (grid021F.drop 135) 6251 56 0 0 0 = f00v135 :=
  Jet.Dense.suffix (start := 135) (count := 3) f00q138 f00p135

noncomputable def f00v132 : Nat := sevenBlock! grid021F 6251 56 0 0 132 3 f00v135

private theorem f00p132 : Jet.Dense.pack ((grid021F.drop 132).take 3) 6251 56 0 0 f00v135 = f00v132 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q132 : Jet.Dense.pack (grid021F.drop 132) 6251 56 0 0 0 = f00v132 :=
  Jet.Dense.suffix (start := 132) (count := 3) f00q135 f00p132

noncomputable def f00v129 : Nat := sevenBlock! grid021F 6251 56 0 0 129 3 f00v132

private theorem f00p129 : Jet.Dense.pack ((grid021F.drop 129).take 3) 6251 56 0 0 f00v132 = f00v129 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q129 : Jet.Dense.pack (grid021F.drop 129) 6251 56 0 0 0 = f00v129 :=
  Jet.Dense.suffix (start := 129) (count := 3) f00q132 f00p129

noncomputable def f00v126 : Nat := sevenBlock! grid021F 6251 56 0 0 126 3 f00v129

private theorem f00p126 : Jet.Dense.pack ((grid021F.drop 126).take 3) 6251 56 0 0 f00v129 = f00v126 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q126 : Jet.Dense.pack (grid021F.drop 126) 6251 56 0 0 0 = f00v126 :=
  Jet.Dense.suffix (start := 126) (count := 3) f00q129 f00p126

noncomputable def f00v123 : Nat := sevenBlock! grid021F 6251 56 0 0 123 3 f00v126

private theorem f00p123 : Jet.Dense.pack ((grid021F.drop 123).take 3) 6251 56 0 0 f00v126 = f00v123 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q123 : Jet.Dense.pack (grid021F.drop 123) 6251 56 0 0 0 = f00v123 :=
  Jet.Dense.suffix (start := 123) (count := 3) f00q126 f00p123

noncomputable def f00v120 : Nat := sevenBlock! grid021F 6251 56 0 0 120 3 f00v123

private theorem f00p120 : Jet.Dense.pack ((grid021F.drop 120).take 3) 6251 56 0 0 f00v123 = f00v120 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q120 : Jet.Dense.pack (grid021F.drop 120) 6251 56 0 0 0 = f00v120 :=
  Jet.Dense.suffix (start := 120) (count := 3) f00q123 f00p120

noncomputable def f00v117 : Nat := sevenBlock! grid021F 6251 56 0 0 117 3 f00v120

private theorem f00p117 : Jet.Dense.pack ((grid021F.drop 117).take 3) 6251 56 0 0 f00v120 = f00v117 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q117 : Jet.Dense.pack (grid021F.drop 117) 6251 56 0 0 0 = f00v117 :=
  Jet.Dense.suffix (start := 117) (count := 3) f00q120 f00p117

noncomputable def f00v114 : Nat := sevenBlock! grid021F 6251 56 0 0 114 3 f00v117

private theorem f00p114 : Jet.Dense.pack ((grid021F.drop 114).take 3) 6251 56 0 0 f00v117 = f00v114 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q114 : Jet.Dense.pack (grid021F.drop 114) 6251 56 0 0 0 = f00v114 :=
  Jet.Dense.suffix (start := 114) (count := 3) f00q117 f00p114

noncomputable def f00v111 : Nat := sevenBlock! grid021F 6251 56 0 0 111 3 f00v114

private theorem f00p111 : Jet.Dense.pack ((grid021F.drop 111).take 3) 6251 56 0 0 f00v114 = f00v111 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q111 : Jet.Dense.pack (grid021F.drop 111) 6251 56 0 0 0 = f00v111 :=
  Jet.Dense.suffix (start := 111) (count := 3) f00q114 f00p111

noncomputable def f00v108 : Nat := sevenBlock! grid021F 6251 56 0 0 108 3 f00v111

private theorem f00p108 : Jet.Dense.pack ((grid021F.drop 108).take 3) 6251 56 0 0 f00v111 = f00v108 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q108 : Jet.Dense.pack (grid021F.drop 108) 6251 56 0 0 0 = f00v108 :=
  Jet.Dense.suffix (start := 108) (count := 3) f00q111 f00p108

noncomputable def f00v105 : Nat := sevenBlock! grid021F 6251 56 0 0 105 3 f00v108

private theorem f00p105 : Jet.Dense.pack ((grid021F.drop 105).take 3) 6251 56 0 0 f00v108 = f00v105 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q105 : Jet.Dense.pack (grid021F.drop 105) 6251 56 0 0 0 = f00v105 :=
  Jet.Dense.suffix (start := 105) (count := 3) f00q108 f00p105

noncomputable def f00v102 : Nat := sevenBlock! grid021F 6251 56 0 0 102 3 f00v105

private theorem f00p102 : Jet.Dense.pack ((grid021F.drop 102).take 3) 6251 56 0 0 f00v105 = f00v102 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q102 : Jet.Dense.pack (grid021F.drop 102) 6251 56 0 0 0 = f00v102 :=
  Jet.Dense.suffix (start := 102) (count := 3) f00q105 f00p102

noncomputable def f00v99 : Nat := sevenBlock! grid021F 6251 56 0 0 99 3 f00v102

private theorem f00p99 : Jet.Dense.pack ((grid021F.drop 99).take 3) 6251 56 0 0 f00v102 = f00v99 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q99 : Jet.Dense.pack (grid021F.drop 99) 6251 56 0 0 0 = f00v99 :=
  Jet.Dense.suffix (start := 99) (count := 3) f00q102 f00p99

noncomputable def f00v96 : Nat := sevenBlock! grid021F 6251 56 0 0 96 3 f00v99

private theorem f00p96 : Jet.Dense.pack ((grid021F.drop 96).take 3) 6251 56 0 0 f00v99 = f00v96 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q96 : Jet.Dense.pack (grid021F.drop 96) 6251 56 0 0 0 = f00v96 :=
  Jet.Dense.suffix (start := 96) (count := 3) f00q99 f00p96

noncomputable def f00v93 : Nat := sevenBlock! grid021F 6251 56 0 0 93 3 f00v96

private theorem f00p93 : Jet.Dense.pack ((grid021F.drop 93).take 3) 6251 56 0 0 f00v96 = f00v93 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q93 : Jet.Dense.pack (grid021F.drop 93) 6251 56 0 0 0 = f00v93 :=
  Jet.Dense.suffix (start := 93) (count := 3) f00q96 f00p93

noncomputable def f00v90 : Nat := sevenBlock! grid021F 6251 56 0 0 90 3 f00v93

private theorem f00p90 : Jet.Dense.pack ((grid021F.drop 90).take 3) 6251 56 0 0 f00v93 = f00v90 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q90 : Jet.Dense.pack (grid021F.drop 90) 6251 56 0 0 0 = f00v90 :=
  Jet.Dense.suffix (start := 90) (count := 3) f00q93 f00p90

noncomputable def f00v87 : Nat := sevenBlock! grid021F 6251 56 0 0 87 3 f00v90

private theorem f00p87 : Jet.Dense.pack ((grid021F.drop 87).take 3) 6251 56 0 0 f00v90 = f00v87 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q87 : Jet.Dense.pack (grid021F.drop 87) 6251 56 0 0 0 = f00v87 :=
  Jet.Dense.suffix (start := 87) (count := 3) f00q90 f00p87

noncomputable def f00v84 : Nat := sevenBlock! grid021F 6251 56 0 0 84 3 f00v87

private theorem f00p84 : Jet.Dense.pack ((grid021F.drop 84).take 3) 6251 56 0 0 f00v87 = f00v84 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q84 : Jet.Dense.pack (grid021F.drop 84) 6251 56 0 0 0 = f00v84 :=
  Jet.Dense.suffix (start := 84) (count := 3) f00q87 f00p84

noncomputable def f00v81 : Nat := sevenBlock! grid021F 6251 56 0 0 81 3 f00v84

private theorem f00p81 : Jet.Dense.pack ((grid021F.drop 81).take 3) 6251 56 0 0 f00v84 = f00v81 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f00q81 : Jet.Dense.pack (grid021F.drop 81) 6251 56 0 0 0 = f00v81 :=
  Jet.Dense.suffix (start := 81) (count := 3) f00q84 f00p81

end Erdos699.Seven
