module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F30P0

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f30v162 : Nat := sevenBlock! grid021F 6251 64 3 0 162 3 f30v165

private theorem f30p162 : Jet.Dense.pack ((grid021F.drop 162).take 3) 6251 64 3 0 f30v165 = f30v162 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q162 : Jet.Dense.pack (grid021F.drop 162) 6251 64 3 0 0 = f30v162 :=
  Jet.Dense.suffix (start := 162) (count := 3) f30q165 f30p162

noncomputable def f30v159 : Nat := sevenBlock! grid021F 6251 64 3 0 159 3 f30v162

private theorem f30p159 : Jet.Dense.pack ((grid021F.drop 159).take 3) 6251 64 3 0 f30v162 = f30v159 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q159 : Jet.Dense.pack (grid021F.drop 159) 6251 64 3 0 0 = f30v159 :=
  Jet.Dense.suffix (start := 159) (count := 3) f30q162 f30p159

noncomputable def f30v156 : Nat := sevenBlock! grid021F 6251 64 3 0 156 3 f30v159

private theorem f30p156 : Jet.Dense.pack ((grid021F.drop 156).take 3) 6251 64 3 0 f30v159 = f30v156 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q156 : Jet.Dense.pack (grid021F.drop 156) 6251 64 3 0 0 = f30v156 :=
  Jet.Dense.suffix (start := 156) (count := 3) f30q159 f30p156

noncomputable def f30v153 : Nat := sevenBlock! grid021F 6251 64 3 0 153 3 f30v156

private theorem f30p153 : Jet.Dense.pack ((grid021F.drop 153).take 3) 6251 64 3 0 f30v156 = f30v153 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q153 : Jet.Dense.pack (grid021F.drop 153) 6251 64 3 0 0 = f30v153 :=
  Jet.Dense.suffix (start := 153) (count := 3) f30q156 f30p153

noncomputable def f30v150 : Nat := sevenBlock! grid021F 6251 64 3 0 150 3 f30v153

private theorem f30p150 : Jet.Dense.pack ((grid021F.drop 150).take 3) 6251 64 3 0 f30v153 = f30v150 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q150 : Jet.Dense.pack (grid021F.drop 150) 6251 64 3 0 0 = f30v150 :=
  Jet.Dense.suffix (start := 150) (count := 3) f30q153 f30p150

noncomputable def f30v147 : Nat := sevenBlock! grid021F 6251 64 3 0 147 3 f30v150

private theorem f30p147 : Jet.Dense.pack ((grid021F.drop 147).take 3) 6251 64 3 0 f30v150 = f30v147 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q147 : Jet.Dense.pack (grid021F.drop 147) 6251 64 3 0 0 = f30v147 :=
  Jet.Dense.suffix (start := 147) (count := 3) f30q150 f30p147

noncomputable def f30v144 : Nat := sevenBlock! grid021F 6251 64 3 0 144 3 f30v147

private theorem f30p144 : Jet.Dense.pack ((grid021F.drop 144).take 3) 6251 64 3 0 f30v147 = f30v144 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q144 : Jet.Dense.pack (grid021F.drop 144) 6251 64 3 0 0 = f30v144 :=
  Jet.Dense.suffix (start := 144) (count := 3) f30q147 f30p144

noncomputable def f30v141 : Nat := sevenBlock! grid021F 6251 64 3 0 141 3 f30v144

private theorem f30p141 : Jet.Dense.pack ((grid021F.drop 141).take 3) 6251 64 3 0 f30v144 = f30v141 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q141 : Jet.Dense.pack (grid021F.drop 141) 6251 64 3 0 0 = f30v141 :=
  Jet.Dense.suffix (start := 141) (count := 3) f30q144 f30p141

noncomputable def f30v138 : Nat := sevenBlock! grid021F 6251 64 3 0 138 3 f30v141

private theorem f30p138 : Jet.Dense.pack ((grid021F.drop 138).take 3) 6251 64 3 0 f30v141 = f30v138 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q138 : Jet.Dense.pack (grid021F.drop 138) 6251 64 3 0 0 = f30v138 :=
  Jet.Dense.suffix (start := 138) (count := 3) f30q141 f30p138

noncomputable def f30v135 : Nat := sevenBlock! grid021F 6251 64 3 0 135 3 f30v138

private theorem f30p135 : Jet.Dense.pack ((grid021F.drop 135).take 3) 6251 64 3 0 f30v138 = f30v135 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q135 : Jet.Dense.pack (grid021F.drop 135) 6251 64 3 0 0 = f30v135 :=
  Jet.Dense.suffix (start := 135) (count := 3) f30q138 f30p135

noncomputable def f30v132 : Nat := sevenBlock! grid021F 6251 64 3 0 132 3 f30v135

private theorem f30p132 : Jet.Dense.pack ((grid021F.drop 132).take 3) 6251 64 3 0 f30v135 = f30v132 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q132 : Jet.Dense.pack (grid021F.drop 132) 6251 64 3 0 0 = f30v132 :=
  Jet.Dense.suffix (start := 132) (count := 3) f30q135 f30p132

noncomputable def f30v129 : Nat := sevenBlock! grid021F 6251 64 3 0 129 3 f30v132

private theorem f30p129 : Jet.Dense.pack ((grid021F.drop 129).take 3) 6251 64 3 0 f30v132 = f30v129 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q129 : Jet.Dense.pack (grid021F.drop 129) 6251 64 3 0 0 = f30v129 :=
  Jet.Dense.suffix (start := 129) (count := 3) f30q132 f30p129

noncomputable def f30v126 : Nat := sevenBlock! grid021F 6251 64 3 0 126 3 f30v129

private theorem f30p126 : Jet.Dense.pack ((grid021F.drop 126).take 3) 6251 64 3 0 f30v129 = f30v126 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q126 : Jet.Dense.pack (grid021F.drop 126) 6251 64 3 0 0 = f30v126 :=
  Jet.Dense.suffix (start := 126) (count := 3) f30q129 f30p126

noncomputable def f30v123 : Nat := sevenBlock! grid021F 6251 64 3 0 123 3 f30v126

private theorem f30p123 : Jet.Dense.pack ((grid021F.drop 123).take 3) 6251 64 3 0 f30v126 = f30v123 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q123 : Jet.Dense.pack (grid021F.drop 123) 6251 64 3 0 0 = f30v123 :=
  Jet.Dense.suffix (start := 123) (count := 3) f30q126 f30p123

noncomputable def f30v120 : Nat := sevenBlock! grid021F 6251 64 3 0 120 3 f30v123

private theorem f30p120 : Jet.Dense.pack ((grid021F.drop 120).take 3) 6251 64 3 0 f30v123 = f30v120 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q120 : Jet.Dense.pack (grid021F.drop 120) 6251 64 3 0 0 = f30v120 :=
  Jet.Dense.suffix (start := 120) (count := 3) f30q123 f30p120

noncomputable def f30v117 : Nat := sevenBlock! grid021F 6251 64 3 0 117 3 f30v120

private theorem f30p117 : Jet.Dense.pack ((grid021F.drop 117).take 3) 6251 64 3 0 f30v120 = f30v117 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q117 : Jet.Dense.pack (grid021F.drop 117) 6251 64 3 0 0 = f30v117 :=
  Jet.Dense.suffix (start := 117) (count := 3) f30q120 f30p117

noncomputable def f30v114 : Nat := sevenBlock! grid021F 6251 64 3 0 114 3 f30v117

private theorem f30p114 : Jet.Dense.pack ((grid021F.drop 114).take 3) 6251 64 3 0 f30v117 = f30v114 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q114 : Jet.Dense.pack (grid021F.drop 114) 6251 64 3 0 0 = f30v114 :=
  Jet.Dense.suffix (start := 114) (count := 3) f30q117 f30p114

noncomputable def f30v111 : Nat := sevenBlock! grid021F 6251 64 3 0 111 3 f30v114

private theorem f30p111 : Jet.Dense.pack ((grid021F.drop 111).take 3) 6251 64 3 0 f30v114 = f30v111 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q111 : Jet.Dense.pack (grid021F.drop 111) 6251 64 3 0 0 = f30v111 :=
  Jet.Dense.suffix (start := 111) (count := 3) f30q114 f30p111

noncomputable def f30v108 : Nat := sevenBlock! grid021F 6251 64 3 0 108 3 f30v111

private theorem f30p108 : Jet.Dense.pack ((grid021F.drop 108).take 3) 6251 64 3 0 f30v111 = f30v108 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q108 : Jet.Dense.pack (grid021F.drop 108) 6251 64 3 0 0 = f30v108 :=
  Jet.Dense.suffix (start := 108) (count := 3) f30q111 f30p108

noncomputable def f30v105 : Nat := sevenBlock! grid021F 6251 64 3 0 105 3 f30v108

private theorem f30p105 : Jet.Dense.pack ((grid021F.drop 105).take 3) 6251 64 3 0 f30v108 = f30v105 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q105 : Jet.Dense.pack (grid021F.drop 105) 6251 64 3 0 0 = f30v105 :=
  Jet.Dense.suffix (start := 105) (count := 3) f30q108 f30p105

noncomputable def f30v102 : Nat := sevenBlock! grid021F 6251 64 3 0 102 3 f30v105

private theorem f30p102 : Jet.Dense.pack ((grid021F.drop 102).take 3) 6251 64 3 0 f30v105 = f30v102 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q102 : Jet.Dense.pack (grid021F.drop 102) 6251 64 3 0 0 = f30v102 :=
  Jet.Dense.suffix (start := 102) (count := 3) f30q105 f30p102

noncomputable def f30v99 : Nat := sevenBlock! grid021F 6251 64 3 0 99 3 f30v102

private theorem f30p99 : Jet.Dense.pack ((grid021F.drop 99).take 3) 6251 64 3 0 f30v102 = f30v99 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q99 : Jet.Dense.pack (grid021F.drop 99) 6251 64 3 0 0 = f30v99 :=
  Jet.Dense.suffix (start := 99) (count := 3) f30q102 f30p99

noncomputable def f30v96 : Nat := sevenBlock! grid021F 6251 64 3 0 96 3 f30v99

private theorem f30p96 : Jet.Dense.pack ((grid021F.drop 96).take 3) 6251 64 3 0 f30v99 = f30v96 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q96 : Jet.Dense.pack (grid021F.drop 96) 6251 64 3 0 0 = f30v96 :=
  Jet.Dense.suffix (start := 96) (count := 3) f30q99 f30p96

noncomputable def f30v93 : Nat := sevenBlock! grid021F 6251 64 3 0 93 3 f30v96

private theorem f30p93 : Jet.Dense.pack ((grid021F.drop 93).take 3) 6251 64 3 0 f30v96 = f30v93 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q93 : Jet.Dense.pack (grid021F.drop 93) 6251 64 3 0 0 = f30v93 :=
  Jet.Dense.suffix (start := 93) (count := 3) f30q96 f30p93

noncomputable def f30v90 : Nat := sevenBlock! grid021F 6251 64 3 0 90 3 f30v93

private theorem f30p90 : Jet.Dense.pack ((grid021F.drop 90).take 3) 6251 64 3 0 f30v93 = f30v90 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q90 : Jet.Dense.pack (grid021F.drop 90) 6251 64 3 0 0 = f30v90 :=
  Jet.Dense.suffix (start := 90) (count := 3) f30q93 f30p90

noncomputable def f30v87 : Nat := sevenBlock! grid021F 6251 64 3 0 87 3 f30v90

private theorem f30p87 : Jet.Dense.pack ((grid021F.drop 87).take 3) 6251 64 3 0 f30v90 = f30v87 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q87 : Jet.Dense.pack (grid021F.drop 87) 6251 64 3 0 0 = f30v87 :=
  Jet.Dense.suffix (start := 87) (count := 3) f30q90 f30p87

noncomputable def f30v84 : Nat := sevenBlock! grid021F 6251 64 3 0 84 3 f30v87

private theorem f30p84 : Jet.Dense.pack ((grid021F.drop 84).take 3) 6251 64 3 0 f30v87 = f30v84 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q84 : Jet.Dense.pack (grid021F.drop 84) 6251 64 3 0 0 = f30v84 :=
  Jet.Dense.suffix (start := 84) (count := 3) f30q87 f30p84

noncomputable def f30v81 : Nat := sevenBlock! grid021F 6251 64 3 0 81 3 f30v84

private theorem f30p81 : Jet.Dense.pack ((grid021F.drop 81).take 3) 6251 64 3 0 f30v84 = f30v81 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f30q81 : Jet.Dense.pack (grid021F.drop 81) 6251 64 3 0 0 = f30v81 :=
  Jet.Dense.suffix (start := 81) (count := 3) f30q84 f30p81

end Erdos699.Seven
