module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F03P0

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f03v162 : Nat := sevenBlock! grid021F 6251 64 0 3 162 3 f03v165

private theorem f03p162 : Jet.Dense.pack ((grid021F.drop 162).take 3) 6251 64 0 3 f03v165 = f03v162 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q162 : Jet.Dense.pack (grid021F.drop 162) 6251 64 0 3 0 = f03v162 :=
  Jet.Dense.suffix (start := 162) (count := 3) f03q165 f03p162

noncomputable def f03v159 : Nat := sevenBlock! grid021F 6251 64 0 3 159 3 f03v162

private theorem f03p159 : Jet.Dense.pack ((grid021F.drop 159).take 3) 6251 64 0 3 f03v162 = f03v159 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q159 : Jet.Dense.pack (grid021F.drop 159) 6251 64 0 3 0 = f03v159 :=
  Jet.Dense.suffix (start := 159) (count := 3) f03q162 f03p159

noncomputable def f03v156 : Nat := sevenBlock! grid021F 6251 64 0 3 156 3 f03v159

private theorem f03p156 : Jet.Dense.pack ((grid021F.drop 156).take 3) 6251 64 0 3 f03v159 = f03v156 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q156 : Jet.Dense.pack (grid021F.drop 156) 6251 64 0 3 0 = f03v156 :=
  Jet.Dense.suffix (start := 156) (count := 3) f03q159 f03p156

noncomputable def f03v153 : Nat := sevenBlock! grid021F 6251 64 0 3 153 3 f03v156

private theorem f03p153 : Jet.Dense.pack ((grid021F.drop 153).take 3) 6251 64 0 3 f03v156 = f03v153 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q153 : Jet.Dense.pack (grid021F.drop 153) 6251 64 0 3 0 = f03v153 :=
  Jet.Dense.suffix (start := 153) (count := 3) f03q156 f03p153

noncomputable def f03v150 : Nat := sevenBlock! grid021F 6251 64 0 3 150 3 f03v153

private theorem f03p150 : Jet.Dense.pack ((grid021F.drop 150).take 3) 6251 64 0 3 f03v153 = f03v150 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q150 : Jet.Dense.pack (grid021F.drop 150) 6251 64 0 3 0 = f03v150 :=
  Jet.Dense.suffix (start := 150) (count := 3) f03q153 f03p150

noncomputable def f03v147 : Nat := sevenBlock! grid021F 6251 64 0 3 147 3 f03v150

private theorem f03p147 : Jet.Dense.pack ((grid021F.drop 147).take 3) 6251 64 0 3 f03v150 = f03v147 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q147 : Jet.Dense.pack (grid021F.drop 147) 6251 64 0 3 0 = f03v147 :=
  Jet.Dense.suffix (start := 147) (count := 3) f03q150 f03p147

noncomputable def f03v144 : Nat := sevenBlock! grid021F 6251 64 0 3 144 3 f03v147

private theorem f03p144 : Jet.Dense.pack ((grid021F.drop 144).take 3) 6251 64 0 3 f03v147 = f03v144 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q144 : Jet.Dense.pack (grid021F.drop 144) 6251 64 0 3 0 = f03v144 :=
  Jet.Dense.suffix (start := 144) (count := 3) f03q147 f03p144

noncomputable def f03v141 : Nat := sevenBlock! grid021F 6251 64 0 3 141 3 f03v144

private theorem f03p141 : Jet.Dense.pack ((grid021F.drop 141).take 3) 6251 64 0 3 f03v144 = f03v141 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q141 : Jet.Dense.pack (grid021F.drop 141) 6251 64 0 3 0 = f03v141 :=
  Jet.Dense.suffix (start := 141) (count := 3) f03q144 f03p141

noncomputable def f03v138 : Nat := sevenBlock! grid021F 6251 64 0 3 138 3 f03v141

private theorem f03p138 : Jet.Dense.pack ((grid021F.drop 138).take 3) 6251 64 0 3 f03v141 = f03v138 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q138 : Jet.Dense.pack (grid021F.drop 138) 6251 64 0 3 0 = f03v138 :=
  Jet.Dense.suffix (start := 138) (count := 3) f03q141 f03p138

noncomputable def f03v135 : Nat := sevenBlock! grid021F 6251 64 0 3 135 3 f03v138

private theorem f03p135 : Jet.Dense.pack ((grid021F.drop 135).take 3) 6251 64 0 3 f03v138 = f03v135 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q135 : Jet.Dense.pack (grid021F.drop 135) 6251 64 0 3 0 = f03v135 :=
  Jet.Dense.suffix (start := 135) (count := 3) f03q138 f03p135

noncomputable def f03v132 : Nat := sevenBlock! grid021F 6251 64 0 3 132 3 f03v135

private theorem f03p132 : Jet.Dense.pack ((grid021F.drop 132).take 3) 6251 64 0 3 f03v135 = f03v132 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q132 : Jet.Dense.pack (grid021F.drop 132) 6251 64 0 3 0 = f03v132 :=
  Jet.Dense.suffix (start := 132) (count := 3) f03q135 f03p132

noncomputable def f03v129 : Nat := sevenBlock! grid021F 6251 64 0 3 129 3 f03v132

private theorem f03p129 : Jet.Dense.pack ((grid021F.drop 129).take 3) 6251 64 0 3 f03v132 = f03v129 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q129 : Jet.Dense.pack (grid021F.drop 129) 6251 64 0 3 0 = f03v129 :=
  Jet.Dense.suffix (start := 129) (count := 3) f03q132 f03p129

noncomputable def f03v126 : Nat := sevenBlock! grid021F 6251 64 0 3 126 3 f03v129

private theorem f03p126 : Jet.Dense.pack ((grid021F.drop 126).take 3) 6251 64 0 3 f03v129 = f03v126 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q126 : Jet.Dense.pack (grid021F.drop 126) 6251 64 0 3 0 = f03v126 :=
  Jet.Dense.suffix (start := 126) (count := 3) f03q129 f03p126

noncomputable def f03v123 : Nat := sevenBlock! grid021F 6251 64 0 3 123 3 f03v126

private theorem f03p123 : Jet.Dense.pack ((grid021F.drop 123).take 3) 6251 64 0 3 f03v126 = f03v123 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q123 : Jet.Dense.pack (grid021F.drop 123) 6251 64 0 3 0 = f03v123 :=
  Jet.Dense.suffix (start := 123) (count := 3) f03q126 f03p123

noncomputable def f03v120 : Nat := sevenBlock! grid021F 6251 64 0 3 120 3 f03v123

private theorem f03p120 : Jet.Dense.pack ((grid021F.drop 120).take 3) 6251 64 0 3 f03v123 = f03v120 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q120 : Jet.Dense.pack (grid021F.drop 120) 6251 64 0 3 0 = f03v120 :=
  Jet.Dense.suffix (start := 120) (count := 3) f03q123 f03p120

noncomputable def f03v117 : Nat := sevenBlock! grid021F 6251 64 0 3 117 3 f03v120

private theorem f03p117 : Jet.Dense.pack ((grid021F.drop 117).take 3) 6251 64 0 3 f03v120 = f03v117 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q117 : Jet.Dense.pack (grid021F.drop 117) 6251 64 0 3 0 = f03v117 :=
  Jet.Dense.suffix (start := 117) (count := 3) f03q120 f03p117

noncomputable def f03v114 : Nat := sevenBlock! grid021F 6251 64 0 3 114 3 f03v117

private theorem f03p114 : Jet.Dense.pack ((grid021F.drop 114).take 3) 6251 64 0 3 f03v117 = f03v114 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q114 : Jet.Dense.pack (grid021F.drop 114) 6251 64 0 3 0 = f03v114 :=
  Jet.Dense.suffix (start := 114) (count := 3) f03q117 f03p114

noncomputable def f03v111 : Nat := sevenBlock! grid021F 6251 64 0 3 111 3 f03v114

private theorem f03p111 : Jet.Dense.pack ((grid021F.drop 111).take 3) 6251 64 0 3 f03v114 = f03v111 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q111 : Jet.Dense.pack (grid021F.drop 111) 6251 64 0 3 0 = f03v111 :=
  Jet.Dense.suffix (start := 111) (count := 3) f03q114 f03p111

noncomputable def f03v108 : Nat := sevenBlock! grid021F 6251 64 0 3 108 3 f03v111

private theorem f03p108 : Jet.Dense.pack ((grid021F.drop 108).take 3) 6251 64 0 3 f03v111 = f03v108 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q108 : Jet.Dense.pack (grid021F.drop 108) 6251 64 0 3 0 = f03v108 :=
  Jet.Dense.suffix (start := 108) (count := 3) f03q111 f03p108

noncomputable def f03v105 : Nat := sevenBlock! grid021F 6251 64 0 3 105 3 f03v108

private theorem f03p105 : Jet.Dense.pack ((grid021F.drop 105).take 3) 6251 64 0 3 f03v108 = f03v105 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q105 : Jet.Dense.pack (grid021F.drop 105) 6251 64 0 3 0 = f03v105 :=
  Jet.Dense.suffix (start := 105) (count := 3) f03q108 f03p105

noncomputable def f03v102 : Nat := sevenBlock! grid021F 6251 64 0 3 102 3 f03v105

private theorem f03p102 : Jet.Dense.pack ((grid021F.drop 102).take 3) 6251 64 0 3 f03v105 = f03v102 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q102 : Jet.Dense.pack (grid021F.drop 102) 6251 64 0 3 0 = f03v102 :=
  Jet.Dense.suffix (start := 102) (count := 3) f03q105 f03p102

noncomputable def f03v99 : Nat := sevenBlock! grid021F 6251 64 0 3 99 3 f03v102

private theorem f03p99 : Jet.Dense.pack ((grid021F.drop 99).take 3) 6251 64 0 3 f03v102 = f03v99 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q99 : Jet.Dense.pack (grid021F.drop 99) 6251 64 0 3 0 = f03v99 :=
  Jet.Dense.suffix (start := 99) (count := 3) f03q102 f03p99

noncomputable def f03v96 : Nat := sevenBlock! grid021F 6251 64 0 3 96 3 f03v99

private theorem f03p96 : Jet.Dense.pack ((grid021F.drop 96).take 3) 6251 64 0 3 f03v99 = f03v96 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q96 : Jet.Dense.pack (grid021F.drop 96) 6251 64 0 3 0 = f03v96 :=
  Jet.Dense.suffix (start := 96) (count := 3) f03q99 f03p96

noncomputable def f03v93 : Nat := sevenBlock! grid021F 6251 64 0 3 93 3 f03v96

private theorem f03p93 : Jet.Dense.pack ((grid021F.drop 93).take 3) 6251 64 0 3 f03v96 = f03v93 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q93 : Jet.Dense.pack (grid021F.drop 93) 6251 64 0 3 0 = f03v93 :=
  Jet.Dense.suffix (start := 93) (count := 3) f03q96 f03p93

noncomputable def f03v90 : Nat := sevenBlock! grid021F 6251 64 0 3 90 3 f03v93

private theorem f03p90 : Jet.Dense.pack ((grid021F.drop 90).take 3) 6251 64 0 3 f03v93 = f03v90 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q90 : Jet.Dense.pack (grid021F.drop 90) 6251 64 0 3 0 = f03v90 :=
  Jet.Dense.suffix (start := 90) (count := 3) f03q93 f03p90

noncomputable def f03v87 : Nat := sevenBlock! grid021F 6251 64 0 3 87 3 f03v90

private theorem f03p87 : Jet.Dense.pack ((grid021F.drop 87).take 3) 6251 64 0 3 f03v90 = f03v87 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q87 : Jet.Dense.pack (grid021F.drop 87) 6251 64 0 3 0 = f03v87 :=
  Jet.Dense.suffix (start := 87) (count := 3) f03q90 f03p87

noncomputable def f03v84 : Nat := sevenBlock! grid021F 6251 64 0 3 84 3 f03v87

private theorem f03p84 : Jet.Dense.pack ((grid021F.drop 84).take 3) 6251 64 0 3 f03v87 = f03v84 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q84 : Jet.Dense.pack (grid021F.drop 84) 6251 64 0 3 0 = f03v84 :=
  Jet.Dense.suffix (start := 84) (count := 3) f03q87 f03p84

noncomputable def f03v81 : Nat := sevenBlock! grid021F 6251 64 0 3 81 3 f03v84

private theorem f03p81 : Jet.Dense.pack ((grid021F.drop 81).take 3) 6251 64 0 3 f03v84 = f03v81 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f03q81 : Jet.Dense.pack (grid021F.drop 81) 6251 64 0 3 0 = f03v81 :=
  Jet.Dense.suffix (start := 81) (count := 3) f03q84 f03p81

end Erdos699.Seven
