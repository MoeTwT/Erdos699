module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F42P0

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f42v162 : Nat := sevenBlock! grid021F 6251 61 4 2 162 3 f42v165

private theorem f42p162 : Jet.Dense.pack ((grid021F.drop 162).take 3) 6251 61 4 2 f42v165 = f42v162 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q162 : Jet.Dense.pack (grid021F.drop 162) 6251 61 4 2 0 = f42v162 :=
  Jet.Dense.suffix (start := 162) (count := 3) f42q165 f42p162

noncomputable def f42v159 : Nat := sevenBlock! grid021F 6251 61 4 2 159 3 f42v162

private theorem f42p159 : Jet.Dense.pack ((grid021F.drop 159).take 3) 6251 61 4 2 f42v162 = f42v159 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q159 : Jet.Dense.pack (grid021F.drop 159) 6251 61 4 2 0 = f42v159 :=
  Jet.Dense.suffix (start := 159) (count := 3) f42q162 f42p159

noncomputable def f42v156 : Nat := sevenBlock! grid021F 6251 61 4 2 156 3 f42v159

private theorem f42p156 : Jet.Dense.pack ((grid021F.drop 156).take 3) 6251 61 4 2 f42v159 = f42v156 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q156 : Jet.Dense.pack (grid021F.drop 156) 6251 61 4 2 0 = f42v156 :=
  Jet.Dense.suffix (start := 156) (count := 3) f42q159 f42p156

noncomputable def f42v153 : Nat := sevenBlock! grid021F 6251 61 4 2 153 3 f42v156

private theorem f42p153 : Jet.Dense.pack ((grid021F.drop 153).take 3) 6251 61 4 2 f42v156 = f42v153 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q153 : Jet.Dense.pack (grid021F.drop 153) 6251 61 4 2 0 = f42v153 :=
  Jet.Dense.suffix (start := 153) (count := 3) f42q156 f42p153

noncomputable def f42v150 : Nat := sevenBlock! grid021F 6251 61 4 2 150 3 f42v153

private theorem f42p150 : Jet.Dense.pack ((grid021F.drop 150).take 3) 6251 61 4 2 f42v153 = f42v150 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q150 : Jet.Dense.pack (grid021F.drop 150) 6251 61 4 2 0 = f42v150 :=
  Jet.Dense.suffix (start := 150) (count := 3) f42q153 f42p150

noncomputable def f42v147 : Nat := sevenBlock! grid021F 6251 61 4 2 147 3 f42v150

private theorem f42p147 : Jet.Dense.pack ((grid021F.drop 147).take 3) 6251 61 4 2 f42v150 = f42v147 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q147 : Jet.Dense.pack (grid021F.drop 147) 6251 61 4 2 0 = f42v147 :=
  Jet.Dense.suffix (start := 147) (count := 3) f42q150 f42p147

noncomputable def f42v144 : Nat := sevenBlock! grid021F 6251 61 4 2 144 3 f42v147

private theorem f42p144 : Jet.Dense.pack ((grid021F.drop 144).take 3) 6251 61 4 2 f42v147 = f42v144 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q144 : Jet.Dense.pack (grid021F.drop 144) 6251 61 4 2 0 = f42v144 :=
  Jet.Dense.suffix (start := 144) (count := 3) f42q147 f42p144

noncomputable def f42v141 : Nat := sevenBlock! grid021F 6251 61 4 2 141 3 f42v144

private theorem f42p141 : Jet.Dense.pack ((grid021F.drop 141).take 3) 6251 61 4 2 f42v144 = f42v141 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q141 : Jet.Dense.pack (grid021F.drop 141) 6251 61 4 2 0 = f42v141 :=
  Jet.Dense.suffix (start := 141) (count := 3) f42q144 f42p141

noncomputable def f42v138 : Nat := sevenBlock! grid021F 6251 61 4 2 138 3 f42v141

private theorem f42p138 : Jet.Dense.pack ((grid021F.drop 138).take 3) 6251 61 4 2 f42v141 = f42v138 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q138 : Jet.Dense.pack (grid021F.drop 138) 6251 61 4 2 0 = f42v138 :=
  Jet.Dense.suffix (start := 138) (count := 3) f42q141 f42p138

noncomputable def f42v135 : Nat := sevenBlock! grid021F 6251 61 4 2 135 3 f42v138

private theorem f42p135 : Jet.Dense.pack ((grid021F.drop 135).take 3) 6251 61 4 2 f42v138 = f42v135 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q135 : Jet.Dense.pack (grid021F.drop 135) 6251 61 4 2 0 = f42v135 :=
  Jet.Dense.suffix (start := 135) (count := 3) f42q138 f42p135

noncomputable def f42v132 : Nat := sevenBlock! grid021F 6251 61 4 2 132 3 f42v135

private theorem f42p132 : Jet.Dense.pack ((grid021F.drop 132).take 3) 6251 61 4 2 f42v135 = f42v132 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q132 : Jet.Dense.pack (grid021F.drop 132) 6251 61 4 2 0 = f42v132 :=
  Jet.Dense.suffix (start := 132) (count := 3) f42q135 f42p132

noncomputable def f42v129 : Nat := sevenBlock! grid021F 6251 61 4 2 129 3 f42v132

private theorem f42p129 : Jet.Dense.pack ((grid021F.drop 129).take 3) 6251 61 4 2 f42v132 = f42v129 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q129 : Jet.Dense.pack (grid021F.drop 129) 6251 61 4 2 0 = f42v129 :=
  Jet.Dense.suffix (start := 129) (count := 3) f42q132 f42p129

noncomputable def f42v126 : Nat := sevenBlock! grid021F 6251 61 4 2 126 3 f42v129

private theorem f42p126 : Jet.Dense.pack ((grid021F.drop 126).take 3) 6251 61 4 2 f42v129 = f42v126 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q126 : Jet.Dense.pack (grid021F.drop 126) 6251 61 4 2 0 = f42v126 :=
  Jet.Dense.suffix (start := 126) (count := 3) f42q129 f42p126

noncomputable def f42v123 : Nat := sevenBlock! grid021F 6251 61 4 2 123 3 f42v126

private theorem f42p123 : Jet.Dense.pack ((grid021F.drop 123).take 3) 6251 61 4 2 f42v126 = f42v123 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q123 : Jet.Dense.pack (grid021F.drop 123) 6251 61 4 2 0 = f42v123 :=
  Jet.Dense.suffix (start := 123) (count := 3) f42q126 f42p123

noncomputable def f42v120 : Nat := sevenBlock! grid021F 6251 61 4 2 120 3 f42v123

private theorem f42p120 : Jet.Dense.pack ((grid021F.drop 120).take 3) 6251 61 4 2 f42v123 = f42v120 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q120 : Jet.Dense.pack (grid021F.drop 120) 6251 61 4 2 0 = f42v120 :=
  Jet.Dense.suffix (start := 120) (count := 3) f42q123 f42p120

noncomputable def f42v117 : Nat := sevenBlock! grid021F 6251 61 4 2 117 3 f42v120

private theorem f42p117 : Jet.Dense.pack ((grid021F.drop 117).take 3) 6251 61 4 2 f42v120 = f42v117 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q117 : Jet.Dense.pack (grid021F.drop 117) 6251 61 4 2 0 = f42v117 :=
  Jet.Dense.suffix (start := 117) (count := 3) f42q120 f42p117

noncomputable def f42v114 : Nat := sevenBlock! grid021F 6251 61 4 2 114 3 f42v117

private theorem f42p114 : Jet.Dense.pack ((grid021F.drop 114).take 3) 6251 61 4 2 f42v117 = f42v114 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q114 : Jet.Dense.pack (grid021F.drop 114) 6251 61 4 2 0 = f42v114 :=
  Jet.Dense.suffix (start := 114) (count := 3) f42q117 f42p114

noncomputable def f42v111 : Nat := sevenBlock! grid021F 6251 61 4 2 111 3 f42v114

private theorem f42p111 : Jet.Dense.pack ((grid021F.drop 111).take 3) 6251 61 4 2 f42v114 = f42v111 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q111 : Jet.Dense.pack (grid021F.drop 111) 6251 61 4 2 0 = f42v111 :=
  Jet.Dense.suffix (start := 111) (count := 3) f42q114 f42p111

noncomputable def f42v108 : Nat := sevenBlock! grid021F 6251 61 4 2 108 3 f42v111

private theorem f42p108 : Jet.Dense.pack ((grid021F.drop 108).take 3) 6251 61 4 2 f42v111 = f42v108 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q108 : Jet.Dense.pack (grid021F.drop 108) 6251 61 4 2 0 = f42v108 :=
  Jet.Dense.suffix (start := 108) (count := 3) f42q111 f42p108

noncomputable def f42v105 : Nat := sevenBlock! grid021F 6251 61 4 2 105 3 f42v108

private theorem f42p105 : Jet.Dense.pack ((grid021F.drop 105).take 3) 6251 61 4 2 f42v108 = f42v105 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q105 : Jet.Dense.pack (grid021F.drop 105) 6251 61 4 2 0 = f42v105 :=
  Jet.Dense.suffix (start := 105) (count := 3) f42q108 f42p105

noncomputable def f42v102 : Nat := sevenBlock! grid021F 6251 61 4 2 102 3 f42v105

private theorem f42p102 : Jet.Dense.pack ((grid021F.drop 102).take 3) 6251 61 4 2 f42v105 = f42v102 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q102 : Jet.Dense.pack (grid021F.drop 102) 6251 61 4 2 0 = f42v102 :=
  Jet.Dense.suffix (start := 102) (count := 3) f42q105 f42p102

noncomputable def f42v99 : Nat := sevenBlock! grid021F 6251 61 4 2 99 3 f42v102

private theorem f42p99 : Jet.Dense.pack ((grid021F.drop 99).take 3) 6251 61 4 2 f42v102 = f42v99 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q99 : Jet.Dense.pack (grid021F.drop 99) 6251 61 4 2 0 = f42v99 :=
  Jet.Dense.suffix (start := 99) (count := 3) f42q102 f42p99

noncomputable def f42v96 : Nat := sevenBlock! grid021F 6251 61 4 2 96 3 f42v99

private theorem f42p96 : Jet.Dense.pack ((grid021F.drop 96).take 3) 6251 61 4 2 f42v99 = f42v96 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q96 : Jet.Dense.pack (grid021F.drop 96) 6251 61 4 2 0 = f42v96 :=
  Jet.Dense.suffix (start := 96) (count := 3) f42q99 f42p96

noncomputable def f42v93 : Nat := sevenBlock! grid021F 6251 61 4 2 93 3 f42v96

private theorem f42p93 : Jet.Dense.pack ((grid021F.drop 93).take 3) 6251 61 4 2 f42v96 = f42v93 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q93 : Jet.Dense.pack (grid021F.drop 93) 6251 61 4 2 0 = f42v93 :=
  Jet.Dense.suffix (start := 93) (count := 3) f42q96 f42p93

noncomputable def f42v90 : Nat := sevenBlock! grid021F 6251 61 4 2 90 3 f42v93

private theorem f42p90 : Jet.Dense.pack ((grid021F.drop 90).take 3) 6251 61 4 2 f42v93 = f42v90 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q90 : Jet.Dense.pack (grid021F.drop 90) 6251 61 4 2 0 = f42v90 :=
  Jet.Dense.suffix (start := 90) (count := 3) f42q93 f42p90

noncomputable def f42v87 : Nat := sevenBlock! grid021F 6251 61 4 2 87 3 f42v90

private theorem f42p87 : Jet.Dense.pack ((grid021F.drop 87).take 3) 6251 61 4 2 f42v90 = f42v87 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q87 : Jet.Dense.pack (grid021F.drop 87) 6251 61 4 2 0 = f42v87 :=
  Jet.Dense.suffix (start := 87) (count := 3) f42q90 f42p87

noncomputable def f42v84 : Nat := sevenBlock! grid021F 6251 61 4 2 84 3 f42v87

private theorem f42p84 : Jet.Dense.pack ((grid021F.drop 84).take 3) 6251 61 4 2 f42v87 = f42v84 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q84 : Jet.Dense.pack (grid021F.drop 84) 6251 61 4 2 0 = f42v84 :=
  Jet.Dense.suffix (start := 84) (count := 3) f42q87 f42p84

noncomputable def f42v81 : Nat := sevenBlock! grid021F 6251 61 4 2 81 3 f42v84

private theorem f42p81 : Jet.Dense.pack ((grid021F.drop 81).take 3) 6251 61 4 2 f42v84 = f42v81 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f42q81 : Jet.Dense.pack (grid021F.drop 81) 6251 61 4 2 0 = f42v81 :=
  Jet.Dense.suffix (start := 81) (count := 3) f42q84 f42p81

end Erdos699.Seven
