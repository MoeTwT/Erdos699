module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F12P0

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f12v162 : Nat := sevenBlock! grid021F 6251 57 1 2 162 3 f12v165

private theorem f12p162 : Jet.Dense.pack ((grid021F.drop 162).take 3) 6251 57 1 2 f12v165 = f12v162 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q162 : Jet.Dense.pack (grid021F.drop 162) 6251 57 1 2 0 = f12v162 :=
  Jet.Dense.suffix (start := 162) (count := 3) f12q165 f12p162

noncomputable def f12v159 : Nat := sevenBlock! grid021F 6251 57 1 2 159 3 f12v162

private theorem f12p159 : Jet.Dense.pack ((grid021F.drop 159).take 3) 6251 57 1 2 f12v162 = f12v159 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q159 : Jet.Dense.pack (grid021F.drop 159) 6251 57 1 2 0 = f12v159 :=
  Jet.Dense.suffix (start := 159) (count := 3) f12q162 f12p159

noncomputable def f12v156 : Nat := sevenBlock! grid021F 6251 57 1 2 156 3 f12v159

private theorem f12p156 : Jet.Dense.pack ((grid021F.drop 156).take 3) 6251 57 1 2 f12v159 = f12v156 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q156 : Jet.Dense.pack (grid021F.drop 156) 6251 57 1 2 0 = f12v156 :=
  Jet.Dense.suffix (start := 156) (count := 3) f12q159 f12p156

noncomputable def f12v153 : Nat := sevenBlock! grid021F 6251 57 1 2 153 3 f12v156

private theorem f12p153 : Jet.Dense.pack ((grid021F.drop 153).take 3) 6251 57 1 2 f12v156 = f12v153 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q153 : Jet.Dense.pack (grid021F.drop 153) 6251 57 1 2 0 = f12v153 :=
  Jet.Dense.suffix (start := 153) (count := 3) f12q156 f12p153

noncomputable def f12v150 : Nat := sevenBlock! grid021F 6251 57 1 2 150 3 f12v153

private theorem f12p150 : Jet.Dense.pack ((grid021F.drop 150).take 3) 6251 57 1 2 f12v153 = f12v150 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q150 : Jet.Dense.pack (grid021F.drop 150) 6251 57 1 2 0 = f12v150 :=
  Jet.Dense.suffix (start := 150) (count := 3) f12q153 f12p150

noncomputable def f12v147 : Nat := sevenBlock! grid021F 6251 57 1 2 147 3 f12v150

private theorem f12p147 : Jet.Dense.pack ((grid021F.drop 147).take 3) 6251 57 1 2 f12v150 = f12v147 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q147 : Jet.Dense.pack (grid021F.drop 147) 6251 57 1 2 0 = f12v147 :=
  Jet.Dense.suffix (start := 147) (count := 3) f12q150 f12p147

noncomputable def f12v144 : Nat := sevenBlock! grid021F 6251 57 1 2 144 3 f12v147

private theorem f12p144 : Jet.Dense.pack ((grid021F.drop 144).take 3) 6251 57 1 2 f12v147 = f12v144 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q144 : Jet.Dense.pack (grid021F.drop 144) 6251 57 1 2 0 = f12v144 :=
  Jet.Dense.suffix (start := 144) (count := 3) f12q147 f12p144

noncomputable def f12v141 : Nat := sevenBlock! grid021F 6251 57 1 2 141 3 f12v144

private theorem f12p141 : Jet.Dense.pack ((grid021F.drop 141).take 3) 6251 57 1 2 f12v144 = f12v141 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q141 : Jet.Dense.pack (grid021F.drop 141) 6251 57 1 2 0 = f12v141 :=
  Jet.Dense.suffix (start := 141) (count := 3) f12q144 f12p141

noncomputable def f12v138 : Nat := sevenBlock! grid021F 6251 57 1 2 138 3 f12v141

private theorem f12p138 : Jet.Dense.pack ((grid021F.drop 138).take 3) 6251 57 1 2 f12v141 = f12v138 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q138 : Jet.Dense.pack (grid021F.drop 138) 6251 57 1 2 0 = f12v138 :=
  Jet.Dense.suffix (start := 138) (count := 3) f12q141 f12p138

noncomputable def f12v135 : Nat := sevenBlock! grid021F 6251 57 1 2 135 3 f12v138

private theorem f12p135 : Jet.Dense.pack ((grid021F.drop 135).take 3) 6251 57 1 2 f12v138 = f12v135 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q135 : Jet.Dense.pack (grid021F.drop 135) 6251 57 1 2 0 = f12v135 :=
  Jet.Dense.suffix (start := 135) (count := 3) f12q138 f12p135

noncomputable def f12v132 : Nat := sevenBlock! grid021F 6251 57 1 2 132 3 f12v135

private theorem f12p132 : Jet.Dense.pack ((grid021F.drop 132).take 3) 6251 57 1 2 f12v135 = f12v132 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q132 : Jet.Dense.pack (grid021F.drop 132) 6251 57 1 2 0 = f12v132 :=
  Jet.Dense.suffix (start := 132) (count := 3) f12q135 f12p132

noncomputable def f12v129 : Nat := sevenBlock! grid021F 6251 57 1 2 129 3 f12v132

private theorem f12p129 : Jet.Dense.pack ((grid021F.drop 129).take 3) 6251 57 1 2 f12v132 = f12v129 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q129 : Jet.Dense.pack (grid021F.drop 129) 6251 57 1 2 0 = f12v129 :=
  Jet.Dense.suffix (start := 129) (count := 3) f12q132 f12p129

noncomputable def f12v126 : Nat := sevenBlock! grid021F 6251 57 1 2 126 3 f12v129

private theorem f12p126 : Jet.Dense.pack ((grid021F.drop 126).take 3) 6251 57 1 2 f12v129 = f12v126 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q126 : Jet.Dense.pack (grid021F.drop 126) 6251 57 1 2 0 = f12v126 :=
  Jet.Dense.suffix (start := 126) (count := 3) f12q129 f12p126

noncomputable def f12v123 : Nat := sevenBlock! grid021F 6251 57 1 2 123 3 f12v126

private theorem f12p123 : Jet.Dense.pack ((grid021F.drop 123).take 3) 6251 57 1 2 f12v126 = f12v123 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q123 : Jet.Dense.pack (grid021F.drop 123) 6251 57 1 2 0 = f12v123 :=
  Jet.Dense.suffix (start := 123) (count := 3) f12q126 f12p123

noncomputable def f12v120 : Nat := sevenBlock! grid021F 6251 57 1 2 120 3 f12v123

private theorem f12p120 : Jet.Dense.pack ((grid021F.drop 120).take 3) 6251 57 1 2 f12v123 = f12v120 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q120 : Jet.Dense.pack (grid021F.drop 120) 6251 57 1 2 0 = f12v120 :=
  Jet.Dense.suffix (start := 120) (count := 3) f12q123 f12p120

noncomputable def f12v117 : Nat := sevenBlock! grid021F 6251 57 1 2 117 3 f12v120

private theorem f12p117 : Jet.Dense.pack ((grid021F.drop 117).take 3) 6251 57 1 2 f12v120 = f12v117 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q117 : Jet.Dense.pack (grid021F.drop 117) 6251 57 1 2 0 = f12v117 :=
  Jet.Dense.suffix (start := 117) (count := 3) f12q120 f12p117

noncomputable def f12v114 : Nat := sevenBlock! grid021F 6251 57 1 2 114 3 f12v117

private theorem f12p114 : Jet.Dense.pack ((grid021F.drop 114).take 3) 6251 57 1 2 f12v117 = f12v114 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q114 : Jet.Dense.pack (grid021F.drop 114) 6251 57 1 2 0 = f12v114 :=
  Jet.Dense.suffix (start := 114) (count := 3) f12q117 f12p114

noncomputable def f12v111 : Nat := sevenBlock! grid021F 6251 57 1 2 111 3 f12v114

private theorem f12p111 : Jet.Dense.pack ((grid021F.drop 111).take 3) 6251 57 1 2 f12v114 = f12v111 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q111 : Jet.Dense.pack (grid021F.drop 111) 6251 57 1 2 0 = f12v111 :=
  Jet.Dense.suffix (start := 111) (count := 3) f12q114 f12p111

noncomputable def f12v108 : Nat := sevenBlock! grid021F 6251 57 1 2 108 3 f12v111

private theorem f12p108 : Jet.Dense.pack ((grid021F.drop 108).take 3) 6251 57 1 2 f12v111 = f12v108 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q108 : Jet.Dense.pack (grid021F.drop 108) 6251 57 1 2 0 = f12v108 :=
  Jet.Dense.suffix (start := 108) (count := 3) f12q111 f12p108

noncomputable def f12v105 : Nat := sevenBlock! grid021F 6251 57 1 2 105 3 f12v108

private theorem f12p105 : Jet.Dense.pack ((grid021F.drop 105).take 3) 6251 57 1 2 f12v108 = f12v105 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q105 : Jet.Dense.pack (grid021F.drop 105) 6251 57 1 2 0 = f12v105 :=
  Jet.Dense.suffix (start := 105) (count := 3) f12q108 f12p105

noncomputable def f12v102 : Nat := sevenBlock! grid021F 6251 57 1 2 102 3 f12v105

private theorem f12p102 : Jet.Dense.pack ((grid021F.drop 102).take 3) 6251 57 1 2 f12v105 = f12v102 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q102 : Jet.Dense.pack (grid021F.drop 102) 6251 57 1 2 0 = f12v102 :=
  Jet.Dense.suffix (start := 102) (count := 3) f12q105 f12p102

noncomputable def f12v99 : Nat := sevenBlock! grid021F 6251 57 1 2 99 3 f12v102

private theorem f12p99 : Jet.Dense.pack ((grid021F.drop 99).take 3) 6251 57 1 2 f12v102 = f12v99 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q99 : Jet.Dense.pack (grid021F.drop 99) 6251 57 1 2 0 = f12v99 :=
  Jet.Dense.suffix (start := 99) (count := 3) f12q102 f12p99

noncomputable def f12v96 : Nat := sevenBlock! grid021F 6251 57 1 2 96 3 f12v99

private theorem f12p96 : Jet.Dense.pack ((grid021F.drop 96).take 3) 6251 57 1 2 f12v99 = f12v96 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q96 : Jet.Dense.pack (grid021F.drop 96) 6251 57 1 2 0 = f12v96 :=
  Jet.Dense.suffix (start := 96) (count := 3) f12q99 f12p96

noncomputable def f12v93 : Nat := sevenBlock! grid021F 6251 57 1 2 93 3 f12v96

private theorem f12p93 : Jet.Dense.pack ((grid021F.drop 93).take 3) 6251 57 1 2 f12v96 = f12v93 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q93 : Jet.Dense.pack (grid021F.drop 93) 6251 57 1 2 0 = f12v93 :=
  Jet.Dense.suffix (start := 93) (count := 3) f12q96 f12p93

noncomputable def f12v90 : Nat := sevenBlock! grid021F 6251 57 1 2 90 3 f12v93

private theorem f12p90 : Jet.Dense.pack ((grid021F.drop 90).take 3) 6251 57 1 2 f12v93 = f12v90 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q90 : Jet.Dense.pack (grid021F.drop 90) 6251 57 1 2 0 = f12v90 :=
  Jet.Dense.suffix (start := 90) (count := 3) f12q93 f12p90

noncomputable def f12v87 : Nat := sevenBlock! grid021F 6251 57 1 2 87 3 f12v90

private theorem f12p87 : Jet.Dense.pack ((grid021F.drop 87).take 3) 6251 57 1 2 f12v90 = f12v87 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q87 : Jet.Dense.pack (grid021F.drop 87) 6251 57 1 2 0 = f12v87 :=
  Jet.Dense.suffix (start := 87) (count := 3) f12q90 f12p87

noncomputable def f12v84 : Nat := sevenBlock! grid021F 6251 57 1 2 84 3 f12v87

private theorem f12p84 : Jet.Dense.pack ((grid021F.drop 84).take 3) 6251 57 1 2 f12v87 = f12v84 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q84 : Jet.Dense.pack (grid021F.drop 84) 6251 57 1 2 0 = f12v84 :=
  Jet.Dense.suffix (start := 84) (count := 3) f12q87 f12p84

noncomputable def f12v81 : Nat := sevenBlock! grid021F 6251 57 1 2 81 3 f12v84

private theorem f12p81 : Jet.Dense.pack ((grid021F.drop 81).take 3) 6251 57 1 2 f12v84 = f12v81 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f12q81 : Jet.Dense.pack (grid021F.drop 81) 6251 57 1 2 0 = f12v81 :=
  Jet.Dense.suffix (start := 81) (count := 3) f12q84 f12p81

end Erdos699.Seven
