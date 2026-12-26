module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F33P2

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f33v120 : Nat := sevenBlock! grid021F 6251 72 3 3 120 2 f33v122

private theorem f33p120 : Jet.Dense.pack ((grid021F.drop 120).take 2) 6251 72 3 3 f33v122 = f33v120 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q120 : Jet.Dense.pack (grid021F.drop 120) 6251 72 3 3 0 = f33v120 :=
  Jet.Dense.suffix (start := 120) (count := 2) f33q122 f33p120

noncomputable def f33v118 : Nat := sevenBlock! grid021F 6251 72 3 3 118 2 f33v120

private theorem f33p118 : Jet.Dense.pack ((grid021F.drop 118).take 2) 6251 72 3 3 f33v120 = f33v118 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q118 : Jet.Dense.pack (grid021F.drop 118) 6251 72 3 3 0 = f33v118 :=
  Jet.Dense.suffix (start := 118) (count := 2) f33q120 f33p118

noncomputable def f33v116 : Nat := sevenBlock! grid021F 6251 72 3 3 116 2 f33v118

private theorem f33p116 : Jet.Dense.pack ((grid021F.drop 116).take 2) 6251 72 3 3 f33v118 = f33v116 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q116 : Jet.Dense.pack (grid021F.drop 116) 6251 72 3 3 0 = f33v116 :=
  Jet.Dense.suffix (start := 116) (count := 2) f33q118 f33p116

noncomputable def f33v114 : Nat := sevenBlock! grid021F 6251 72 3 3 114 2 f33v116

private theorem f33p114 : Jet.Dense.pack ((grid021F.drop 114).take 2) 6251 72 3 3 f33v116 = f33v114 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q114 : Jet.Dense.pack (grid021F.drop 114) 6251 72 3 3 0 = f33v114 :=
  Jet.Dense.suffix (start := 114) (count := 2) f33q116 f33p114

noncomputable def f33v112 : Nat := sevenBlock! grid021F 6251 72 3 3 112 2 f33v114

private theorem f33p112 : Jet.Dense.pack ((grid021F.drop 112).take 2) 6251 72 3 3 f33v114 = f33v112 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q112 : Jet.Dense.pack (grid021F.drop 112) 6251 72 3 3 0 = f33v112 :=
  Jet.Dense.suffix (start := 112) (count := 2) f33q114 f33p112

noncomputable def f33v110 : Nat := sevenBlock! grid021F 6251 72 3 3 110 2 f33v112

private theorem f33p110 : Jet.Dense.pack ((grid021F.drop 110).take 2) 6251 72 3 3 f33v112 = f33v110 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q110 : Jet.Dense.pack (grid021F.drop 110) 6251 72 3 3 0 = f33v110 :=
  Jet.Dense.suffix (start := 110) (count := 2) f33q112 f33p110

noncomputable def f33v108 : Nat := sevenBlock! grid021F 6251 72 3 3 108 2 f33v110

private theorem f33p108 : Jet.Dense.pack ((grid021F.drop 108).take 2) 6251 72 3 3 f33v110 = f33v108 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q108 : Jet.Dense.pack (grid021F.drop 108) 6251 72 3 3 0 = f33v108 :=
  Jet.Dense.suffix (start := 108) (count := 2) f33q110 f33p108

noncomputable def f33v106 : Nat := sevenBlock! grid021F 6251 72 3 3 106 2 f33v108

private theorem f33p106 : Jet.Dense.pack ((grid021F.drop 106).take 2) 6251 72 3 3 f33v108 = f33v106 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q106 : Jet.Dense.pack (grid021F.drop 106) 6251 72 3 3 0 = f33v106 :=
  Jet.Dense.suffix (start := 106) (count := 2) f33q108 f33p106

noncomputable def f33v104 : Nat := sevenBlock! grid021F 6251 72 3 3 104 2 f33v106

private theorem f33p104 : Jet.Dense.pack ((grid021F.drop 104).take 2) 6251 72 3 3 f33v106 = f33v104 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q104 : Jet.Dense.pack (grid021F.drop 104) 6251 72 3 3 0 = f33v104 :=
  Jet.Dense.suffix (start := 104) (count := 2) f33q106 f33p104

noncomputable def f33v102 : Nat := sevenBlock! grid021F 6251 72 3 3 102 2 f33v104

private theorem f33p102 : Jet.Dense.pack ((grid021F.drop 102).take 2) 6251 72 3 3 f33v104 = f33v102 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q102 : Jet.Dense.pack (grid021F.drop 102) 6251 72 3 3 0 = f33v102 :=
  Jet.Dense.suffix (start := 102) (count := 2) f33q104 f33p102

noncomputable def f33v100 : Nat := sevenBlock! grid021F 6251 72 3 3 100 2 f33v102

private theorem f33p100 : Jet.Dense.pack ((grid021F.drop 100).take 2) 6251 72 3 3 f33v102 = f33v100 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q100 : Jet.Dense.pack (grid021F.drop 100) 6251 72 3 3 0 = f33v100 :=
  Jet.Dense.suffix (start := 100) (count := 2) f33q102 f33p100

noncomputable def f33v98 : Nat := sevenBlock! grid021F 6251 72 3 3 98 2 f33v100

private theorem f33p98 : Jet.Dense.pack ((grid021F.drop 98).take 2) 6251 72 3 3 f33v100 = f33v98 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q98 : Jet.Dense.pack (grid021F.drop 98) 6251 72 3 3 0 = f33v98 :=
  Jet.Dense.suffix (start := 98) (count := 2) f33q100 f33p98

noncomputable def f33v96 : Nat := sevenBlock! grid021F 6251 72 3 3 96 2 f33v98

private theorem f33p96 : Jet.Dense.pack ((grid021F.drop 96).take 2) 6251 72 3 3 f33v98 = f33v96 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q96 : Jet.Dense.pack (grid021F.drop 96) 6251 72 3 3 0 = f33v96 :=
  Jet.Dense.suffix (start := 96) (count := 2) f33q98 f33p96

noncomputable def f33v94 : Nat := sevenBlock! grid021F 6251 72 3 3 94 2 f33v96

private theorem f33p94 : Jet.Dense.pack ((grid021F.drop 94).take 2) 6251 72 3 3 f33v96 = f33v94 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q94 : Jet.Dense.pack (grid021F.drop 94) 6251 72 3 3 0 = f33v94 :=
  Jet.Dense.suffix (start := 94) (count := 2) f33q96 f33p94

noncomputable def f33v92 : Nat := sevenBlock! grid021F 6251 72 3 3 92 2 f33v94

private theorem f33p92 : Jet.Dense.pack ((grid021F.drop 92).take 2) 6251 72 3 3 f33v94 = f33v92 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q92 : Jet.Dense.pack (grid021F.drop 92) 6251 72 3 3 0 = f33v92 :=
  Jet.Dense.suffix (start := 92) (count := 2) f33q94 f33p92

noncomputable def f33v90 : Nat := sevenBlock! grid021F 6251 72 3 3 90 2 f33v92

private theorem f33p90 : Jet.Dense.pack ((grid021F.drop 90).take 2) 6251 72 3 3 f33v92 = f33v90 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q90 : Jet.Dense.pack (grid021F.drop 90) 6251 72 3 3 0 = f33v90 :=
  Jet.Dense.suffix (start := 90) (count := 2) f33q92 f33p90

noncomputable def f33v88 : Nat := sevenBlock! grid021F 6251 72 3 3 88 2 f33v90

private theorem f33p88 : Jet.Dense.pack ((grid021F.drop 88).take 2) 6251 72 3 3 f33v90 = f33v88 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q88 : Jet.Dense.pack (grid021F.drop 88) 6251 72 3 3 0 = f33v88 :=
  Jet.Dense.suffix (start := 88) (count := 2) f33q90 f33p88

noncomputable def f33v86 : Nat := sevenBlock! grid021F 6251 72 3 3 86 2 f33v88

private theorem f33p86 : Jet.Dense.pack ((grid021F.drop 86).take 2) 6251 72 3 3 f33v88 = f33v86 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q86 : Jet.Dense.pack (grid021F.drop 86) 6251 72 3 3 0 = f33v86 :=
  Jet.Dense.suffix (start := 86) (count := 2) f33q88 f33p86

noncomputable def f33v84 : Nat := sevenBlock! grid021F 6251 72 3 3 84 2 f33v86

private theorem f33p84 : Jet.Dense.pack ((grid021F.drop 84).take 2) 6251 72 3 3 f33v86 = f33v84 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q84 : Jet.Dense.pack (grid021F.drop 84) 6251 72 3 3 0 = f33v84 :=
  Jet.Dense.suffix (start := 84) (count := 2) f33q86 f33p84

noncomputable def f33v82 : Nat := sevenBlock! grid021F 6251 72 3 3 82 2 f33v84

private theorem f33p82 : Jet.Dense.pack ((grid021F.drop 82).take 2) 6251 72 3 3 f33v84 = f33v82 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q82 : Jet.Dense.pack (grid021F.drop 82) 6251 72 3 3 0 = f33v82 :=
  Jet.Dense.suffix (start := 82) (count := 2) f33q84 f33p82

noncomputable def f33v80 : Nat := sevenBlock! grid021F 6251 72 3 3 80 2 f33v82

private theorem f33p80 : Jet.Dense.pack ((grid021F.drop 80).take 2) 6251 72 3 3 f33v82 = f33v80 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f33q80 : Jet.Dense.pack (grid021F.drop 80) 6251 72 3 3 0 = f33v80 :=
  Jet.Dense.suffix (start := 80) (count := 2) f33q82 f33p80

end Erdos699.Seven
