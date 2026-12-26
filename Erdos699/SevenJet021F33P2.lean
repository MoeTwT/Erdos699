module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F33P1

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f33v162 : Nat := sevenBlock! grid021F 6251 72 3 3 162 2 f33v164

private theorem f33p162 : Jet.Dense.pack ((grid021F.drop 162).take 2) 6251 72 3 3 f33v164 = f33v162 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q162 : Jet.Dense.pack (grid021F.drop 162) 6251 72 3 3 0 = f33v162 :=
  Jet.Dense.suffix (start := 162) (count := 2) f33q164 f33p162

noncomputable def f33v160 : Nat := sevenBlock! grid021F 6251 72 3 3 160 2 f33v162

private theorem f33p160 : Jet.Dense.pack ((grid021F.drop 160).take 2) 6251 72 3 3 f33v162 = f33v160 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q160 : Jet.Dense.pack (grid021F.drop 160) 6251 72 3 3 0 = f33v160 :=
  Jet.Dense.suffix (start := 160) (count := 2) f33q162 f33p160

noncomputable def f33v158 : Nat := sevenBlock! grid021F 6251 72 3 3 158 2 f33v160

private theorem f33p158 : Jet.Dense.pack ((grid021F.drop 158).take 2) 6251 72 3 3 f33v160 = f33v158 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q158 : Jet.Dense.pack (grid021F.drop 158) 6251 72 3 3 0 = f33v158 :=
  Jet.Dense.suffix (start := 158) (count := 2) f33q160 f33p158

noncomputable def f33v156 : Nat := sevenBlock! grid021F 6251 72 3 3 156 2 f33v158

private theorem f33p156 : Jet.Dense.pack ((grid021F.drop 156).take 2) 6251 72 3 3 f33v158 = f33v156 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q156 : Jet.Dense.pack (grid021F.drop 156) 6251 72 3 3 0 = f33v156 :=
  Jet.Dense.suffix (start := 156) (count := 2) f33q158 f33p156

noncomputable def f33v154 : Nat := sevenBlock! grid021F 6251 72 3 3 154 2 f33v156

private theorem f33p154 : Jet.Dense.pack ((grid021F.drop 154).take 2) 6251 72 3 3 f33v156 = f33v154 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q154 : Jet.Dense.pack (grid021F.drop 154) 6251 72 3 3 0 = f33v154 :=
  Jet.Dense.suffix (start := 154) (count := 2) f33q156 f33p154

noncomputable def f33v152 : Nat := sevenBlock! grid021F 6251 72 3 3 152 2 f33v154

private theorem f33p152 : Jet.Dense.pack ((grid021F.drop 152).take 2) 6251 72 3 3 f33v154 = f33v152 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q152 : Jet.Dense.pack (grid021F.drop 152) 6251 72 3 3 0 = f33v152 :=
  Jet.Dense.suffix (start := 152) (count := 2) f33q154 f33p152

noncomputable def f33v150 : Nat := sevenBlock! grid021F 6251 72 3 3 150 2 f33v152

private theorem f33p150 : Jet.Dense.pack ((grid021F.drop 150).take 2) 6251 72 3 3 f33v152 = f33v150 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q150 : Jet.Dense.pack (grid021F.drop 150) 6251 72 3 3 0 = f33v150 :=
  Jet.Dense.suffix (start := 150) (count := 2) f33q152 f33p150

noncomputable def f33v148 : Nat := sevenBlock! grid021F 6251 72 3 3 148 2 f33v150

private theorem f33p148 : Jet.Dense.pack ((grid021F.drop 148).take 2) 6251 72 3 3 f33v150 = f33v148 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q148 : Jet.Dense.pack (grid021F.drop 148) 6251 72 3 3 0 = f33v148 :=
  Jet.Dense.suffix (start := 148) (count := 2) f33q150 f33p148

noncomputable def f33v146 : Nat := sevenBlock! grid021F 6251 72 3 3 146 2 f33v148

private theorem f33p146 : Jet.Dense.pack ((grid021F.drop 146).take 2) 6251 72 3 3 f33v148 = f33v146 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q146 : Jet.Dense.pack (grid021F.drop 146) 6251 72 3 3 0 = f33v146 :=
  Jet.Dense.suffix (start := 146) (count := 2) f33q148 f33p146

noncomputable def f33v144 : Nat := sevenBlock! grid021F 6251 72 3 3 144 2 f33v146

private theorem f33p144 : Jet.Dense.pack ((grid021F.drop 144).take 2) 6251 72 3 3 f33v146 = f33v144 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q144 : Jet.Dense.pack (grid021F.drop 144) 6251 72 3 3 0 = f33v144 :=
  Jet.Dense.suffix (start := 144) (count := 2) f33q146 f33p144

noncomputable def f33v142 : Nat := sevenBlock! grid021F 6251 72 3 3 142 2 f33v144

private theorem f33p142 : Jet.Dense.pack ((grid021F.drop 142).take 2) 6251 72 3 3 f33v144 = f33v142 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q142 : Jet.Dense.pack (grid021F.drop 142) 6251 72 3 3 0 = f33v142 :=
  Jet.Dense.suffix (start := 142) (count := 2) f33q144 f33p142

noncomputable def f33v140 : Nat := sevenBlock! grid021F 6251 72 3 3 140 2 f33v142

private theorem f33p140 : Jet.Dense.pack ((grid021F.drop 140).take 2) 6251 72 3 3 f33v142 = f33v140 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q140 : Jet.Dense.pack (grid021F.drop 140) 6251 72 3 3 0 = f33v140 :=
  Jet.Dense.suffix (start := 140) (count := 2) f33q142 f33p140

noncomputable def f33v138 : Nat := sevenBlock! grid021F 6251 72 3 3 138 2 f33v140

private theorem f33p138 : Jet.Dense.pack ((grid021F.drop 138).take 2) 6251 72 3 3 f33v140 = f33v138 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q138 : Jet.Dense.pack (grid021F.drop 138) 6251 72 3 3 0 = f33v138 :=
  Jet.Dense.suffix (start := 138) (count := 2) f33q140 f33p138

noncomputable def f33v136 : Nat := sevenBlock! grid021F 6251 72 3 3 136 2 f33v138

private theorem f33p136 : Jet.Dense.pack ((grid021F.drop 136).take 2) 6251 72 3 3 f33v138 = f33v136 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q136 : Jet.Dense.pack (grid021F.drop 136) 6251 72 3 3 0 = f33v136 :=
  Jet.Dense.suffix (start := 136) (count := 2) f33q138 f33p136

noncomputable def f33v134 : Nat := sevenBlock! grid021F 6251 72 3 3 134 2 f33v136

private theorem f33p134 : Jet.Dense.pack ((grid021F.drop 134).take 2) 6251 72 3 3 f33v136 = f33v134 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q134 : Jet.Dense.pack (grid021F.drop 134) 6251 72 3 3 0 = f33v134 :=
  Jet.Dense.suffix (start := 134) (count := 2) f33q136 f33p134

noncomputable def f33v132 : Nat := sevenBlock! grid021F 6251 72 3 3 132 2 f33v134

private theorem f33p132 : Jet.Dense.pack ((grid021F.drop 132).take 2) 6251 72 3 3 f33v134 = f33v132 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q132 : Jet.Dense.pack (grid021F.drop 132) 6251 72 3 3 0 = f33v132 :=
  Jet.Dense.suffix (start := 132) (count := 2) f33q134 f33p132

noncomputable def f33v130 : Nat := sevenBlock! grid021F 6251 72 3 3 130 2 f33v132

private theorem f33p130 : Jet.Dense.pack ((grid021F.drop 130).take 2) 6251 72 3 3 f33v132 = f33v130 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q130 : Jet.Dense.pack (grid021F.drop 130) 6251 72 3 3 0 = f33v130 :=
  Jet.Dense.suffix (start := 130) (count := 2) f33q132 f33p130

noncomputable def f33v128 : Nat := sevenBlock! grid021F 6251 72 3 3 128 2 f33v130

private theorem f33p128 : Jet.Dense.pack ((grid021F.drop 128).take 2) 6251 72 3 3 f33v130 = f33v128 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q128 : Jet.Dense.pack (grid021F.drop 128) 6251 72 3 3 0 = f33v128 :=
  Jet.Dense.suffix (start := 128) (count := 2) f33q130 f33p128

noncomputable def f33v126 : Nat := sevenBlock! grid021F 6251 72 3 3 126 2 f33v128

private theorem f33p126 : Jet.Dense.pack ((grid021F.drop 126).take 2) 6251 72 3 3 f33v128 = f33v126 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q126 : Jet.Dense.pack (grid021F.drop 126) 6251 72 3 3 0 = f33v126 :=
  Jet.Dense.suffix (start := 126) (count := 2) f33q128 f33p126

noncomputable def f33v124 : Nat := sevenBlock! grid021F 6251 72 3 3 124 2 f33v126

private theorem f33p124 : Jet.Dense.pack ((grid021F.drop 124).take 2) 6251 72 3 3 f33v126 = f33v124 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q124 : Jet.Dense.pack (grid021F.drop 124) 6251 72 3 3 0 = f33v124 :=
  Jet.Dense.suffix (start := 124) (count := 2) f33q126 f33p124

noncomputable def f33v122 : Nat := sevenBlock! grid021F 6251 72 3 3 122 2 f33v124

private theorem f33p122 : Jet.Dense.pack ((grid021F.drop 122).take 2) 6251 72 3 3 f33v124 = f33v122 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f33q122 : Jet.Dense.pack (grid021F.drop 122) 6251 72 3 3 0 = f33v122 :=
  Jet.Dense.suffix (start := 122) (count := 2) f33q124 f33p122

end Erdos699.Seven
