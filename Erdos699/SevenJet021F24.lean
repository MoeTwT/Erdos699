module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F24P1

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f24v78 : Nat := sevenBlock! grid021F 6251 61 2 4 78 3 f24v81

private theorem f24p78 : Jet.Dense.pack ((grid021F.drop 78).take 3) 6251 61 2 4 f24v81 = f24v78 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q78 : Jet.Dense.pack (grid021F.drop 78) 6251 61 2 4 0 = f24v78 :=
  Jet.Dense.suffix (start := 78) (count := 3) f24q81 f24p78

noncomputable def f24v75 : Nat := sevenBlock! grid021F 6251 61 2 4 75 3 f24v78

private theorem f24p75 : Jet.Dense.pack ((grid021F.drop 75).take 3) 6251 61 2 4 f24v78 = f24v75 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q75 : Jet.Dense.pack (grid021F.drop 75) 6251 61 2 4 0 = f24v75 :=
  Jet.Dense.suffix (start := 75) (count := 3) f24q78 f24p75

noncomputable def f24v72 : Nat := sevenBlock! grid021F 6251 61 2 4 72 3 f24v75

private theorem f24p72 : Jet.Dense.pack ((grid021F.drop 72).take 3) 6251 61 2 4 f24v75 = f24v72 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q72 : Jet.Dense.pack (grid021F.drop 72) 6251 61 2 4 0 = f24v72 :=
  Jet.Dense.suffix (start := 72) (count := 3) f24q75 f24p72

noncomputable def f24v69 : Nat := sevenBlock! grid021F 6251 61 2 4 69 3 f24v72

private theorem f24p69 : Jet.Dense.pack ((grid021F.drop 69).take 3) 6251 61 2 4 f24v72 = f24v69 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q69 : Jet.Dense.pack (grid021F.drop 69) 6251 61 2 4 0 = f24v69 :=
  Jet.Dense.suffix (start := 69) (count := 3) f24q72 f24p69

noncomputable def f24v66 : Nat := sevenBlock! grid021F 6251 61 2 4 66 3 f24v69

private theorem f24p66 : Jet.Dense.pack ((grid021F.drop 66).take 3) 6251 61 2 4 f24v69 = f24v66 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q66 : Jet.Dense.pack (grid021F.drop 66) 6251 61 2 4 0 = f24v66 :=
  Jet.Dense.suffix (start := 66) (count := 3) f24q69 f24p66

noncomputable def f24v63 : Nat := sevenBlock! grid021F 6251 61 2 4 63 3 f24v66

private theorem f24p63 : Jet.Dense.pack ((grid021F.drop 63).take 3) 6251 61 2 4 f24v66 = f24v63 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q63 : Jet.Dense.pack (grid021F.drop 63) 6251 61 2 4 0 = f24v63 :=
  Jet.Dense.suffix (start := 63) (count := 3) f24q66 f24p63

noncomputable def f24v60 : Nat := sevenBlock! grid021F 6251 61 2 4 60 3 f24v63

private theorem f24p60 : Jet.Dense.pack ((grid021F.drop 60).take 3) 6251 61 2 4 f24v63 = f24v60 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q60 : Jet.Dense.pack (grid021F.drop 60) 6251 61 2 4 0 = f24v60 :=
  Jet.Dense.suffix (start := 60) (count := 3) f24q63 f24p60

noncomputable def f24v57 : Nat := sevenBlock! grid021F 6251 61 2 4 57 3 f24v60

private theorem f24p57 : Jet.Dense.pack ((grid021F.drop 57).take 3) 6251 61 2 4 f24v60 = f24v57 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q57 : Jet.Dense.pack (grid021F.drop 57) 6251 61 2 4 0 = f24v57 :=
  Jet.Dense.suffix (start := 57) (count := 3) f24q60 f24p57

noncomputable def f24v54 : Nat := sevenBlock! grid021F 6251 61 2 4 54 3 f24v57

private theorem f24p54 : Jet.Dense.pack ((grid021F.drop 54).take 3) 6251 61 2 4 f24v57 = f24v54 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q54 : Jet.Dense.pack (grid021F.drop 54) 6251 61 2 4 0 = f24v54 :=
  Jet.Dense.suffix (start := 54) (count := 3) f24q57 f24p54

noncomputable def f24v51 : Nat := sevenBlock! grid021F 6251 61 2 4 51 3 f24v54

private theorem f24p51 : Jet.Dense.pack ((grid021F.drop 51).take 3) 6251 61 2 4 f24v54 = f24v51 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q51 : Jet.Dense.pack (grid021F.drop 51) 6251 61 2 4 0 = f24v51 :=
  Jet.Dense.suffix (start := 51) (count := 3) f24q54 f24p51

noncomputable def f24v48 : Nat := sevenBlock! grid021F 6251 61 2 4 48 3 f24v51

private theorem f24p48 : Jet.Dense.pack ((grid021F.drop 48).take 3) 6251 61 2 4 f24v51 = f24v48 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q48 : Jet.Dense.pack (grid021F.drop 48) 6251 61 2 4 0 = f24v48 :=
  Jet.Dense.suffix (start := 48) (count := 3) f24q51 f24p48

noncomputable def f24v45 : Nat := sevenBlock! grid021F 6251 61 2 4 45 3 f24v48

private theorem f24p45 : Jet.Dense.pack ((grid021F.drop 45).take 3) 6251 61 2 4 f24v48 = f24v45 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q45 : Jet.Dense.pack (grid021F.drop 45) 6251 61 2 4 0 = f24v45 :=
  Jet.Dense.suffix (start := 45) (count := 3) f24q48 f24p45

noncomputable def f24v42 : Nat := sevenBlock! grid021F 6251 61 2 4 42 3 f24v45

private theorem f24p42 : Jet.Dense.pack ((grid021F.drop 42).take 3) 6251 61 2 4 f24v45 = f24v42 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q42 : Jet.Dense.pack (grid021F.drop 42) 6251 61 2 4 0 = f24v42 :=
  Jet.Dense.suffix (start := 42) (count := 3) f24q45 f24p42

noncomputable def f24v39 : Nat := sevenBlock! grid021F 6251 61 2 4 39 3 f24v42

private theorem f24p39 : Jet.Dense.pack ((grid021F.drop 39).take 3) 6251 61 2 4 f24v42 = f24v39 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q39 : Jet.Dense.pack (grid021F.drop 39) 6251 61 2 4 0 = f24v39 :=
  Jet.Dense.suffix (start := 39) (count := 3) f24q42 f24p39

noncomputable def f24v36 : Nat := sevenBlock! grid021F 6251 61 2 4 36 3 f24v39

private theorem f24p36 : Jet.Dense.pack ((grid021F.drop 36).take 3) 6251 61 2 4 f24v39 = f24v36 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q36 : Jet.Dense.pack (grid021F.drop 36) 6251 61 2 4 0 = f24v36 :=
  Jet.Dense.suffix (start := 36) (count := 3) f24q39 f24p36

noncomputable def f24v33 : Nat := sevenBlock! grid021F 6251 61 2 4 33 3 f24v36

private theorem f24p33 : Jet.Dense.pack ((grid021F.drop 33).take 3) 6251 61 2 4 f24v36 = f24v33 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q33 : Jet.Dense.pack (grid021F.drop 33) 6251 61 2 4 0 = f24v33 :=
  Jet.Dense.suffix (start := 33) (count := 3) f24q36 f24p33

noncomputable def f24v30 : Nat := sevenBlock! grid021F 6251 61 2 4 30 3 f24v33

private theorem f24p30 : Jet.Dense.pack ((grid021F.drop 30).take 3) 6251 61 2 4 f24v33 = f24v30 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q30 : Jet.Dense.pack (grid021F.drop 30) 6251 61 2 4 0 = f24v30 :=
  Jet.Dense.suffix (start := 30) (count := 3) f24q33 f24p30

noncomputable def f24v27 : Nat := sevenBlock! grid021F 6251 61 2 4 27 3 f24v30

private theorem f24p27 : Jet.Dense.pack ((grid021F.drop 27).take 3) 6251 61 2 4 f24v30 = f24v27 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q27 : Jet.Dense.pack (grid021F.drop 27) 6251 61 2 4 0 = f24v27 :=
  Jet.Dense.suffix (start := 27) (count := 3) f24q30 f24p27

noncomputable def f24v24 : Nat := sevenBlock! grid021F 6251 61 2 4 24 3 f24v27

private theorem f24p24 : Jet.Dense.pack ((grid021F.drop 24).take 3) 6251 61 2 4 f24v27 = f24v24 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q24 : Jet.Dense.pack (grid021F.drop 24) 6251 61 2 4 0 = f24v24 :=
  Jet.Dense.suffix (start := 24) (count := 3) f24q27 f24p24

noncomputable def f24v21 : Nat := sevenBlock! grid021F 6251 61 2 4 21 3 f24v24

private theorem f24p21 : Jet.Dense.pack ((grid021F.drop 21).take 3) 6251 61 2 4 f24v24 = f24v21 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q21 : Jet.Dense.pack (grid021F.drop 21) 6251 61 2 4 0 = f24v21 :=
  Jet.Dense.suffix (start := 21) (count := 3) f24q24 f24p21

noncomputable def f24v18 : Nat := sevenBlock! grid021F 6251 61 2 4 18 3 f24v21

private theorem f24p18 : Jet.Dense.pack ((grid021F.drop 18).take 3) 6251 61 2 4 f24v21 = f24v18 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q18 : Jet.Dense.pack (grid021F.drop 18) 6251 61 2 4 0 = f24v18 :=
  Jet.Dense.suffix (start := 18) (count := 3) f24q21 f24p18

noncomputable def f24v15 : Nat := sevenBlock! grid021F 6251 61 2 4 15 3 f24v18

private theorem f24p15 : Jet.Dense.pack ((grid021F.drop 15).take 3) 6251 61 2 4 f24v18 = f24v15 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q15 : Jet.Dense.pack (grid021F.drop 15) 6251 61 2 4 0 = f24v15 :=
  Jet.Dense.suffix (start := 15) (count := 3) f24q18 f24p15

noncomputable def f24v12 : Nat := sevenBlock! grid021F 6251 61 2 4 12 3 f24v15

private theorem f24p12 : Jet.Dense.pack ((grid021F.drop 12).take 3) 6251 61 2 4 f24v15 = f24v12 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q12 : Jet.Dense.pack (grid021F.drop 12) 6251 61 2 4 0 = f24v12 :=
  Jet.Dense.suffix (start := 12) (count := 3) f24q15 f24p12

noncomputable def f24v9 : Nat := sevenBlock! grid021F 6251 61 2 4 9 3 f24v12

private theorem f24p9 : Jet.Dense.pack ((grid021F.drop 9).take 3) 6251 61 2 4 f24v12 = f24v9 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q9 : Jet.Dense.pack (grid021F.drop 9) 6251 61 2 4 0 = f24v9 :=
  Jet.Dense.suffix (start := 9) (count := 3) f24q12 f24p9

noncomputable def f24v6 : Nat := sevenBlock! grid021F 6251 61 2 4 6 3 f24v9

private theorem f24p6 : Jet.Dense.pack ((grid021F.drop 6).take 3) 6251 61 2 4 f24v9 = f24v6 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q6 : Jet.Dense.pack (grid021F.drop 6) 6251 61 2 4 0 = f24v6 :=
  Jet.Dense.suffix (start := 6) (count := 3) f24q9 f24p6

noncomputable def f24v3 : Nat := sevenBlock! grid021F 6251 61 2 4 3 3 f24v6

private theorem f24p3 : Jet.Dense.pack ((grid021F.drop 3).take 3) 6251 61 2 4 f24v6 = f24v3 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f24q3 : Jet.Dense.pack (grid021F.drop 3) 6251 61 2 4 0 = f24v3 :=
  Jet.Dense.suffix (start := 3) (count := 3) f24q6 f24p3

private theorem f24p0 : Jet.Dense.pack (grid021F.take 3) 6251 61 2 4 f24v3 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F24 : Jet.Dense.pack grid021F 6251 61 2 4 0 = 0 :=
  Jet.Dense.first (count := 3) f24q3 f24p0

end Erdos699.Seven
