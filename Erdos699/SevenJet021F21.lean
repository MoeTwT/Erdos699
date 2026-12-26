module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F21P1

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f21v78 : Nat := sevenBlock! grid021F 6251 57 2 1 78 3 f21v81

private theorem f21p78 : Jet.Dense.pack ((grid021F.drop 78).take 3) 6251 57 2 1 f21v81 = f21v78 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q78 : Jet.Dense.pack (grid021F.drop 78) 6251 57 2 1 0 = f21v78 :=
  Jet.Dense.suffix (start := 78) (count := 3) f21q81 f21p78

noncomputable def f21v75 : Nat := sevenBlock! grid021F 6251 57 2 1 75 3 f21v78

private theorem f21p75 : Jet.Dense.pack ((grid021F.drop 75).take 3) 6251 57 2 1 f21v78 = f21v75 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q75 : Jet.Dense.pack (grid021F.drop 75) 6251 57 2 1 0 = f21v75 :=
  Jet.Dense.suffix (start := 75) (count := 3) f21q78 f21p75

noncomputable def f21v72 : Nat := sevenBlock! grid021F 6251 57 2 1 72 3 f21v75

private theorem f21p72 : Jet.Dense.pack ((grid021F.drop 72).take 3) 6251 57 2 1 f21v75 = f21v72 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q72 : Jet.Dense.pack (grid021F.drop 72) 6251 57 2 1 0 = f21v72 :=
  Jet.Dense.suffix (start := 72) (count := 3) f21q75 f21p72

noncomputable def f21v69 : Nat := sevenBlock! grid021F 6251 57 2 1 69 3 f21v72

private theorem f21p69 : Jet.Dense.pack ((grid021F.drop 69).take 3) 6251 57 2 1 f21v72 = f21v69 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q69 : Jet.Dense.pack (grid021F.drop 69) 6251 57 2 1 0 = f21v69 :=
  Jet.Dense.suffix (start := 69) (count := 3) f21q72 f21p69

noncomputable def f21v66 : Nat := sevenBlock! grid021F 6251 57 2 1 66 3 f21v69

private theorem f21p66 : Jet.Dense.pack ((grid021F.drop 66).take 3) 6251 57 2 1 f21v69 = f21v66 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q66 : Jet.Dense.pack (grid021F.drop 66) 6251 57 2 1 0 = f21v66 :=
  Jet.Dense.suffix (start := 66) (count := 3) f21q69 f21p66

noncomputable def f21v63 : Nat := sevenBlock! grid021F 6251 57 2 1 63 3 f21v66

private theorem f21p63 : Jet.Dense.pack ((grid021F.drop 63).take 3) 6251 57 2 1 f21v66 = f21v63 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q63 : Jet.Dense.pack (grid021F.drop 63) 6251 57 2 1 0 = f21v63 :=
  Jet.Dense.suffix (start := 63) (count := 3) f21q66 f21p63

noncomputable def f21v60 : Nat := sevenBlock! grid021F 6251 57 2 1 60 3 f21v63

private theorem f21p60 : Jet.Dense.pack ((grid021F.drop 60).take 3) 6251 57 2 1 f21v63 = f21v60 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q60 : Jet.Dense.pack (grid021F.drop 60) 6251 57 2 1 0 = f21v60 :=
  Jet.Dense.suffix (start := 60) (count := 3) f21q63 f21p60

noncomputable def f21v57 : Nat := sevenBlock! grid021F 6251 57 2 1 57 3 f21v60

private theorem f21p57 : Jet.Dense.pack ((grid021F.drop 57).take 3) 6251 57 2 1 f21v60 = f21v57 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q57 : Jet.Dense.pack (grid021F.drop 57) 6251 57 2 1 0 = f21v57 :=
  Jet.Dense.suffix (start := 57) (count := 3) f21q60 f21p57

noncomputable def f21v54 : Nat := sevenBlock! grid021F 6251 57 2 1 54 3 f21v57

private theorem f21p54 : Jet.Dense.pack ((grid021F.drop 54).take 3) 6251 57 2 1 f21v57 = f21v54 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q54 : Jet.Dense.pack (grid021F.drop 54) 6251 57 2 1 0 = f21v54 :=
  Jet.Dense.suffix (start := 54) (count := 3) f21q57 f21p54

noncomputable def f21v51 : Nat := sevenBlock! grid021F 6251 57 2 1 51 3 f21v54

private theorem f21p51 : Jet.Dense.pack ((grid021F.drop 51).take 3) 6251 57 2 1 f21v54 = f21v51 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q51 : Jet.Dense.pack (grid021F.drop 51) 6251 57 2 1 0 = f21v51 :=
  Jet.Dense.suffix (start := 51) (count := 3) f21q54 f21p51

noncomputable def f21v48 : Nat := sevenBlock! grid021F 6251 57 2 1 48 3 f21v51

private theorem f21p48 : Jet.Dense.pack ((grid021F.drop 48).take 3) 6251 57 2 1 f21v51 = f21v48 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q48 : Jet.Dense.pack (grid021F.drop 48) 6251 57 2 1 0 = f21v48 :=
  Jet.Dense.suffix (start := 48) (count := 3) f21q51 f21p48

noncomputable def f21v45 : Nat := sevenBlock! grid021F 6251 57 2 1 45 3 f21v48

private theorem f21p45 : Jet.Dense.pack ((grid021F.drop 45).take 3) 6251 57 2 1 f21v48 = f21v45 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q45 : Jet.Dense.pack (grid021F.drop 45) 6251 57 2 1 0 = f21v45 :=
  Jet.Dense.suffix (start := 45) (count := 3) f21q48 f21p45

noncomputable def f21v42 : Nat := sevenBlock! grid021F 6251 57 2 1 42 3 f21v45

private theorem f21p42 : Jet.Dense.pack ((grid021F.drop 42).take 3) 6251 57 2 1 f21v45 = f21v42 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q42 : Jet.Dense.pack (grid021F.drop 42) 6251 57 2 1 0 = f21v42 :=
  Jet.Dense.suffix (start := 42) (count := 3) f21q45 f21p42

noncomputable def f21v39 : Nat := sevenBlock! grid021F 6251 57 2 1 39 3 f21v42

private theorem f21p39 : Jet.Dense.pack ((grid021F.drop 39).take 3) 6251 57 2 1 f21v42 = f21v39 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q39 : Jet.Dense.pack (grid021F.drop 39) 6251 57 2 1 0 = f21v39 :=
  Jet.Dense.suffix (start := 39) (count := 3) f21q42 f21p39

noncomputable def f21v36 : Nat := sevenBlock! grid021F 6251 57 2 1 36 3 f21v39

private theorem f21p36 : Jet.Dense.pack ((grid021F.drop 36).take 3) 6251 57 2 1 f21v39 = f21v36 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q36 : Jet.Dense.pack (grid021F.drop 36) 6251 57 2 1 0 = f21v36 :=
  Jet.Dense.suffix (start := 36) (count := 3) f21q39 f21p36

noncomputable def f21v33 : Nat := sevenBlock! grid021F 6251 57 2 1 33 3 f21v36

private theorem f21p33 : Jet.Dense.pack ((grid021F.drop 33).take 3) 6251 57 2 1 f21v36 = f21v33 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q33 : Jet.Dense.pack (grid021F.drop 33) 6251 57 2 1 0 = f21v33 :=
  Jet.Dense.suffix (start := 33) (count := 3) f21q36 f21p33

noncomputable def f21v30 : Nat := sevenBlock! grid021F 6251 57 2 1 30 3 f21v33

private theorem f21p30 : Jet.Dense.pack ((grid021F.drop 30).take 3) 6251 57 2 1 f21v33 = f21v30 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q30 : Jet.Dense.pack (grid021F.drop 30) 6251 57 2 1 0 = f21v30 :=
  Jet.Dense.suffix (start := 30) (count := 3) f21q33 f21p30

noncomputable def f21v27 : Nat := sevenBlock! grid021F 6251 57 2 1 27 3 f21v30

private theorem f21p27 : Jet.Dense.pack ((grid021F.drop 27).take 3) 6251 57 2 1 f21v30 = f21v27 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q27 : Jet.Dense.pack (grid021F.drop 27) 6251 57 2 1 0 = f21v27 :=
  Jet.Dense.suffix (start := 27) (count := 3) f21q30 f21p27

noncomputable def f21v24 : Nat := sevenBlock! grid021F 6251 57 2 1 24 3 f21v27

private theorem f21p24 : Jet.Dense.pack ((grid021F.drop 24).take 3) 6251 57 2 1 f21v27 = f21v24 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q24 : Jet.Dense.pack (grid021F.drop 24) 6251 57 2 1 0 = f21v24 :=
  Jet.Dense.suffix (start := 24) (count := 3) f21q27 f21p24

noncomputable def f21v21 : Nat := sevenBlock! grid021F 6251 57 2 1 21 3 f21v24

private theorem f21p21 : Jet.Dense.pack ((grid021F.drop 21).take 3) 6251 57 2 1 f21v24 = f21v21 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q21 : Jet.Dense.pack (grid021F.drop 21) 6251 57 2 1 0 = f21v21 :=
  Jet.Dense.suffix (start := 21) (count := 3) f21q24 f21p21

noncomputable def f21v18 : Nat := sevenBlock! grid021F 6251 57 2 1 18 3 f21v21

private theorem f21p18 : Jet.Dense.pack ((grid021F.drop 18).take 3) 6251 57 2 1 f21v21 = f21v18 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q18 : Jet.Dense.pack (grid021F.drop 18) 6251 57 2 1 0 = f21v18 :=
  Jet.Dense.suffix (start := 18) (count := 3) f21q21 f21p18

noncomputable def f21v15 : Nat := sevenBlock! grid021F 6251 57 2 1 15 3 f21v18

private theorem f21p15 : Jet.Dense.pack ((grid021F.drop 15).take 3) 6251 57 2 1 f21v18 = f21v15 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q15 : Jet.Dense.pack (grid021F.drop 15) 6251 57 2 1 0 = f21v15 :=
  Jet.Dense.suffix (start := 15) (count := 3) f21q18 f21p15

noncomputable def f21v12 : Nat := sevenBlock! grid021F 6251 57 2 1 12 3 f21v15

private theorem f21p12 : Jet.Dense.pack ((grid021F.drop 12).take 3) 6251 57 2 1 f21v15 = f21v12 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q12 : Jet.Dense.pack (grid021F.drop 12) 6251 57 2 1 0 = f21v12 :=
  Jet.Dense.suffix (start := 12) (count := 3) f21q15 f21p12

noncomputable def f21v9 : Nat := sevenBlock! grid021F 6251 57 2 1 9 3 f21v12

private theorem f21p9 : Jet.Dense.pack ((grid021F.drop 9).take 3) 6251 57 2 1 f21v12 = f21v9 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q9 : Jet.Dense.pack (grid021F.drop 9) 6251 57 2 1 0 = f21v9 :=
  Jet.Dense.suffix (start := 9) (count := 3) f21q12 f21p9

noncomputable def f21v6 : Nat := sevenBlock! grid021F 6251 57 2 1 6 3 f21v9

private theorem f21p6 : Jet.Dense.pack ((grid021F.drop 6).take 3) 6251 57 2 1 f21v9 = f21v6 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q6 : Jet.Dense.pack (grid021F.drop 6) 6251 57 2 1 0 = f21v6 :=
  Jet.Dense.suffix (start := 6) (count := 3) f21q9 f21p6

noncomputable def f21v3 : Nat := sevenBlock! grid021F 6251 57 2 1 3 3 f21v6

private theorem f21p3 : Jet.Dense.pack ((grid021F.drop 3).take 3) 6251 57 2 1 f21v6 = f21v3 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f21q3 : Jet.Dense.pack (grid021F.drop 3) 6251 57 2 1 0 = f21v3 :=
  Jet.Dense.suffix (start := 3) (count := 3) f21q6 f21p3

private theorem f21p0 : Jet.Dense.pack (grid021F.take 3) 6251 57 2 1 f21v3 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F21 : Jet.Dense.pack grid021F 6251 57 2 1 0 = 0 :=
  Jet.Dense.first (count := 3) f21q3 f21p0

end Erdos699.Seven
