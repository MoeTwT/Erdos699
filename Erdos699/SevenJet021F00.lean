module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F00P1

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f00v78 : Nat := sevenBlock! grid021F 6251 56 0 0 78 3 f00v81

private theorem f00p78 : Jet.Dense.pack ((grid021F.drop 78).take 3) 6251 56 0 0 f00v81 = f00v78 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q78 : Jet.Dense.pack (grid021F.drop 78) 6251 56 0 0 0 = f00v78 :=
  Jet.Dense.suffix (start := 78) (count := 3) f00q81 f00p78

noncomputable def f00v75 : Nat := sevenBlock! grid021F 6251 56 0 0 75 3 f00v78

private theorem f00p75 : Jet.Dense.pack ((grid021F.drop 75).take 3) 6251 56 0 0 f00v78 = f00v75 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q75 : Jet.Dense.pack (grid021F.drop 75) 6251 56 0 0 0 = f00v75 :=
  Jet.Dense.suffix (start := 75) (count := 3) f00q78 f00p75

noncomputable def f00v72 : Nat := sevenBlock! grid021F 6251 56 0 0 72 3 f00v75

private theorem f00p72 : Jet.Dense.pack ((grid021F.drop 72).take 3) 6251 56 0 0 f00v75 = f00v72 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q72 : Jet.Dense.pack (grid021F.drop 72) 6251 56 0 0 0 = f00v72 :=
  Jet.Dense.suffix (start := 72) (count := 3) f00q75 f00p72

noncomputable def f00v69 : Nat := sevenBlock! grid021F 6251 56 0 0 69 3 f00v72

private theorem f00p69 : Jet.Dense.pack ((grid021F.drop 69).take 3) 6251 56 0 0 f00v72 = f00v69 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q69 : Jet.Dense.pack (grid021F.drop 69) 6251 56 0 0 0 = f00v69 :=
  Jet.Dense.suffix (start := 69) (count := 3) f00q72 f00p69

noncomputable def f00v66 : Nat := sevenBlock! grid021F 6251 56 0 0 66 3 f00v69

private theorem f00p66 : Jet.Dense.pack ((grid021F.drop 66).take 3) 6251 56 0 0 f00v69 = f00v66 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q66 : Jet.Dense.pack (grid021F.drop 66) 6251 56 0 0 0 = f00v66 :=
  Jet.Dense.suffix (start := 66) (count := 3) f00q69 f00p66

noncomputable def f00v63 : Nat := sevenBlock! grid021F 6251 56 0 0 63 3 f00v66

private theorem f00p63 : Jet.Dense.pack ((grid021F.drop 63).take 3) 6251 56 0 0 f00v66 = f00v63 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q63 : Jet.Dense.pack (grid021F.drop 63) 6251 56 0 0 0 = f00v63 :=
  Jet.Dense.suffix (start := 63) (count := 3) f00q66 f00p63

noncomputable def f00v60 : Nat := sevenBlock! grid021F 6251 56 0 0 60 3 f00v63

private theorem f00p60 : Jet.Dense.pack ((grid021F.drop 60).take 3) 6251 56 0 0 f00v63 = f00v60 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q60 : Jet.Dense.pack (grid021F.drop 60) 6251 56 0 0 0 = f00v60 :=
  Jet.Dense.suffix (start := 60) (count := 3) f00q63 f00p60

noncomputable def f00v57 : Nat := sevenBlock! grid021F 6251 56 0 0 57 3 f00v60

private theorem f00p57 : Jet.Dense.pack ((grid021F.drop 57).take 3) 6251 56 0 0 f00v60 = f00v57 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q57 : Jet.Dense.pack (grid021F.drop 57) 6251 56 0 0 0 = f00v57 :=
  Jet.Dense.suffix (start := 57) (count := 3) f00q60 f00p57

noncomputable def f00v54 : Nat := sevenBlock! grid021F 6251 56 0 0 54 3 f00v57

private theorem f00p54 : Jet.Dense.pack ((grid021F.drop 54).take 3) 6251 56 0 0 f00v57 = f00v54 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q54 : Jet.Dense.pack (grid021F.drop 54) 6251 56 0 0 0 = f00v54 :=
  Jet.Dense.suffix (start := 54) (count := 3) f00q57 f00p54

noncomputable def f00v51 : Nat := sevenBlock! grid021F 6251 56 0 0 51 3 f00v54

private theorem f00p51 : Jet.Dense.pack ((grid021F.drop 51).take 3) 6251 56 0 0 f00v54 = f00v51 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q51 : Jet.Dense.pack (grid021F.drop 51) 6251 56 0 0 0 = f00v51 :=
  Jet.Dense.suffix (start := 51) (count := 3) f00q54 f00p51

noncomputable def f00v48 : Nat := sevenBlock! grid021F 6251 56 0 0 48 3 f00v51

private theorem f00p48 : Jet.Dense.pack ((grid021F.drop 48).take 3) 6251 56 0 0 f00v51 = f00v48 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q48 : Jet.Dense.pack (grid021F.drop 48) 6251 56 0 0 0 = f00v48 :=
  Jet.Dense.suffix (start := 48) (count := 3) f00q51 f00p48

noncomputable def f00v45 : Nat := sevenBlock! grid021F 6251 56 0 0 45 3 f00v48

private theorem f00p45 : Jet.Dense.pack ((grid021F.drop 45).take 3) 6251 56 0 0 f00v48 = f00v45 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q45 : Jet.Dense.pack (grid021F.drop 45) 6251 56 0 0 0 = f00v45 :=
  Jet.Dense.suffix (start := 45) (count := 3) f00q48 f00p45

noncomputable def f00v42 : Nat := sevenBlock! grid021F 6251 56 0 0 42 3 f00v45

private theorem f00p42 : Jet.Dense.pack ((grid021F.drop 42).take 3) 6251 56 0 0 f00v45 = f00v42 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q42 : Jet.Dense.pack (grid021F.drop 42) 6251 56 0 0 0 = f00v42 :=
  Jet.Dense.suffix (start := 42) (count := 3) f00q45 f00p42

noncomputable def f00v39 : Nat := sevenBlock! grid021F 6251 56 0 0 39 3 f00v42

private theorem f00p39 : Jet.Dense.pack ((grid021F.drop 39).take 3) 6251 56 0 0 f00v42 = f00v39 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q39 : Jet.Dense.pack (grid021F.drop 39) 6251 56 0 0 0 = f00v39 :=
  Jet.Dense.suffix (start := 39) (count := 3) f00q42 f00p39

noncomputable def f00v36 : Nat := sevenBlock! grid021F 6251 56 0 0 36 3 f00v39

private theorem f00p36 : Jet.Dense.pack ((grid021F.drop 36).take 3) 6251 56 0 0 f00v39 = f00v36 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q36 : Jet.Dense.pack (grid021F.drop 36) 6251 56 0 0 0 = f00v36 :=
  Jet.Dense.suffix (start := 36) (count := 3) f00q39 f00p36

noncomputable def f00v33 : Nat := sevenBlock! grid021F 6251 56 0 0 33 3 f00v36

private theorem f00p33 : Jet.Dense.pack ((grid021F.drop 33).take 3) 6251 56 0 0 f00v36 = f00v33 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q33 : Jet.Dense.pack (grid021F.drop 33) 6251 56 0 0 0 = f00v33 :=
  Jet.Dense.suffix (start := 33) (count := 3) f00q36 f00p33

noncomputable def f00v30 : Nat := sevenBlock! grid021F 6251 56 0 0 30 3 f00v33

private theorem f00p30 : Jet.Dense.pack ((grid021F.drop 30).take 3) 6251 56 0 0 f00v33 = f00v30 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q30 : Jet.Dense.pack (grid021F.drop 30) 6251 56 0 0 0 = f00v30 :=
  Jet.Dense.suffix (start := 30) (count := 3) f00q33 f00p30

noncomputable def f00v27 : Nat := sevenBlock! grid021F 6251 56 0 0 27 3 f00v30

private theorem f00p27 : Jet.Dense.pack ((grid021F.drop 27).take 3) 6251 56 0 0 f00v30 = f00v27 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q27 : Jet.Dense.pack (grid021F.drop 27) 6251 56 0 0 0 = f00v27 :=
  Jet.Dense.suffix (start := 27) (count := 3) f00q30 f00p27

noncomputable def f00v24 : Nat := sevenBlock! grid021F 6251 56 0 0 24 3 f00v27

private theorem f00p24 : Jet.Dense.pack ((grid021F.drop 24).take 3) 6251 56 0 0 f00v27 = f00v24 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q24 : Jet.Dense.pack (grid021F.drop 24) 6251 56 0 0 0 = f00v24 :=
  Jet.Dense.suffix (start := 24) (count := 3) f00q27 f00p24

noncomputable def f00v21 : Nat := sevenBlock! grid021F 6251 56 0 0 21 3 f00v24

private theorem f00p21 : Jet.Dense.pack ((grid021F.drop 21).take 3) 6251 56 0 0 f00v24 = f00v21 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q21 : Jet.Dense.pack (grid021F.drop 21) 6251 56 0 0 0 = f00v21 :=
  Jet.Dense.suffix (start := 21) (count := 3) f00q24 f00p21

noncomputable def f00v18 : Nat := sevenBlock! grid021F 6251 56 0 0 18 3 f00v21

private theorem f00p18 : Jet.Dense.pack ((grid021F.drop 18).take 3) 6251 56 0 0 f00v21 = f00v18 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q18 : Jet.Dense.pack (grid021F.drop 18) 6251 56 0 0 0 = f00v18 :=
  Jet.Dense.suffix (start := 18) (count := 3) f00q21 f00p18

noncomputable def f00v15 : Nat := sevenBlock! grid021F 6251 56 0 0 15 3 f00v18

private theorem f00p15 : Jet.Dense.pack ((grid021F.drop 15).take 3) 6251 56 0 0 f00v18 = f00v15 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q15 : Jet.Dense.pack (grid021F.drop 15) 6251 56 0 0 0 = f00v15 :=
  Jet.Dense.suffix (start := 15) (count := 3) f00q18 f00p15

noncomputable def f00v12 : Nat := sevenBlock! grid021F 6251 56 0 0 12 3 f00v15

private theorem f00p12 : Jet.Dense.pack ((grid021F.drop 12).take 3) 6251 56 0 0 f00v15 = f00v12 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q12 : Jet.Dense.pack (grid021F.drop 12) 6251 56 0 0 0 = f00v12 :=
  Jet.Dense.suffix (start := 12) (count := 3) f00q15 f00p12

noncomputable def f00v9 : Nat := sevenBlock! grid021F 6251 56 0 0 9 3 f00v12

private theorem f00p9 : Jet.Dense.pack ((grid021F.drop 9).take 3) 6251 56 0 0 f00v12 = f00v9 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q9 : Jet.Dense.pack (grid021F.drop 9) 6251 56 0 0 0 = f00v9 :=
  Jet.Dense.suffix (start := 9) (count := 3) f00q12 f00p9

noncomputable def f00v6 : Nat := sevenBlock! grid021F 6251 56 0 0 6 3 f00v9

private theorem f00p6 : Jet.Dense.pack ((grid021F.drop 6).take 3) 6251 56 0 0 f00v9 = f00v6 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q6 : Jet.Dense.pack (grid021F.drop 6) 6251 56 0 0 0 = f00v6 :=
  Jet.Dense.suffix (start := 6) (count := 3) f00q9 f00p6

noncomputable def f00v3 : Nat := sevenBlock! grid021F 6251 56 0 0 3 3 f00v6

private theorem f00p3 : Jet.Dense.pack ((grid021F.drop 3).take 3) 6251 56 0 0 f00v6 = f00v3 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f00q3 : Jet.Dense.pack (grid021F.drop 3) 6251 56 0 0 0 = f00v3 :=
  Jet.Dense.suffix (start := 3) (count := 3) f00q6 f00p3

private theorem f00p0 : Jet.Dense.pack (grid021F.take 3) 6251 56 0 0 f00v3 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F00 : Jet.Dense.pack grid021F 6251 56 0 0 0 = 0 :=
  Jet.Dense.first (count := 3) f00q3 f00p0

end Erdos699.Seven
