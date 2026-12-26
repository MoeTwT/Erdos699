module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F12P1

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f12v78 : Nat := sevenBlock! grid021F 6251 57 1 2 78 3 f12v81

private theorem f12p78 : Jet.Dense.pack ((grid021F.drop 78).take 3) 6251 57 1 2 f12v81 = f12v78 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q78 : Jet.Dense.pack (grid021F.drop 78) 6251 57 1 2 0 = f12v78 :=
  Jet.Dense.suffix (start := 78) (count := 3) f12q81 f12p78

noncomputable def f12v75 : Nat := sevenBlock! grid021F 6251 57 1 2 75 3 f12v78

private theorem f12p75 : Jet.Dense.pack ((grid021F.drop 75).take 3) 6251 57 1 2 f12v78 = f12v75 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q75 : Jet.Dense.pack (grid021F.drop 75) 6251 57 1 2 0 = f12v75 :=
  Jet.Dense.suffix (start := 75) (count := 3) f12q78 f12p75

noncomputable def f12v72 : Nat := sevenBlock! grid021F 6251 57 1 2 72 3 f12v75

private theorem f12p72 : Jet.Dense.pack ((grid021F.drop 72).take 3) 6251 57 1 2 f12v75 = f12v72 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q72 : Jet.Dense.pack (grid021F.drop 72) 6251 57 1 2 0 = f12v72 :=
  Jet.Dense.suffix (start := 72) (count := 3) f12q75 f12p72

noncomputable def f12v69 : Nat := sevenBlock! grid021F 6251 57 1 2 69 3 f12v72

private theorem f12p69 : Jet.Dense.pack ((grid021F.drop 69).take 3) 6251 57 1 2 f12v72 = f12v69 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q69 : Jet.Dense.pack (grid021F.drop 69) 6251 57 1 2 0 = f12v69 :=
  Jet.Dense.suffix (start := 69) (count := 3) f12q72 f12p69

noncomputable def f12v66 : Nat := sevenBlock! grid021F 6251 57 1 2 66 3 f12v69

private theorem f12p66 : Jet.Dense.pack ((grid021F.drop 66).take 3) 6251 57 1 2 f12v69 = f12v66 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q66 : Jet.Dense.pack (grid021F.drop 66) 6251 57 1 2 0 = f12v66 :=
  Jet.Dense.suffix (start := 66) (count := 3) f12q69 f12p66

noncomputable def f12v63 : Nat := sevenBlock! grid021F 6251 57 1 2 63 3 f12v66

private theorem f12p63 : Jet.Dense.pack ((grid021F.drop 63).take 3) 6251 57 1 2 f12v66 = f12v63 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q63 : Jet.Dense.pack (grid021F.drop 63) 6251 57 1 2 0 = f12v63 :=
  Jet.Dense.suffix (start := 63) (count := 3) f12q66 f12p63

noncomputable def f12v60 : Nat := sevenBlock! grid021F 6251 57 1 2 60 3 f12v63

private theorem f12p60 : Jet.Dense.pack ((grid021F.drop 60).take 3) 6251 57 1 2 f12v63 = f12v60 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q60 : Jet.Dense.pack (grid021F.drop 60) 6251 57 1 2 0 = f12v60 :=
  Jet.Dense.suffix (start := 60) (count := 3) f12q63 f12p60

noncomputable def f12v57 : Nat := sevenBlock! grid021F 6251 57 1 2 57 3 f12v60

private theorem f12p57 : Jet.Dense.pack ((grid021F.drop 57).take 3) 6251 57 1 2 f12v60 = f12v57 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q57 : Jet.Dense.pack (grid021F.drop 57) 6251 57 1 2 0 = f12v57 :=
  Jet.Dense.suffix (start := 57) (count := 3) f12q60 f12p57

noncomputable def f12v54 : Nat := sevenBlock! grid021F 6251 57 1 2 54 3 f12v57

private theorem f12p54 : Jet.Dense.pack ((grid021F.drop 54).take 3) 6251 57 1 2 f12v57 = f12v54 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q54 : Jet.Dense.pack (grid021F.drop 54) 6251 57 1 2 0 = f12v54 :=
  Jet.Dense.suffix (start := 54) (count := 3) f12q57 f12p54

noncomputable def f12v51 : Nat := sevenBlock! grid021F 6251 57 1 2 51 3 f12v54

private theorem f12p51 : Jet.Dense.pack ((grid021F.drop 51).take 3) 6251 57 1 2 f12v54 = f12v51 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q51 : Jet.Dense.pack (grid021F.drop 51) 6251 57 1 2 0 = f12v51 :=
  Jet.Dense.suffix (start := 51) (count := 3) f12q54 f12p51

noncomputable def f12v48 : Nat := sevenBlock! grid021F 6251 57 1 2 48 3 f12v51

private theorem f12p48 : Jet.Dense.pack ((grid021F.drop 48).take 3) 6251 57 1 2 f12v51 = f12v48 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q48 : Jet.Dense.pack (grid021F.drop 48) 6251 57 1 2 0 = f12v48 :=
  Jet.Dense.suffix (start := 48) (count := 3) f12q51 f12p48

noncomputable def f12v45 : Nat := sevenBlock! grid021F 6251 57 1 2 45 3 f12v48

private theorem f12p45 : Jet.Dense.pack ((grid021F.drop 45).take 3) 6251 57 1 2 f12v48 = f12v45 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q45 : Jet.Dense.pack (grid021F.drop 45) 6251 57 1 2 0 = f12v45 :=
  Jet.Dense.suffix (start := 45) (count := 3) f12q48 f12p45

noncomputable def f12v42 : Nat := sevenBlock! grid021F 6251 57 1 2 42 3 f12v45

private theorem f12p42 : Jet.Dense.pack ((grid021F.drop 42).take 3) 6251 57 1 2 f12v45 = f12v42 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q42 : Jet.Dense.pack (grid021F.drop 42) 6251 57 1 2 0 = f12v42 :=
  Jet.Dense.suffix (start := 42) (count := 3) f12q45 f12p42

noncomputable def f12v39 : Nat := sevenBlock! grid021F 6251 57 1 2 39 3 f12v42

private theorem f12p39 : Jet.Dense.pack ((grid021F.drop 39).take 3) 6251 57 1 2 f12v42 = f12v39 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q39 : Jet.Dense.pack (grid021F.drop 39) 6251 57 1 2 0 = f12v39 :=
  Jet.Dense.suffix (start := 39) (count := 3) f12q42 f12p39

noncomputable def f12v36 : Nat := sevenBlock! grid021F 6251 57 1 2 36 3 f12v39

private theorem f12p36 : Jet.Dense.pack ((grid021F.drop 36).take 3) 6251 57 1 2 f12v39 = f12v36 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q36 : Jet.Dense.pack (grid021F.drop 36) 6251 57 1 2 0 = f12v36 :=
  Jet.Dense.suffix (start := 36) (count := 3) f12q39 f12p36

noncomputable def f12v33 : Nat := sevenBlock! grid021F 6251 57 1 2 33 3 f12v36

private theorem f12p33 : Jet.Dense.pack ((grid021F.drop 33).take 3) 6251 57 1 2 f12v36 = f12v33 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q33 : Jet.Dense.pack (grid021F.drop 33) 6251 57 1 2 0 = f12v33 :=
  Jet.Dense.suffix (start := 33) (count := 3) f12q36 f12p33

noncomputable def f12v30 : Nat := sevenBlock! grid021F 6251 57 1 2 30 3 f12v33

private theorem f12p30 : Jet.Dense.pack ((grid021F.drop 30).take 3) 6251 57 1 2 f12v33 = f12v30 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q30 : Jet.Dense.pack (grid021F.drop 30) 6251 57 1 2 0 = f12v30 :=
  Jet.Dense.suffix (start := 30) (count := 3) f12q33 f12p30

noncomputable def f12v27 : Nat := sevenBlock! grid021F 6251 57 1 2 27 3 f12v30

private theorem f12p27 : Jet.Dense.pack ((grid021F.drop 27).take 3) 6251 57 1 2 f12v30 = f12v27 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q27 : Jet.Dense.pack (grid021F.drop 27) 6251 57 1 2 0 = f12v27 :=
  Jet.Dense.suffix (start := 27) (count := 3) f12q30 f12p27

noncomputable def f12v24 : Nat := sevenBlock! grid021F 6251 57 1 2 24 3 f12v27

private theorem f12p24 : Jet.Dense.pack ((grid021F.drop 24).take 3) 6251 57 1 2 f12v27 = f12v24 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q24 : Jet.Dense.pack (grid021F.drop 24) 6251 57 1 2 0 = f12v24 :=
  Jet.Dense.suffix (start := 24) (count := 3) f12q27 f12p24

noncomputable def f12v21 : Nat := sevenBlock! grid021F 6251 57 1 2 21 3 f12v24

private theorem f12p21 : Jet.Dense.pack ((grid021F.drop 21).take 3) 6251 57 1 2 f12v24 = f12v21 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q21 : Jet.Dense.pack (grid021F.drop 21) 6251 57 1 2 0 = f12v21 :=
  Jet.Dense.suffix (start := 21) (count := 3) f12q24 f12p21

noncomputable def f12v18 : Nat := sevenBlock! grid021F 6251 57 1 2 18 3 f12v21

private theorem f12p18 : Jet.Dense.pack ((grid021F.drop 18).take 3) 6251 57 1 2 f12v21 = f12v18 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q18 : Jet.Dense.pack (grid021F.drop 18) 6251 57 1 2 0 = f12v18 :=
  Jet.Dense.suffix (start := 18) (count := 3) f12q21 f12p18

noncomputable def f12v15 : Nat := sevenBlock! grid021F 6251 57 1 2 15 3 f12v18

private theorem f12p15 : Jet.Dense.pack ((grid021F.drop 15).take 3) 6251 57 1 2 f12v18 = f12v15 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q15 : Jet.Dense.pack (grid021F.drop 15) 6251 57 1 2 0 = f12v15 :=
  Jet.Dense.suffix (start := 15) (count := 3) f12q18 f12p15

noncomputable def f12v12 : Nat := sevenBlock! grid021F 6251 57 1 2 12 3 f12v15

private theorem f12p12 : Jet.Dense.pack ((grid021F.drop 12).take 3) 6251 57 1 2 f12v15 = f12v12 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q12 : Jet.Dense.pack (grid021F.drop 12) 6251 57 1 2 0 = f12v12 :=
  Jet.Dense.suffix (start := 12) (count := 3) f12q15 f12p12

noncomputable def f12v9 : Nat := sevenBlock! grid021F 6251 57 1 2 9 3 f12v12

private theorem f12p9 : Jet.Dense.pack ((grid021F.drop 9).take 3) 6251 57 1 2 f12v12 = f12v9 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q9 : Jet.Dense.pack (grid021F.drop 9) 6251 57 1 2 0 = f12v9 :=
  Jet.Dense.suffix (start := 9) (count := 3) f12q12 f12p9

noncomputable def f12v6 : Nat := sevenBlock! grid021F 6251 57 1 2 6 3 f12v9

private theorem f12p6 : Jet.Dense.pack ((grid021F.drop 6).take 3) 6251 57 1 2 f12v9 = f12v6 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q6 : Jet.Dense.pack (grid021F.drop 6) 6251 57 1 2 0 = f12v6 :=
  Jet.Dense.suffix (start := 6) (count := 3) f12q9 f12p6

noncomputable def f12v3 : Nat := sevenBlock! grid021F 6251 57 1 2 3 3 f12v6

private theorem f12p3 : Jet.Dense.pack ((grid021F.drop 3).take 3) 6251 57 1 2 f12v6 = f12v3 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f12q3 : Jet.Dense.pack (grid021F.drop 3) 6251 57 1 2 0 = f12v3 :=
  Jet.Dense.suffix (start := 3) (count := 3) f12q6 f12p3

private theorem f12p0 : Jet.Dense.pack (grid021F.take 3) 6251 57 1 2 f12v3 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F12 : Jet.Dense.pack grid021F 6251 57 1 2 0 = 0 :=
  Jet.Dense.first (count := 3) f12q3 f12p0

end Erdos699.Seven
