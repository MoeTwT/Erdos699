module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F23P1

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f23v78 : Nat := sevenBlock! grid021F 6251 56 2 3 78 3 f23v81

private theorem f23p78 : Jet.Dense.pack ((grid021F.drop 78).take 3) 6251 56 2 3 f23v81 = f23v78 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q78 : Jet.Dense.pack (grid021F.drop 78) 6251 56 2 3 0 = f23v78 :=
  Jet.Dense.suffix (start := 78) (count := 3) f23q81 f23p78

noncomputable def f23v75 : Nat := sevenBlock! grid021F 6251 56 2 3 75 3 f23v78

private theorem f23p75 : Jet.Dense.pack ((grid021F.drop 75).take 3) 6251 56 2 3 f23v78 = f23v75 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q75 : Jet.Dense.pack (grid021F.drop 75) 6251 56 2 3 0 = f23v75 :=
  Jet.Dense.suffix (start := 75) (count := 3) f23q78 f23p75

noncomputable def f23v72 : Nat := sevenBlock! grid021F 6251 56 2 3 72 3 f23v75

private theorem f23p72 : Jet.Dense.pack ((grid021F.drop 72).take 3) 6251 56 2 3 f23v75 = f23v72 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q72 : Jet.Dense.pack (grid021F.drop 72) 6251 56 2 3 0 = f23v72 :=
  Jet.Dense.suffix (start := 72) (count := 3) f23q75 f23p72

noncomputable def f23v69 : Nat := sevenBlock! grid021F 6251 56 2 3 69 3 f23v72

private theorem f23p69 : Jet.Dense.pack ((grid021F.drop 69).take 3) 6251 56 2 3 f23v72 = f23v69 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q69 : Jet.Dense.pack (grid021F.drop 69) 6251 56 2 3 0 = f23v69 :=
  Jet.Dense.suffix (start := 69) (count := 3) f23q72 f23p69

noncomputable def f23v66 : Nat := sevenBlock! grid021F 6251 56 2 3 66 3 f23v69

private theorem f23p66 : Jet.Dense.pack ((grid021F.drop 66).take 3) 6251 56 2 3 f23v69 = f23v66 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q66 : Jet.Dense.pack (grid021F.drop 66) 6251 56 2 3 0 = f23v66 :=
  Jet.Dense.suffix (start := 66) (count := 3) f23q69 f23p66

noncomputable def f23v63 : Nat := sevenBlock! grid021F 6251 56 2 3 63 3 f23v66

private theorem f23p63 : Jet.Dense.pack ((grid021F.drop 63).take 3) 6251 56 2 3 f23v66 = f23v63 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q63 : Jet.Dense.pack (grid021F.drop 63) 6251 56 2 3 0 = f23v63 :=
  Jet.Dense.suffix (start := 63) (count := 3) f23q66 f23p63

noncomputable def f23v60 : Nat := sevenBlock! grid021F 6251 56 2 3 60 3 f23v63

private theorem f23p60 : Jet.Dense.pack ((grid021F.drop 60).take 3) 6251 56 2 3 f23v63 = f23v60 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q60 : Jet.Dense.pack (grid021F.drop 60) 6251 56 2 3 0 = f23v60 :=
  Jet.Dense.suffix (start := 60) (count := 3) f23q63 f23p60

noncomputable def f23v57 : Nat := sevenBlock! grid021F 6251 56 2 3 57 3 f23v60

private theorem f23p57 : Jet.Dense.pack ((grid021F.drop 57).take 3) 6251 56 2 3 f23v60 = f23v57 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q57 : Jet.Dense.pack (grid021F.drop 57) 6251 56 2 3 0 = f23v57 :=
  Jet.Dense.suffix (start := 57) (count := 3) f23q60 f23p57

noncomputable def f23v54 : Nat := sevenBlock! grid021F 6251 56 2 3 54 3 f23v57

private theorem f23p54 : Jet.Dense.pack ((grid021F.drop 54).take 3) 6251 56 2 3 f23v57 = f23v54 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q54 : Jet.Dense.pack (grid021F.drop 54) 6251 56 2 3 0 = f23v54 :=
  Jet.Dense.suffix (start := 54) (count := 3) f23q57 f23p54

noncomputable def f23v51 : Nat := sevenBlock! grid021F 6251 56 2 3 51 3 f23v54

private theorem f23p51 : Jet.Dense.pack ((grid021F.drop 51).take 3) 6251 56 2 3 f23v54 = f23v51 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q51 : Jet.Dense.pack (grid021F.drop 51) 6251 56 2 3 0 = f23v51 :=
  Jet.Dense.suffix (start := 51) (count := 3) f23q54 f23p51

noncomputable def f23v48 : Nat := sevenBlock! grid021F 6251 56 2 3 48 3 f23v51

private theorem f23p48 : Jet.Dense.pack ((grid021F.drop 48).take 3) 6251 56 2 3 f23v51 = f23v48 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q48 : Jet.Dense.pack (grid021F.drop 48) 6251 56 2 3 0 = f23v48 :=
  Jet.Dense.suffix (start := 48) (count := 3) f23q51 f23p48

noncomputable def f23v45 : Nat := sevenBlock! grid021F 6251 56 2 3 45 3 f23v48

private theorem f23p45 : Jet.Dense.pack ((grid021F.drop 45).take 3) 6251 56 2 3 f23v48 = f23v45 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q45 : Jet.Dense.pack (grid021F.drop 45) 6251 56 2 3 0 = f23v45 :=
  Jet.Dense.suffix (start := 45) (count := 3) f23q48 f23p45

noncomputable def f23v42 : Nat := sevenBlock! grid021F 6251 56 2 3 42 3 f23v45

private theorem f23p42 : Jet.Dense.pack ((grid021F.drop 42).take 3) 6251 56 2 3 f23v45 = f23v42 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q42 : Jet.Dense.pack (grid021F.drop 42) 6251 56 2 3 0 = f23v42 :=
  Jet.Dense.suffix (start := 42) (count := 3) f23q45 f23p42

noncomputable def f23v39 : Nat := sevenBlock! grid021F 6251 56 2 3 39 3 f23v42

private theorem f23p39 : Jet.Dense.pack ((grid021F.drop 39).take 3) 6251 56 2 3 f23v42 = f23v39 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q39 : Jet.Dense.pack (grid021F.drop 39) 6251 56 2 3 0 = f23v39 :=
  Jet.Dense.suffix (start := 39) (count := 3) f23q42 f23p39

noncomputable def f23v36 : Nat := sevenBlock! grid021F 6251 56 2 3 36 3 f23v39

private theorem f23p36 : Jet.Dense.pack ((grid021F.drop 36).take 3) 6251 56 2 3 f23v39 = f23v36 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q36 : Jet.Dense.pack (grid021F.drop 36) 6251 56 2 3 0 = f23v36 :=
  Jet.Dense.suffix (start := 36) (count := 3) f23q39 f23p36

noncomputable def f23v33 : Nat := sevenBlock! grid021F 6251 56 2 3 33 3 f23v36

private theorem f23p33 : Jet.Dense.pack ((grid021F.drop 33).take 3) 6251 56 2 3 f23v36 = f23v33 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q33 : Jet.Dense.pack (grid021F.drop 33) 6251 56 2 3 0 = f23v33 :=
  Jet.Dense.suffix (start := 33) (count := 3) f23q36 f23p33

noncomputable def f23v30 : Nat := sevenBlock! grid021F 6251 56 2 3 30 3 f23v33

private theorem f23p30 : Jet.Dense.pack ((grid021F.drop 30).take 3) 6251 56 2 3 f23v33 = f23v30 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q30 : Jet.Dense.pack (grid021F.drop 30) 6251 56 2 3 0 = f23v30 :=
  Jet.Dense.suffix (start := 30) (count := 3) f23q33 f23p30

noncomputable def f23v27 : Nat := sevenBlock! grid021F 6251 56 2 3 27 3 f23v30

private theorem f23p27 : Jet.Dense.pack ((grid021F.drop 27).take 3) 6251 56 2 3 f23v30 = f23v27 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q27 : Jet.Dense.pack (grid021F.drop 27) 6251 56 2 3 0 = f23v27 :=
  Jet.Dense.suffix (start := 27) (count := 3) f23q30 f23p27

noncomputable def f23v24 : Nat := sevenBlock! grid021F 6251 56 2 3 24 3 f23v27

private theorem f23p24 : Jet.Dense.pack ((grid021F.drop 24).take 3) 6251 56 2 3 f23v27 = f23v24 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q24 : Jet.Dense.pack (grid021F.drop 24) 6251 56 2 3 0 = f23v24 :=
  Jet.Dense.suffix (start := 24) (count := 3) f23q27 f23p24

noncomputable def f23v21 : Nat := sevenBlock! grid021F 6251 56 2 3 21 3 f23v24

private theorem f23p21 : Jet.Dense.pack ((grid021F.drop 21).take 3) 6251 56 2 3 f23v24 = f23v21 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q21 : Jet.Dense.pack (grid021F.drop 21) 6251 56 2 3 0 = f23v21 :=
  Jet.Dense.suffix (start := 21) (count := 3) f23q24 f23p21

noncomputable def f23v18 : Nat := sevenBlock! grid021F 6251 56 2 3 18 3 f23v21

private theorem f23p18 : Jet.Dense.pack ((grid021F.drop 18).take 3) 6251 56 2 3 f23v21 = f23v18 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q18 : Jet.Dense.pack (grid021F.drop 18) 6251 56 2 3 0 = f23v18 :=
  Jet.Dense.suffix (start := 18) (count := 3) f23q21 f23p18

noncomputable def f23v15 : Nat := sevenBlock! grid021F 6251 56 2 3 15 3 f23v18

private theorem f23p15 : Jet.Dense.pack ((grid021F.drop 15).take 3) 6251 56 2 3 f23v18 = f23v15 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q15 : Jet.Dense.pack (grid021F.drop 15) 6251 56 2 3 0 = f23v15 :=
  Jet.Dense.suffix (start := 15) (count := 3) f23q18 f23p15

noncomputable def f23v12 : Nat := sevenBlock! grid021F 6251 56 2 3 12 3 f23v15

private theorem f23p12 : Jet.Dense.pack ((grid021F.drop 12).take 3) 6251 56 2 3 f23v15 = f23v12 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q12 : Jet.Dense.pack (grid021F.drop 12) 6251 56 2 3 0 = f23v12 :=
  Jet.Dense.suffix (start := 12) (count := 3) f23q15 f23p12

noncomputable def f23v9 : Nat := sevenBlock! grid021F 6251 56 2 3 9 3 f23v12

private theorem f23p9 : Jet.Dense.pack ((grid021F.drop 9).take 3) 6251 56 2 3 f23v12 = f23v9 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q9 : Jet.Dense.pack (grid021F.drop 9) 6251 56 2 3 0 = f23v9 :=
  Jet.Dense.suffix (start := 9) (count := 3) f23q12 f23p9

noncomputable def f23v6 : Nat := sevenBlock! grid021F 6251 56 2 3 6 3 f23v9

private theorem f23p6 : Jet.Dense.pack ((grid021F.drop 6).take 3) 6251 56 2 3 f23v9 = f23v6 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q6 : Jet.Dense.pack (grid021F.drop 6) 6251 56 2 3 0 = f23v6 :=
  Jet.Dense.suffix (start := 6) (count := 3) f23q9 f23p6

noncomputable def f23v3 : Nat := sevenBlock! grid021F 6251 56 2 3 3 3 f23v6

private theorem f23p3 : Jet.Dense.pack ((grid021F.drop 3).take 3) 6251 56 2 3 f23v6 = f23v3 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f23q3 : Jet.Dense.pack (grid021F.drop 3) 6251 56 2 3 0 = f23v3 :=
  Jet.Dense.suffix (start := 3) (count := 3) f23q6 f23p3

private theorem f23p0 : Jet.Dense.pack (grid021F.take 3) 6251 56 2 3 f23v3 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F23 : Jet.Dense.pack grid021F 6251 56 2 3 0 = 0 :=
  Jet.Dense.first (count := 3) f23q3 f23p0

end Erdos699.Seven
