module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F42P1

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f42v78 : Nat := sevenBlock! grid021F 6251 61 4 2 78 3 f42v81

private theorem f42p78 : Jet.Dense.pack ((grid021F.drop 78).take 3) 6251 61 4 2 f42v81 = f42v78 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q78 : Jet.Dense.pack (grid021F.drop 78) 6251 61 4 2 0 = f42v78 :=
  Jet.Dense.suffix (start := 78) (count := 3) f42q81 f42p78

noncomputable def f42v75 : Nat := sevenBlock! grid021F 6251 61 4 2 75 3 f42v78

private theorem f42p75 : Jet.Dense.pack ((grid021F.drop 75).take 3) 6251 61 4 2 f42v78 = f42v75 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q75 : Jet.Dense.pack (grid021F.drop 75) 6251 61 4 2 0 = f42v75 :=
  Jet.Dense.suffix (start := 75) (count := 3) f42q78 f42p75

noncomputable def f42v72 : Nat := sevenBlock! grid021F 6251 61 4 2 72 3 f42v75

private theorem f42p72 : Jet.Dense.pack ((grid021F.drop 72).take 3) 6251 61 4 2 f42v75 = f42v72 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q72 : Jet.Dense.pack (grid021F.drop 72) 6251 61 4 2 0 = f42v72 :=
  Jet.Dense.suffix (start := 72) (count := 3) f42q75 f42p72

noncomputable def f42v69 : Nat := sevenBlock! grid021F 6251 61 4 2 69 3 f42v72

private theorem f42p69 : Jet.Dense.pack ((grid021F.drop 69).take 3) 6251 61 4 2 f42v72 = f42v69 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q69 : Jet.Dense.pack (grid021F.drop 69) 6251 61 4 2 0 = f42v69 :=
  Jet.Dense.suffix (start := 69) (count := 3) f42q72 f42p69

noncomputable def f42v66 : Nat := sevenBlock! grid021F 6251 61 4 2 66 3 f42v69

private theorem f42p66 : Jet.Dense.pack ((grid021F.drop 66).take 3) 6251 61 4 2 f42v69 = f42v66 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q66 : Jet.Dense.pack (grid021F.drop 66) 6251 61 4 2 0 = f42v66 :=
  Jet.Dense.suffix (start := 66) (count := 3) f42q69 f42p66

noncomputable def f42v63 : Nat := sevenBlock! grid021F 6251 61 4 2 63 3 f42v66

private theorem f42p63 : Jet.Dense.pack ((grid021F.drop 63).take 3) 6251 61 4 2 f42v66 = f42v63 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q63 : Jet.Dense.pack (grid021F.drop 63) 6251 61 4 2 0 = f42v63 :=
  Jet.Dense.suffix (start := 63) (count := 3) f42q66 f42p63

noncomputable def f42v60 : Nat := sevenBlock! grid021F 6251 61 4 2 60 3 f42v63

private theorem f42p60 : Jet.Dense.pack ((grid021F.drop 60).take 3) 6251 61 4 2 f42v63 = f42v60 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q60 : Jet.Dense.pack (grid021F.drop 60) 6251 61 4 2 0 = f42v60 :=
  Jet.Dense.suffix (start := 60) (count := 3) f42q63 f42p60

noncomputable def f42v57 : Nat := sevenBlock! grid021F 6251 61 4 2 57 3 f42v60

private theorem f42p57 : Jet.Dense.pack ((grid021F.drop 57).take 3) 6251 61 4 2 f42v60 = f42v57 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q57 : Jet.Dense.pack (grid021F.drop 57) 6251 61 4 2 0 = f42v57 :=
  Jet.Dense.suffix (start := 57) (count := 3) f42q60 f42p57

noncomputable def f42v54 : Nat := sevenBlock! grid021F 6251 61 4 2 54 3 f42v57

private theorem f42p54 : Jet.Dense.pack ((grid021F.drop 54).take 3) 6251 61 4 2 f42v57 = f42v54 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q54 : Jet.Dense.pack (grid021F.drop 54) 6251 61 4 2 0 = f42v54 :=
  Jet.Dense.suffix (start := 54) (count := 3) f42q57 f42p54

noncomputable def f42v51 : Nat := sevenBlock! grid021F 6251 61 4 2 51 3 f42v54

private theorem f42p51 : Jet.Dense.pack ((grid021F.drop 51).take 3) 6251 61 4 2 f42v54 = f42v51 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q51 : Jet.Dense.pack (grid021F.drop 51) 6251 61 4 2 0 = f42v51 :=
  Jet.Dense.suffix (start := 51) (count := 3) f42q54 f42p51

noncomputable def f42v48 : Nat := sevenBlock! grid021F 6251 61 4 2 48 3 f42v51

private theorem f42p48 : Jet.Dense.pack ((grid021F.drop 48).take 3) 6251 61 4 2 f42v51 = f42v48 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q48 : Jet.Dense.pack (grid021F.drop 48) 6251 61 4 2 0 = f42v48 :=
  Jet.Dense.suffix (start := 48) (count := 3) f42q51 f42p48

noncomputable def f42v45 : Nat := sevenBlock! grid021F 6251 61 4 2 45 3 f42v48

private theorem f42p45 : Jet.Dense.pack ((grid021F.drop 45).take 3) 6251 61 4 2 f42v48 = f42v45 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q45 : Jet.Dense.pack (grid021F.drop 45) 6251 61 4 2 0 = f42v45 :=
  Jet.Dense.suffix (start := 45) (count := 3) f42q48 f42p45

noncomputable def f42v42 : Nat := sevenBlock! grid021F 6251 61 4 2 42 3 f42v45

private theorem f42p42 : Jet.Dense.pack ((grid021F.drop 42).take 3) 6251 61 4 2 f42v45 = f42v42 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q42 : Jet.Dense.pack (grid021F.drop 42) 6251 61 4 2 0 = f42v42 :=
  Jet.Dense.suffix (start := 42) (count := 3) f42q45 f42p42

noncomputable def f42v39 : Nat := sevenBlock! grid021F 6251 61 4 2 39 3 f42v42

private theorem f42p39 : Jet.Dense.pack ((grid021F.drop 39).take 3) 6251 61 4 2 f42v42 = f42v39 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q39 : Jet.Dense.pack (grid021F.drop 39) 6251 61 4 2 0 = f42v39 :=
  Jet.Dense.suffix (start := 39) (count := 3) f42q42 f42p39

noncomputable def f42v36 : Nat := sevenBlock! grid021F 6251 61 4 2 36 3 f42v39

private theorem f42p36 : Jet.Dense.pack ((grid021F.drop 36).take 3) 6251 61 4 2 f42v39 = f42v36 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q36 : Jet.Dense.pack (grid021F.drop 36) 6251 61 4 2 0 = f42v36 :=
  Jet.Dense.suffix (start := 36) (count := 3) f42q39 f42p36

noncomputable def f42v33 : Nat := sevenBlock! grid021F 6251 61 4 2 33 3 f42v36

private theorem f42p33 : Jet.Dense.pack ((grid021F.drop 33).take 3) 6251 61 4 2 f42v36 = f42v33 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q33 : Jet.Dense.pack (grid021F.drop 33) 6251 61 4 2 0 = f42v33 :=
  Jet.Dense.suffix (start := 33) (count := 3) f42q36 f42p33

noncomputable def f42v30 : Nat := sevenBlock! grid021F 6251 61 4 2 30 3 f42v33

private theorem f42p30 : Jet.Dense.pack ((grid021F.drop 30).take 3) 6251 61 4 2 f42v33 = f42v30 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q30 : Jet.Dense.pack (grid021F.drop 30) 6251 61 4 2 0 = f42v30 :=
  Jet.Dense.suffix (start := 30) (count := 3) f42q33 f42p30

noncomputable def f42v27 : Nat := sevenBlock! grid021F 6251 61 4 2 27 3 f42v30

private theorem f42p27 : Jet.Dense.pack ((grid021F.drop 27).take 3) 6251 61 4 2 f42v30 = f42v27 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q27 : Jet.Dense.pack (grid021F.drop 27) 6251 61 4 2 0 = f42v27 :=
  Jet.Dense.suffix (start := 27) (count := 3) f42q30 f42p27

noncomputable def f42v24 : Nat := sevenBlock! grid021F 6251 61 4 2 24 3 f42v27

private theorem f42p24 : Jet.Dense.pack ((grid021F.drop 24).take 3) 6251 61 4 2 f42v27 = f42v24 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q24 : Jet.Dense.pack (grid021F.drop 24) 6251 61 4 2 0 = f42v24 :=
  Jet.Dense.suffix (start := 24) (count := 3) f42q27 f42p24

noncomputable def f42v21 : Nat := sevenBlock! grid021F 6251 61 4 2 21 3 f42v24

private theorem f42p21 : Jet.Dense.pack ((grid021F.drop 21).take 3) 6251 61 4 2 f42v24 = f42v21 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q21 : Jet.Dense.pack (grid021F.drop 21) 6251 61 4 2 0 = f42v21 :=
  Jet.Dense.suffix (start := 21) (count := 3) f42q24 f42p21

noncomputable def f42v18 : Nat := sevenBlock! grid021F 6251 61 4 2 18 3 f42v21

private theorem f42p18 : Jet.Dense.pack ((grid021F.drop 18).take 3) 6251 61 4 2 f42v21 = f42v18 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q18 : Jet.Dense.pack (grid021F.drop 18) 6251 61 4 2 0 = f42v18 :=
  Jet.Dense.suffix (start := 18) (count := 3) f42q21 f42p18

noncomputable def f42v15 : Nat := sevenBlock! grid021F 6251 61 4 2 15 3 f42v18

private theorem f42p15 : Jet.Dense.pack ((grid021F.drop 15).take 3) 6251 61 4 2 f42v18 = f42v15 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q15 : Jet.Dense.pack (grid021F.drop 15) 6251 61 4 2 0 = f42v15 :=
  Jet.Dense.suffix (start := 15) (count := 3) f42q18 f42p15

noncomputable def f42v12 : Nat := sevenBlock! grid021F 6251 61 4 2 12 3 f42v15

private theorem f42p12 : Jet.Dense.pack ((grid021F.drop 12).take 3) 6251 61 4 2 f42v15 = f42v12 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q12 : Jet.Dense.pack (grid021F.drop 12) 6251 61 4 2 0 = f42v12 :=
  Jet.Dense.suffix (start := 12) (count := 3) f42q15 f42p12

noncomputable def f42v9 : Nat := sevenBlock! grid021F 6251 61 4 2 9 3 f42v12

private theorem f42p9 : Jet.Dense.pack ((grid021F.drop 9).take 3) 6251 61 4 2 f42v12 = f42v9 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q9 : Jet.Dense.pack (grid021F.drop 9) 6251 61 4 2 0 = f42v9 :=
  Jet.Dense.suffix (start := 9) (count := 3) f42q12 f42p9

noncomputable def f42v6 : Nat := sevenBlock! grid021F 6251 61 4 2 6 3 f42v9

private theorem f42p6 : Jet.Dense.pack ((grid021F.drop 6).take 3) 6251 61 4 2 f42v9 = f42v6 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q6 : Jet.Dense.pack (grid021F.drop 6) 6251 61 4 2 0 = f42v6 :=
  Jet.Dense.suffix (start := 6) (count := 3) f42q9 f42p6

noncomputable def f42v3 : Nat := sevenBlock! grid021F 6251 61 4 2 3 3 f42v6

private theorem f42p3 : Jet.Dense.pack ((grid021F.drop 3).take 3) 6251 61 4 2 f42v6 = f42v3 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f42q3 : Jet.Dense.pack (grid021F.drop 3) 6251 61 4 2 0 = f42v3 :=
  Jet.Dense.suffix (start := 3) (count := 3) f42q6 f42p3

private theorem f42p0 : Jet.Dense.pack (grid021F.take 3) 6251 61 4 2 f42v3 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F42 : Jet.Dense.pack grid021F 6251 61 4 2 0 = 0 :=
  Jet.Dense.first (count := 3) f42q3 f42p0

end Erdos699.Seven
