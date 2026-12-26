module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F30P1

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f30v78 : Nat := sevenBlock! grid021F 6251 64 3 0 78 3 f30v81

private theorem f30p78 : Jet.Dense.pack ((grid021F.drop 78).take 3) 6251 64 3 0 f30v81 = f30v78 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q78 : Jet.Dense.pack (grid021F.drop 78) 6251 64 3 0 0 = f30v78 :=
  Jet.Dense.suffix (start := 78) (count := 3) f30q81 f30p78

noncomputable def f30v75 : Nat := sevenBlock! grid021F 6251 64 3 0 75 3 f30v78

private theorem f30p75 : Jet.Dense.pack ((grid021F.drop 75).take 3) 6251 64 3 0 f30v78 = f30v75 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q75 : Jet.Dense.pack (grid021F.drop 75) 6251 64 3 0 0 = f30v75 :=
  Jet.Dense.suffix (start := 75) (count := 3) f30q78 f30p75

noncomputable def f30v72 : Nat := sevenBlock! grid021F 6251 64 3 0 72 3 f30v75

private theorem f30p72 : Jet.Dense.pack ((grid021F.drop 72).take 3) 6251 64 3 0 f30v75 = f30v72 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q72 : Jet.Dense.pack (grid021F.drop 72) 6251 64 3 0 0 = f30v72 :=
  Jet.Dense.suffix (start := 72) (count := 3) f30q75 f30p72

noncomputable def f30v69 : Nat := sevenBlock! grid021F 6251 64 3 0 69 3 f30v72

private theorem f30p69 : Jet.Dense.pack ((grid021F.drop 69).take 3) 6251 64 3 0 f30v72 = f30v69 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q69 : Jet.Dense.pack (grid021F.drop 69) 6251 64 3 0 0 = f30v69 :=
  Jet.Dense.suffix (start := 69) (count := 3) f30q72 f30p69

noncomputable def f30v66 : Nat := sevenBlock! grid021F 6251 64 3 0 66 3 f30v69

private theorem f30p66 : Jet.Dense.pack ((grid021F.drop 66).take 3) 6251 64 3 0 f30v69 = f30v66 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q66 : Jet.Dense.pack (grid021F.drop 66) 6251 64 3 0 0 = f30v66 :=
  Jet.Dense.suffix (start := 66) (count := 3) f30q69 f30p66

noncomputable def f30v63 : Nat := sevenBlock! grid021F 6251 64 3 0 63 3 f30v66

private theorem f30p63 : Jet.Dense.pack ((grid021F.drop 63).take 3) 6251 64 3 0 f30v66 = f30v63 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q63 : Jet.Dense.pack (grid021F.drop 63) 6251 64 3 0 0 = f30v63 :=
  Jet.Dense.suffix (start := 63) (count := 3) f30q66 f30p63

noncomputable def f30v60 : Nat := sevenBlock! grid021F 6251 64 3 0 60 3 f30v63

private theorem f30p60 : Jet.Dense.pack ((grid021F.drop 60).take 3) 6251 64 3 0 f30v63 = f30v60 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q60 : Jet.Dense.pack (grid021F.drop 60) 6251 64 3 0 0 = f30v60 :=
  Jet.Dense.suffix (start := 60) (count := 3) f30q63 f30p60

noncomputable def f30v57 : Nat := sevenBlock! grid021F 6251 64 3 0 57 3 f30v60

private theorem f30p57 : Jet.Dense.pack ((grid021F.drop 57).take 3) 6251 64 3 0 f30v60 = f30v57 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q57 : Jet.Dense.pack (grid021F.drop 57) 6251 64 3 0 0 = f30v57 :=
  Jet.Dense.suffix (start := 57) (count := 3) f30q60 f30p57

noncomputable def f30v54 : Nat := sevenBlock! grid021F 6251 64 3 0 54 3 f30v57

private theorem f30p54 : Jet.Dense.pack ((grid021F.drop 54).take 3) 6251 64 3 0 f30v57 = f30v54 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q54 : Jet.Dense.pack (grid021F.drop 54) 6251 64 3 0 0 = f30v54 :=
  Jet.Dense.suffix (start := 54) (count := 3) f30q57 f30p54

noncomputable def f30v51 : Nat := sevenBlock! grid021F 6251 64 3 0 51 3 f30v54

private theorem f30p51 : Jet.Dense.pack ((grid021F.drop 51).take 3) 6251 64 3 0 f30v54 = f30v51 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q51 : Jet.Dense.pack (grid021F.drop 51) 6251 64 3 0 0 = f30v51 :=
  Jet.Dense.suffix (start := 51) (count := 3) f30q54 f30p51

noncomputable def f30v48 : Nat := sevenBlock! grid021F 6251 64 3 0 48 3 f30v51

private theorem f30p48 : Jet.Dense.pack ((grid021F.drop 48).take 3) 6251 64 3 0 f30v51 = f30v48 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q48 : Jet.Dense.pack (grid021F.drop 48) 6251 64 3 0 0 = f30v48 :=
  Jet.Dense.suffix (start := 48) (count := 3) f30q51 f30p48

noncomputable def f30v45 : Nat := sevenBlock! grid021F 6251 64 3 0 45 3 f30v48

private theorem f30p45 : Jet.Dense.pack ((grid021F.drop 45).take 3) 6251 64 3 0 f30v48 = f30v45 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q45 : Jet.Dense.pack (grid021F.drop 45) 6251 64 3 0 0 = f30v45 :=
  Jet.Dense.suffix (start := 45) (count := 3) f30q48 f30p45

noncomputable def f30v42 : Nat := sevenBlock! grid021F 6251 64 3 0 42 3 f30v45

private theorem f30p42 : Jet.Dense.pack ((grid021F.drop 42).take 3) 6251 64 3 0 f30v45 = f30v42 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q42 : Jet.Dense.pack (grid021F.drop 42) 6251 64 3 0 0 = f30v42 :=
  Jet.Dense.suffix (start := 42) (count := 3) f30q45 f30p42

noncomputable def f30v39 : Nat := sevenBlock! grid021F 6251 64 3 0 39 3 f30v42

private theorem f30p39 : Jet.Dense.pack ((grid021F.drop 39).take 3) 6251 64 3 0 f30v42 = f30v39 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q39 : Jet.Dense.pack (grid021F.drop 39) 6251 64 3 0 0 = f30v39 :=
  Jet.Dense.suffix (start := 39) (count := 3) f30q42 f30p39

noncomputable def f30v36 : Nat := sevenBlock! grid021F 6251 64 3 0 36 3 f30v39

private theorem f30p36 : Jet.Dense.pack ((grid021F.drop 36).take 3) 6251 64 3 0 f30v39 = f30v36 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q36 : Jet.Dense.pack (grid021F.drop 36) 6251 64 3 0 0 = f30v36 :=
  Jet.Dense.suffix (start := 36) (count := 3) f30q39 f30p36

noncomputable def f30v33 : Nat := sevenBlock! grid021F 6251 64 3 0 33 3 f30v36

private theorem f30p33 : Jet.Dense.pack ((grid021F.drop 33).take 3) 6251 64 3 0 f30v36 = f30v33 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q33 : Jet.Dense.pack (grid021F.drop 33) 6251 64 3 0 0 = f30v33 :=
  Jet.Dense.suffix (start := 33) (count := 3) f30q36 f30p33

noncomputable def f30v30 : Nat := sevenBlock! grid021F 6251 64 3 0 30 3 f30v33

private theorem f30p30 : Jet.Dense.pack ((grid021F.drop 30).take 3) 6251 64 3 0 f30v33 = f30v30 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q30 : Jet.Dense.pack (grid021F.drop 30) 6251 64 3 0 0 = f30v30 :=
  Jet.Dense.suffix (start := 30) (count := 3) f30q33 f30p30

noncomputable def f30v27 : Nat := sevenBlock! grid021F 6251 64 3 0 27 3 f30v30

private theorem f30p27 : Jet.Dense.pack ((grid021F.drop 27).take 3) 6251 64 3 0 f30v30 = f30v27 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q27 : Jet.Dense.pack (grid021F.drop 27) 6251 64 3 0 0 = f30v27 :=
  Jet.Dense.suffix (start := 27) (count := 3) f30q30 f30p27

noncomputable def f30v24 : Nat := sevenBlock! grid021F 6251 64 3 0 24 3 f30v27

private theorem f30p24 : Jet.Dense.pack ((grid021F.drop 24).take 3) 6251 64 3 0 f30v27 = f30v24 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q24 : Jet.Dense.pack (grid021F.drop 24) 6251 64 3 0 0 = f30v24 :=
  Jet.Dense.suffix (start := 24) (count := 3) f30q27 f30p24

noncomputable def f30v21 : Nat := sevenBlock! grid021F 6251 64 3 0 21 3 f30v24

private theorem f30p21 : Jet.Dense.pack ((grid021F.drop 21).take 3) 6251 64 3 0 f30v24 = f30v21 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q21 : Jet.Dense.pack (grid021F.drop 21) 6251 64 3 0 0 = f30v21 :=
  Jet.Dense.suffix (start := 21) (count := 3) f30q24 f30p21

noncomputable def f30v18 : Nat := sevenBlock! grid021F 6251 64 3 0 18 3 f30v21

private theorem f30p18 : Jet.Dense.pack ((grid021F.drop 18).take 3) 6251 64 3 0 f30v21 = f30v18 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q18 : Jet.Dense.pack (grid021F.drop 18) 6251 64 3 0 0 = f30v18 :=
  Jet.Dense.suffix (start := 18) (count := 3) f30q21 f30p18

noncomputable def f30v15 : Nat := sevenBlock! grid021F 6251 64 3 0 15 3 f30v18

private theorem f30p15 : Jet.Dense.pack ((grid021F.drop 15).take 3) 6251 64 3 0 f30v18 = f30v15 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q15 : Jet.Dense.pack (grid021F.drop 15) 6251 64 3 0 0 = f30v15 :=
  Jet.Dense.suffix (start := 15) (count := 3) f30q18 f30p15

noncomputable def f30v12 : Nat := sevenBlock! grid021F 6251 64 3 0 12 3 f30v15

private theorem f30p12 : Jet.Dense.pack ((grid021F.drop 12).take 3) 6251 64 3 0 f30v15 = f30v12 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q12 : Jet.Dense.pack (grid021F.drop 12) 6251 64 3 0 0 = f30v12 :=
  Jet.Dense.suffix (start := 12) (count := 3) f30q15 f30p12

noncomputable def f30v9 : Nat := sevenBlock! grid021F 6251 64 3 0 9 3 f30v12

private theorem f30p9 : Jet.Dense.pack ((grid021F.drop 9).take 3) 6251 64 3 0 f30v12 = f30v9 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q9 : Jet.Dense.pack (grid021F.drop 9) 6251 64 3 0 0 = f30v9 :=
  Jet.Dense.suffix (start := 9) (count := 3) f30q12 f30p9

noncomputable def f30v6 : Nat := sevenBlock! grid021F 6251 64 3 0 6 3 f30v9

private theorem f30p6 : Jet.Dense.pack ((grid021F.drop 6).take 3) 6251 64 3 0 f30v9 = f30v6 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q6 : Jet.Dense.pack (grid021F.drop 6) 6251 64 3 0 0 = f30v6 :=
  Jet.Dense.suffix (start := 6) (count := 3) f30q9 f30p6

noncomputable def f30v3 : Nat := sevenBlock! grid021F 6251 64 3 0 3 3 f30v6

private theorem f30p3 : Jet.Dense.pack ((grid021F.drop 3).take 3) 6251 64 3 0 f30v6 = f30v3 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f30q3 : Jet.Dense.pack (grid021F.drop 3) 6251 64 3 0 0 = f30v3 :=
  Jet.Dense.suffix (start := 3) (count := 3) f30q6 f30p3

private theorem f30p0 : Jet.Dense.pack (grid021F.take 3) 6251 64 3 0 f30v3 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F30 : Jet.Dense.pack grid021F 6251 64 3 0 0 = 0 :=
  Jet.Dense.first (count := 3) f30q3 f30p0

end Erdos699.Seven
