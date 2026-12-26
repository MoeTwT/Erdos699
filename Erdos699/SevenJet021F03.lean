module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F03P1

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f03v78 : Nat := sevenBlock! grid021F 6251 64 0 3 78 3 f03v81

private theorem f03p78 : Jet.Dense.pack ((grid021F.drop 78).take 3) 6251 64 0 3 f03v81 = f03v78 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q78 : Jet.Dense.pack (grid021F.drop 78) 6251 64 0 3 0 = f03v78 :=
  Jet.Dense.suffix (start := 78) (count := 3) f03q81 f03p78

noncomputable def f03v75 : Nat := sevenBlock! grid021F 6251 64 0 3 75 3 f03v78

private theorem f03p75 : Jet.Dense.pack ((grid021F.drop 75).take 3) 6251 64 0 3 f03v78 = f03v75 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q75 : Jet.Dense.pack (grid021F.drop 75) 6251 64 0 3 0 = f03v75 :=
  Jet.Dense.suffix (start := 75) (count := 3) f03q78 f03p75

noncomputable def f03v72 : Nat := sevenBlock! grid021F 6251 64 0 3 72 3 f03v75

private theorem f03p72 : Jet.Dense.pack ((grid021F.drop 72).take 3) 6251 64 0 3 f03v75 = f03v72 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q72 : Jet.Dense.pack (grid021F.drop 72) 6251 64 0 3 0 = f03v72 :=
  Jet.Dense.suffix (start := 72) (count := 3) f03q75 f03p72

noncomputable def f03v69 : Nat := sevenBlock! grid021F 6251 64 0 3 69 3 f03v72

private theorem f03p69 : Jet.Dense.pack ((grid021F.drop 69).take 3) 6251 64 0 3 f03v72 = f03v69 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q69 : Jet.Dense.pack (grid021F.drop 69) 6251 64 0 3 0 = f03v69 :=
  Jet.Dense.suffix (start := 69) (count := 3) f03q72 f03p69

noncomputable def f03v66 : Nat := sevenBlock! grid021F 6251 64 0 3 66 3 f03v69

private theorem f03p66 : Jet.Dense.pack ((grid021F.drop 66).take 3) 6251 64 0 3 f03v69 = f03v66 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q66 : Jet.Dense.pack (grid021F.drop 66) 6251 64 0 3 0 = f03v66 :=
  Jet.Dense.suffix (start := 66) (count := 3) f03q69 f03p66

noncomputable def f03v63 : Nat := sevenBlock! grid021F 6251 64 0 3 63 3 f03v66

private theorem f03p63 : Jet.Dense.pack ((grid021F.drop 63).take 3) 6251 64 0 3 f03v66 = f03v63 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q63 : Jet.Dense.pack (grid021F.drop 63) 6251 64 0 3 0 = f03v63 :=
  Jet.Dense.suffix (start := 63) (count := 3) f03q66 f03p63

noncomputable def f03v60 : Nat := sevenBlock! grid021F 6251 64 0 3 60 3 f03v63

private theorem f03p60 : Jet.Dense.pack ((grid021F.drop 60).take 3) 6251 64 0 3 f03v63 = f03v60 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q60 : Jet.Dense.pack (grid021F.drop 60) 6251 64 0 3 0 = f03v60 :=
  Jet.Dense.suffix (start := 60) (count := 3) f03q63 f03p60

noncomputable def f03v57 : Nat := sevenBlock! grid021F 6251 64 0 3 57 3 f03v60

private theorem f03p57 : Jet.Dense.pack ((grid021F.drop 57).take 3) 6251 64 0 3 f03v60 = f03v57 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q57 : Jet.Dense.pack (grid021F.drop 57) 6251 64 0 3 0 = f03v57 :=
  Jet.Dense.suffix (start := 57) (count := 3) f03q60 f03p57

noncomputable def f03v54 : Nat := sevenBlock! grid021F 6251 64 0 3 54 3 f03v57

private theorem f03p54 : Jet.Dense.pack ((grid021F.drop 54).take 3) 6251 64 0 3 f03v57 = f03v54 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q54 : Jet.Dense.pack (grid021F.drop 54) 6251 64 0 3 0 = f03v54 :=
  Jet.Dense.suffix (start := 54) (count := 3) f03q57 f03p54

noncomputable def f03v51 : Nat := sevenBlock! grid021F 6251 64 0 3 51 3 f03v54

private theorem f03p51 : Jet.Dense.pack ((grid021F.drop 51).take 3) 6251 64 0 3 f03v54 = f03v51 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q51 : Jet.Dense.pack (grid021F.drop 51) 6251 64 0 3 0 = f03v51 :=
  Jet.Dense.suffix (start := 51) (count := 3) f03q54 f03p51

noncomputable def f03v48 : Nat := sevenBlock! grid021F 6251 64 0 3 48 3 f03v51

private theorem f03p48 : Jet.Dense.pack ((grid021F.drop 48).take 3) 6251 64 0 3 f03v51 = f03v48 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q48 : Jet.Dense.pack (grid021F.drop 48) 6251 64 0 3 0 = f03v48 :=
  Jet.Dense.suffix (start := 48) (count := 3) f03q51 f03p48

noncomputable def f03v45 : Nat := sevenBlock! grid021F 6251 64 0 3 45 3 f03v48

private theorem f03p45 : Jet.Dense.pack ((grid021F.drop 45).take 3) 6251 64 0 3 f03v48 = f03v45 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q45 : Jet.Dense.pack (grid021F.drop 45) 6251 64 0 3 0 = f03v45 :=
  Jet.Dense.suffix (start := 45) (count := 3) f03q48 f03p45

noncomputable def f03v42 : Nat := sevenBlock! grid021F 6251 64 0 3 42 3 f03v45

private theorem f03p42 : Jet.Dense.pack ((grid021F.drop 42).take 3) 6251 64 0 3 f03v45 = f03v42 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q42 : Jet.Dense.pack (grid021F.drop 42) 6251 64 0 3 0 = f03v42 :=
  Jet.Dense.suffix (start := 42) (count := 3) f03q45 f03p42

noncomputable def f03v39 : Nat := sevenBlock! grid021F 6251 64 0 3 39 3 f03v42

private theorem f03p39 : Jet.Dense.pack ((grid021F.drop 39).take 3) 6251 64 0 3 f03v42 = f03v39 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q39 : Jet.Dense.pack (grid021F.drop 39) 6251 64 0 3 0 = f03v39 :=
  Jet.Dense.suffix (start := 39) (count := 3) f03q42 f03p39

noncomputable def f03v36 : Nat := sevenBlock! grid021F 6251 64 0 3 36 3 f03v39

private theorem f03p36 : Jet.Dense.pack ((grid021F.drop 36).take 3) 6251 64 0 3 f03v39 = f03v36 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q36 : Jet.Dense.pack (grid021F.drop 36) 6251 64 0 3 0 = f03v36 :=
  Jet.Dense.suffix (start := 36) (count := 3) f03q39 f03p36

noncomputable def f03v33 : Nat := sevenBlock! grid021F 6251 64 0 3 33 3 f03v36

private theorem f03p33 : Jet.Dense.pack ((grid021F.drop 33).take 3) 6251 64 0 3 f03v36 = f03v33 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q33 : Jet.Dense.pack (grid021F.drop 33) 6251 64 0 3 0 = f03v33 :=
  Jet.Dense.suffix (start := 33) (count := 3) f03q36 f03p33

noncomputable def f03v30 : Nat := sevenBlock! grid021F 6251 64 0 3 30 3 f03v33

private theorem f03p30 : Jet.Dense.pack ((grid021F.drop 30).take 3) 6251 64 0 3 f03v33 = f03v30 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q30 : Jet.Dense.pack (grid021F.drop 30) 6251 64 0 3 0 = f03v30 :=
  Jet.Dense.suffix (start := 30) (count := 3) f03q33 f03p30

noncomputable def f03v27 : Nat := sevenBlock! grid021F 6251 64 0 3 27 3 f03v30

private theorem f03p27 : Jet.Dense.pack ((grid021F.drop 27).take 3) 6251 64 0 3 f03v30 = f03v27 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q27 : Jet.Dense.pack (grid021F.drop 27) 6251 64 0 3 0 = f03v27 :=
  Jet.Dense.suffix (start := 27) (count := 3) f03q30 f03p27

noncomputable def f03v24 : Nat := sevenBlock! grid021F 6251 64 0 3 24 3 f03v27

private theorem f03p24 : Jet.Dense.pack ((grid021F.drop 24).take 3) 6251 64 0 3 f03v27 = f03v24 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q24 : Jet.Dense.pack (grid021F.drop 24) 6251 64 0 3 0 = f03v24 :=
  Jet.Dense.suffix (start := 24) (count := 3) f03q27 f03p24

noncomputable def f03v21 : Nat := sevenBlock! grid021F 6251 64 0 3 21 3 f03v24

private theorem f03p21 : Jet.Dense.pack ((grid021F.drop 21).take 3) 6251 64 0 3 f03v24 = f03v21 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q21 : Jet.Dense.pack (grid021F.drop 21) 6251 64 0 3 0 = f03v21 :=
  Jet.Dense.suffix (start := 21) (count := 3) f03q24 f03p21

noncomputable def f03v18 : Nat := sevenBlock! grid021F 6251 64 0 3 18 3 f03v21

private theorem f03p18 : Jet.Dense.pack ((grid021F.drop 18).take 3) 6251 64 0 3 f03v21 = f03v18 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q18 : Jet.Dense.pack (grid021F.drop 18) 6251 64 0 3 0 = f03v18 :=
  Jet.Dense.suffix (start := 18) (count := 3) f03q21 f03p18

noncomputable def f03v15 : Nat := sevenBlock! grid021F 6251 64 0 3 15 3 f03v18

private theorem f03p15 : Jet.Dense.pack ((grid021F.drop 15).take 3) 6251 64 0 3 f03v18 = f03v15 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q15 : Jet.Dense.pack (grid021F.drop 15) 6251 64 0 3 0 = f03v15 :=
  Jet.Dense.suffix (start := 15) (count := 3) f03q18 f03p15

noncomputable def f03v12 : Nat := sevenBlock! grid021F 6251 64 0 3 12 3 f03v15

private theorem f03p12 : Jet.Dense.pack ((grid021F.drop 12).take 3) 6251 64 0 3 f03v15 = f03v12 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q12 : Jet.Dense.pack (grid021F.drop 12) 6251 64 0 3 0 = f03v12 :=
  Jet.Dense.suffix (start := 12) (count := 3) f03q15 f03p12

noncomputable def f03v9 : Nat := sevenBlock! grid021F 6251 64 0 3 9 3 f03v12

private theorem f03p9 : Jet.Dense.pack ((grid021F.drop 9).take 3) 6251 64 0 3 f03v12 = f03v9 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q9 : Jet.Dense.pack (grid021F.drop 9) 6251 64 0 3 0 = f03v9 :=
  Jet.Dense.suffix (start := 9) (count := 3) f03q12 f03p9

noncomputable def f03v6 : Nat := sevenBlock! grid021F 6251 64 0 3 6 3 f03v9

private theorem f03p6 : Jet.Dense.pack ((grid021F.drop 6).take 3) 6251 64 0 3 f03v9 = f03v6 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q6 : Jet.Dense.pack (grid021F.drop 6) 6251 64 0 3 0 = f03v6 :=
  Jet.Dense.suffix (start := 6) (count := 3) f03q9 f03p6

noncomputable def f03v3 : Nat := sevenBlock! grid021F 6251 64 0 3 3 3 f03v6

private theorem f03p3 : Jet.Dense.pack ((grid021F.drop 3).take 3) 6251 64 0 3 f03v6 = f03v3 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f03q3 : Jet.Dense.pack (grid021F.drop 3) 6251 64 0 3 0 = f03v3 :=
  Jet.Dense.suffix (start := 3) (count := 3) f03q6 f03p3

private theorem f03p0 : Jet.Dense.pack (grid021F.take 3) 6251 64 0 3 f03v3 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F03 : Jet.Dense.pack grid021F 6251 64 0 3 0 = 0 :=
  Jet.Dense.first (count := 3) f03q3 f03p0

end Erdos699.Seven
