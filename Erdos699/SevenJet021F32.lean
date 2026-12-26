module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F32P1

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f32v78 : Nat := sevenBlock! grid021F 6251 56 3 2 78 3 f32v81

private theorem f32p78 : Jet.Dense.pack ((grid021F.drop 78).take 3) 6251 56 3 2 f32v81 = f32v78 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q78 : Jet.Dense.pack (grid021F.drop 78) 6251 56 3 2 0 = f32v78 :=
  Jet.Dense.suffix (start := 78) (count := 3) f32q81 f32p78

noncomputable def f32v75 : Nat := sevenBlock! grid021F 6251 56 3 2 75 3 f32v78

private theorem f32p75 : Jet.Dense.pack ((grid021F.drop 75).take 3) 6251 56 3 2 f32v78 = f32v75 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q75 : Jet.Dense.pack (grid021F.drop 75) 6251 56 3 2 0 = f32v75 :=
  Jet.Dense.suffix (start := 75) (count := 3) f32q78 f32p75

noncomputable def f32v72 : Nat := sevenBlock! grid021F 6251 56 3 2 72 3 f32v75

private theorem f32p72 : Jet.Dense.pack ((grid021F.drop 72).take 3) 6251 56 3 2 f32v75 = f32v72 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q72 : Jet.Dense.pack (grid021F.drop 72) 6251 56 3 2 0 = f32v72 :=
  Jet.Dense.suffix (start := 72) (count := 3) f32q75 f32p72

noncomputable def f32v69 : Nat := sevenBlock! grid021F 6251 56 3 2 69 3 f32v72

private theorem f32p69 : Jet.Dense.pack ((grid021F.drop 69).take 3) 6251 56 3 2 f32v72 = f32v69 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q69 : Jet.Dense.pack (grid021F.drop 69) 6251 56 3 2 0 = f32v69 :=
  Jet.Dense.suffix (start := 69) (count := 3) f32q72 f32p69

noncomputable def f32v66 : Nat := sevenBlock! grid021F 6251 56 3 2 66 3 f32v69

private theorem f32p66 : Jet.Dense.pack ((grid021F.drop 66).take 3) 6251 56 3 2 f32v69 = f32v66 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q66 : Jet.Dense.pack (grid021F.drop 66) 6251 56 3 2 0 = f32v66 :=
  Jet.Dense.suffix (start := 66) (count := 3) f32q69 f32p66

noncomputable def f32v63 : Nat := sevenBlock! grid021F 6251 56 3 2 63 3 f32v66

private theorem f32p63 : Jet.Dense.pack ((grid021F.drop 63).take 3) 6251 56 3 2 f32v66 = f32v63 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q63 : Jet.Dense.pack (grid021F.drop 63) 6251 56 3 2 0 = f32v63 :=
  Jet.Dense.suffix (start := 63) (count := 3) f32q66 f32p63

noncomputable def f32v60 : Nat := sevenBlock! grid021F 6251 56 3 2 60 3 f32v63

private theorem f32p60 : Jet.Dense.pack ((grid021F.drop 60).take 3) 6251 56 3 2 f32v63 = f32v60 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q60 : Jet.Dense.pack (grid021F.drop 60) 6251 56 3 2 0 = f32v60 :=
  Jet.Dense.suffix (start := 60) (count := 3) f32q63 f32p60

noncomputable def f32v57 : Nat := sevenBlock! grid021F 6251 56 3 2 57 3 f32v60

private theorem f32p57 : Jet.Dense.pack ((grid021F.drop 57).take 3) 6251 56 3 2 f32v60 = f32v57 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q57 : Jet.Dense.pack (grid021F.drop 57) 6251 56 3 2 0 = f32v57 :=
  Jet.Dense.suffix (start := 57) (count := 3) f32q60 f32p57

noncomputable def f32v54 : Nat := sevenBlock! grid021F 6251 56 3 2 54 3 f32v57

private theorem f32p54 : Jet.Dense.pack ((grid021F.drop 54).take 3) 6251 56 3 2 f32v57 = f32v54 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q54 : Jet.Dense.pack (grid021F.drop 54) 6251 56 3 2 0 = f32v54 :=
  Jet.Dense.suffix (start := 54) (count := 3) f32q57 f32p54

noncomputable def f32v51 : Nat := sevenBlock! grid021F 6251 56 3 2 51 3 f32v54

private theorem f32p51 : Jet.Dense.pack ((grid021F.drop 51).take 3) 6251 56 3 2 f32v54 = f32v51 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q51 : Jet.Dense.pack (grid021F.drop 51) 6251 56 3 2 0 = f32v51 :=
  Jet.Dense.suffix (start := 51) (count := 3) f32q54 f32p51

noncomputable def f32v48 : Nat := sevenBlock! grid021F 6251 56 3 2 48 3 f32v51

private theorem f32p48 : Jet.Dense.pack ((grid021F.drop 48).take 3) 6251 56 3 2 f32v51 = f32v48 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q48 : Jet.Dense.pack (grid021F.drop 48) 6251 56 3 2 0 = f32v48 :=
  Jet.Dense.suffix (start := 48) (count := 3) f32q51 f32p48

noncomputable def f32v45 : Nat := sevenBlock! grid021F 6251 56 3 2 45 3 f32v48

private theorem f32p45 : Jet.Dense.pack ((grid021F.drop 45).take 3) 6251 56 3 2 f32v48 = f32v45 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q45 : Jet.Dense.pack (grid021F.drop 45) 6251 56 3 2 0 = f32v45 :=
  Jet.Dense.suffix (start := 45) (count := 3) f32q48 f32p45

noncomputable def f32v42 : Nat := sevenBlock! grid021F 6251 56 3 2 42 3 f32v45

private theorem f32p42 : Jet.Dense.pack ((grid021F.drop 42).take 3) 6251 56 3 2 f32v45 = f32v42 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q42 : Jet.Dense.pack (grid021F.drop 42) 6251 56 3 2 0 = f32v42 :=
  Jet.Dense.suffix (start := 42) (count := 3) f32q45 f32p42

noncomputable def f32v39 : Nat := sevenBlock! grid021F 6251 56 3 2 39 3 f32v42

private theorem f32p39 : Jet.Dense.pack ((grid021F.drop 39).take 3) 6251 56 3 2 f32v42 = f32v39 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q39 : Jet.Dense.pack (grid021F.drop 39) 6251 56 3 2 0 = f32v39 :=
  Jet.Dense.suffix (start := 39) (count := 3) f32q42 f32p39

noncomputable def f32v36 : Nat := sevenBlock! grid021F 6251 56 3 2 36 3 f32v39

private theorem f32p36 : Jet.Dense.pack ((grid021F.drop 36).take 3) 6251 56 3 2 f32v39 = f32v36 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q36 : Jet.Dense.pack (grid021F.drop 36) 6251 56 3 2 0 = f32v36 :=
  Jet.Dense.suffix (start := 36) (count := 3) f32q39 f32p36

noncomputable def f32v33 : Nat := sevenBlock! grid021F 6251 56 3 2 33 3 f32v36

private theorem f32p33 : Jet.Dense.pack ((grid021F.drop 33).take 3) 6251 56 3 2 f32v36 = f32v33 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q33 : Jet.Dense.pack (grid021F.drop 33) 6251 56 3 2 0 = f32v33 :=
  Jet.Dense.suffix (start := 33) (count := 3) f32q36 f32p33

noncomputable def f32v30 : Nat := sevenBlock! grid021F 6251 56 3 2 30 3 f32v33

private theorem f32p30 : Jet.Dense.pack ((grid021F.drop 30).take 3) 6251 56 3 2 f32v33 = f32v30 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q30 : Jet.Dense.pack (grid021F.drop 30) 6251 56 3 2 0 = f32v30 :=
  Jet.Dense.suffix (start := 30) (count := 3) f32q33 f32p30

noncomputable def f32v27 : Nat := sevenBlock! grid021F 6251 56 3 2 27 3 f32v30

private theorem f32p27 : Jet.Dense.pack ((grid021F.drop 27).take 3) 6251 56 3 2 f32v30 = f32v27 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q27 : Jet.Dense.pack (grid021F.drop 27) 6251 56 3 2 0 = f32v27 :=
  Jet.Dense.suffix (start := 27) (count := 3) f32q30 f32p27

noncomputable def f32v24 : Nat := sevenBlock! grid021F 6251 56 3 2 24 3 f32v27

private theorem f32p24 : Jet.Dense.pack ((grid021F.drop 24).take 3) 6251 56 3 2 f32v27 = f32v24 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q24 : Jet.Dense.pack (grid021F.drop 24) 6251 56 3 2 0 = f32v24 :=
  Jet.Dense.suffix (start := 24) (count := 3) f32q27 f32p24

noncomputable def f32v21 : Nat := sevenBlock! grid021F 6251 56 3 2 21 3 f32v24

private theorem f32p21 : Jet.Dense.pack ((grid021F.drop 21).take 3) 6251 56 3 2 f32v24 = f32v21 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q21 : Jet.Dense.pack (grid021F.drop 21) 6251 56 3 2 0 = f32v21 :=
  Jet.Dense.suffix (start := 21) (count := 3) f32q24 f32p21

noncomputable def f32v18 : Nat := sevenBlock! grid021F 6251 56 3 2 18 3 f32v21

private theorem f32p18 : Jet.Dense.pack ((grid021F.drop 18).take 3) 6251 56 3 2 f32v21 = f32v18 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q18 : Jet.Dense.pack (grid021F.drop 18) 6251 56 3 2 0 = f32v18 :=
  Jet.Dense.suffix (start := 18) (count := 3) f32q21 f32p18

noncomputable def f32v15 : Nat := sevenBlock! grid021F 6251 56 3 2 15 3 f32v18

private theorem f32p15 : Jet.Dense.pack ((grid021F.drop 15).take 3) 6251 56 3 2 f32v18 = f32v15 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q15 : Jet.Dense.pack (grid021F.drop 15) 6251 56 3 2 0 = f32v15 :=
  Jet.Dense.suffix (start := 15) (count := 3) f32q18 f32p15

noncomputable def f32v12 : Nat := sevenBlock! grid021F 6251 56 3 2 12 3 f32v15

private theorem f32p12 : Jet.Dense.pack ((grid021F.drop 12).take 3) 6251 56 3 2 f32v15 = f32v12 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q12 : Jet.Dense.pack (grid021F.drop 12) 6251 56 3 2 0 = f32v12 :=
  Jet.Dense.suffix (start := 12) (count := 3) f32q15 f32p12

noncomputable def f32v9 : Nat := sevenBlock! grid021F 6251 56 3 2 9 3 f32v12

private theorem f32p9 : Jet.Dense.pack ((grid021F.drop 9).take 3) 6251 56 3 2 f32v12 = f32v9 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q9 : Jet.Dense.pack (grid021F.drop 9) 6251 56 3 2 0 = f32v9 :=
  Jet.Dense.suffix (start := 9) (count := 3) f32q12 f32p9

noncomputable def f32v6 : Nat := sevenBlock! grid021F 6251 56 3 2 6 3 f32v9

private theorem f32p6 : Jet.Dense.pack ((grid021F.drop 6).take 3) 6251 56 3 2 f32v9 = f32v6 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q6 : Jet.Dense.pack (grid021F.drop 6) 6251 56 3 2 0 = f32v6 :=
  Jet.Dense.suffix (start := 6) (count := 3) f32q9 f32p6

noncomputable def f32v3 : Nat := sevenBlock! grid021F 6251 56 3 2 3 3 f32v6

private theorem f32p3 : Jet.Dense.pack ((grid021F.drop 3).take 3) 6251 56 3 2 f32v6 = f32v3 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f32q3 : Jet.Dense.pack (grid021F.drop 3) 6251 56 3 2 0 = f32v3 :=
  Jet.Dense.suffix (start := 3) (count := 3) f32q6 f32p3

private theorem f32p0 : Jet.Dense.pack (grid021F.take 3) 6251 56 3 2 f32v3 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F32 : Jet.Dense.pack grid021F 6251 56 3 2 0 = 0 :=
  Jet.Dense.first (count := 3) f32q3 f32p0

end Erdos699.Seven
