module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F33P3

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f33v78 : Nat := sevenBlock! grid021F 6251 72 3 3 78 2 f33v80

private theorem f33p78 : Jet.Dense.pack ((grid021F.drop 78).take 2) 6251 72 3 3 f33v80 = f33v78 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q78 : Jet.Dense.pack (grid021F.drop 78) 6251 72 3 3 0 = f33v78 :=
  Jet.Dense.suffix (start := 78) (count := 2) f33q80 f33p78

noncomputable def f33v76 : Nat := sevenBlock! grid021F 6251 72 3 3 76 2 f33v78

private theorem f33p76 : Jet.Dense.pack ((grid021F.drop 76).take 2) 6251 72 3 3 f33v78 = f33v76 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q76 : Jet.Dense.pack (grid021F.drop 76) 6251 72 3 3 0 = f33v76 :=
  Jet.Dense.suffix (start := 76) (count := 2) f33q78 f33p76

noncomputable def f33v74 : Nat := sevenBlock! grid021F 6251 72 3 3 74 2 f33v76

private theorem f33p74 : Jet.Dense.pack ((grid021F.drop 74).take 2) 6251 72 3 3 f33v76 = f33v74 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q74 : Jet.Dense.pack (grid021F.drop 74) 6251 72 3 3 0 = f33v74 :=
  Jet.Dense.suffix (start := 74) (count := 2) f33q76 f33p74

noncomputable def f33v72 : Nat := sevenBlock! grid021F 6251 72 3 3 72 2 f33v74

private theorem f33p72 : Jet.Dense.pack ((grid021F.drop 72).take 2) 6251 72 3 3 f33v74 = f33v72 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q72 : Jet.Dense.pack (grid021F.drop 72) 6251 72 3 3 0 = f33v72 :=
  Jet.Dense.suffix (start := 72) (count := 2) f33q74 f33p72

noncomputable def f33v70 : Nat := sevenBlock! grid021F 6251 72 3 3 70 2 f33v72

private theorem f33p70 : Jet.Dense.pack ((grid021F.drop 70).take 2) 6251 72 3 3 f33v72 = f33v70 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q70 : Jet.Dense.pack (grid021F.drop 70) 6251 72 3 3 0 = f33v70 :=
  Jet.Dense.suffix (start := 70) (count := 2) f33q72 f33p70

noncomputable def f33v68 : Nat := sevenBlock! grid021F 6251 72 3 3 68 2 f33v70

private theorem f33p68 : Jet.Dense.pack ((grid021F.drop 68).take 2) 6251 72 3 3 f33v70 = f33v68 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q68 : Jet.Dense.pack (grid021F.drop 68) 6251 72 3 3 0 = f33v68 :=
  Jet.Dense.suffix (start := 68) (count := 2) f33q70 f33p68

noncomputable def f33v66 : Nat := sevenBlock! grid021F 6251 72 3 3 66 2 f33v68

private theorem f33p66 : Jet.Dense.pack ((grid021F.drop 66).take 2) 6251 72 3 3 f33v68 = f33v66 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q66 : Jet.Dense.pack (grid021F.drop 66) 6251 72 3 3 0 = f33v66 :=
  Jet.Dense.suffix (start := 66) (count := 2) f33q68 f33p66

noncomputable def f33v64 : Nat := sevenBlock! grid021F 6251 72 3 3 64 2 f33v66

private theorem f33p64 : Jet.Dense.pack ((grid021F.drop 64).take 2) 6251 72 3 3 f33v66 = f33v64 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q64 : Jet.Dense.pack (grid021F.drop 64) 6251 72 3 3 0 = f33v64 :=
  Jet.Dense.suffix (start := 64) (count := 2) f33q66 f33p64

noncomputable def f33v62 : Nat := sevenBlock! grid021F 6251 72 3 3 62 2 f33v64

private theorem f33p62 : Jet.Dense.pack ((grid021F.drop 62).take 2) 6251 72 3 3 f33v64 = f33v62 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q62 : Jet.Dense.pack (grid021F.drop 62) 6251 72 3 3 0 = f33v62 :=
  Jet.Dense.suffix (start := 62) (count := 2) f33q64 f33p62

noncomputable def f33v60 : Nat := sevenBlock! grid021F 6251 72 3 3 60 2 f33v62

private theorem f33p60 : Jet.Dense.pack ((grid021F.drop 60).take 2) 6251 72 3 3 f33v62 = f33v60 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q60 : Jet.Dense.pack (grid021F.drop 60) 6251 72 3 3 0 = f33v60 :=
  Jet.Dense.suffix (start := 60) (count := 2) f33q62 f33p60

noncomputable def f33v58 : Nat := sevenBlock! grid021F 6251 72 3 3 58 2 f33v60

private theorem f33p58 : Jet.Dense.pack ((grid021F.drop 58).take 2) 6251 72 3 3 f33v60 = f33v58 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q58 : Jet.Dense.pack (grid021F.drop 58) 6251 72 3 3 0 = f33v58 :=
  Jet.Dense.suffix (start := 58) (count := 2) f33q60 f33p58

noncomputable def f33v56 : Nat := sevenBlock! grid021F 6251 72 3 3 56 2 f33v58

private theorem f33p56 : Jet.Dense.pack ((grid021F.drop 56).take 2) 6251 72 3 3 f33v58 = f33v56 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q56 : Jet.Dense.pack (grid021F.drop 56) 6251 72 3 3 0 = f33v56 :=
  Jet.Dense.suffix (start := 56) (count := 2) f33q58 f33p56

noncomputable def f33v54 : Nat := sevenBlock! grid021F 6251 72 3 3 54 2 f33v56

private theorem f33p54 : Jet.Dense.pack ((grid021F.drop 54).take 2) 6251 72 3 3 f33v56 = f33v54 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q54 : Jet.Dense.pack (grid021F.drop 54) 6251 72 3 3 0 = f33v54 :=
  Jet.Dense.suffix (start := 54) (count := 2) f33q56 f33p54

noncomputable def f33v52 : Nat := sevenBlock! grid021F 6251 72 3 3 52 2 f33v54

private theorem f33p52 : Jet.Dense.pack ((grid021F.drop 52).take 2) 6251 72 3 3 f33v54 = f33v52 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q52 : Jet.Dense.pack (grid021F.drop 52) 6251 72 3 3 0 = f33v52 :=
  Jet.Dense.suffix (start := 52) (count := 2) f33q54 f33p52

noncomputable def f33v50 : Nat := sevenBlock! grid021F 6251 72 3 3 50 2 f33v52

private theorem f33p50 : Jet.Dense.pack ((grid021F.drop 50).take 2) 6251 72 3 3 f33v52 = f33v50 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q50 : Jet.Dense.pack (grid021F.drop 50) 6251 72 3 3 0 = f33v50 :=
  Jet.Dense.suffix (start := 50) (count := 2) f33q52 f33p50

noncomputable def f33v48 : Nat := sevenBlock! grid021F 6251 72 3 3 48 2 f33v50

private theorem f33p48 : Jet.Dense.pack ((grid021F.drop 48).take 2) 6251 72 3 3 f33v50 = f33v48 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q48 : Jet.Dense.pack (grid021F.drop 48) 6251 72 3 3 0 = f33v48 :=
  Jet.Dense.suffix (start := 48) (count := 2) f33q50 f33p48

noncomputable def f33v46 : Nat := sevenBlock! grid021F 6251 72 3 3 46 2 f33v48

private theorem f33p46 : Jet.Dense.pack ((grid021F.drop 46).take 2) 6251 72 3 3 f33v48 = f33v46 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q46 : Jet.Dense.pack (grid021F.drop 46) 6251 72 3 3 0 = f33v46 :=
  Jet.Dense.suffix (start := 46) (count := 2) f33q48 f33p46

noncomputable def f33v44 : Nat := sevenBlock! grid021F 6251 72 3 3 44 2 f33v46

private theorem f33p44 : Jet.Dense.pack ((grid021F.drop 44).take 2) 6251 72 3 3 f33v46 = f33v44 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q44 : Jet.Dense.pack (grid021F.drop 44) 6251 72 3 3 0 = f33v44 :=
  Jet.Dense.suffix (start := 44) (count := 2) f33q46 f33p44

noncomputable def f33v42 : Nat := sevenBlock! grid021F 6251 72 3 3 42 2 f33v44

private theorem f33p42 : Jet.Dense.pack ((grid021F.drop 42).take 2) 6251 72 3 3 f33v44 = f33v42 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q42 : Jet.Dense.pack (grid021F.drop 42) 6251 72 3 3 0 = f33v42 :=
  Jet.Dense.suffix (start := 42) (count := 2) f33q44 f33p42

noncomputable def f33v40 : Nat := sevenBlock! grid021F 6251 72 3 3 40 2 f33v42

private theorem f33p40 : Jet.Dense.pack ((grid021F.drop 40).take 2) 6251 72 3 3 f33v42 = f33v40 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q40 : Jet.Dense.pack (grid021F.drop 40) 6251 72 3 3 0 = f33v40 :=
  Jet.Dense.suffix (start := 40) (count := 2) f33q42 f33p40

noncomputable def f33v38 : Nat := sevenBlock! grid021F 6251 72 3 3 38 2 f33v40

private theorem f33p38 : Jet.Dense.pack ((grid021F.drop 38).take 2) 6251 72 3 3 f33v40 = f33v38 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem f33q38 : Jet.Dense.pack (grid021F.drop 38) 6251 72 3 3 0 = f33v38 :=
  Jet.Dense.suffix (start := 38) (count := 2) f33q40 f33p38

end Erdos699.Seven
