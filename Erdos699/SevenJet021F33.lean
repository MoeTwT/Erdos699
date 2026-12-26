module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F33P4

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f33v36 : Nat := sevenBlock! grid021F 6251 72 3 3 36 2 f33v38

private theorem f33p36 : Jet.Dense.pack ((grid021F.drop 36).take 2) 6251 72 3 3 f33v38 = f33v36 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q36 : Jet.Dense.pack (grid021F.drop 36) 6251 72 3 3 0 = f33v36 :=
  Jet.Dense.suffix (start := 36) (count := 2) f33q38 f33p36

noncomputable def f33v34 : Nat := sevenBlock! grid021F 6251 72 3 3 34 2 f33v36

private theorem f33p34 : Jet.Dense.pack ((grid021F.drop 34).take 2) 6251 72 3 3 f33v36 = f33v34 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q34 : Jet.Dense.pack (grid021F.drop 34) 6251 72 3 3 0 = f33v34 :=
  Jet.Dense.suffix (start := 34) (count := 2) f33q36 f33p34

noncomputable def f33v32 : Nat := sevenBlock! grid021F 6251 72 3 3 32 2 f33v34

private theorem f33p32 : Jet.Dense.pack ((grid021F.drop 32).take 2) 6251 72 3 3 f33v34 = f33v32 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q32 : Jet.Dense.pack (grid021F.drop 32) 6251 72 3 3 0 = f33v32 :=
  Jet.Dense.suffix (start := 32) (count := 2) f33q34 f33p32

noncomputable def f33v30 : Nat := sevenBlock! grid021F 6251 72 3 3 30 2 f33v32

private theorem f33p30 : Jet.Dense.pack ((grid021F.drop 30).take 2) 6251 72 3 3 f33v32 = f33v30 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q30 : Jet.Dense.pack (grid021F.drop 30) 6251 72 3 3 0 = f33v30 :=
  Jet.Dense.suffix (start := 30) (count := 2) f33q32 f33p30

noncomputable def f33v28 : Nat := sevenBlock! grid021F 6251 72 3 3 28 2 f33v30

private theorem f33p28 : Jet.Dense.pack ((grid021F.drop 28).take 2) 6251 72 3 3 f33v30 = f33v28 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q28 : Jet.Dense.pack (grid021F.drop 28) 6251 72 3 3 0 = f33v28 :=
  Jet.Dense.suffix (start := 28) (count := 2) f33q30 f33p28

noncomputable def f33v26 : Nat := sevenBlock! grid021F 6251 72 3 3 26 2 f33v28

private theorem f33p26 : Jet.Dense.pack ((grid021F.drop 26).take 2) 6251 72 3 3 f33v28 = f33v26 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q26 : Jet.Dense.pack (grid021F.drop 26) 6251 72 3 3 0 = f33v26 :=
  Jet.Dense.suffix (start := 26) (count := 2) f33q28 f33p26

noncomputable def f33v24 : Nat := sevenBlock! grid021F 6251 72 3 3 24 2 f33v26

private theorem f33p24 : Jet.Dense.pack ((grid021F.drop 24).take 2) 6251 72 3 3 f33v26 = f33v24 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q24 : Jet.Dense.pack (grid021F.drop 24) 6251 72 3 3 0 = f33v24 :=
  Jet.Dense.suffix (start := 24) (count := 2) f33q26 f33p24

noncomputable def f33v22 : Nat := sevenBlock! grid021F 6251 72 3 3 22 2 f33v24

private theorem f33p22 : Jet.Dense.pack ((grid021F.drop 22).take 2) 6251 72 3 3 f33v24 = f33v22 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q22 : Jet.Dense.pack (grid021F.drop 22) 6251 72 3 3 0 = f33v22 :=
  Jet.Dense.suffix (start := 22) (count := 2) f33q24 f33p22

noncomputable def f33v20 : Nat := sevenBlock! grid021F 6251 72 3 3 20 2 f33v22

private theorem f33p20 : Jet.Dense.pack ((grid021F.drop 20).take 2) 6251 72 3 3 f33v22 = f33v20 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q20 : Jet.Dense.pack (grid021F.drop 20) 6251 72 3 3 0 = f33v20 :=
  Jet.Dense.suffix (start := 20) (count := 2) f33q22 f33p20

noncomputable def f33v18 : Nat := sevenBlock! grid021F 6251 72 3 3 18 2 f33v20

private theorem f33p18 : Jet.Dense.pack ((grid021F.drop 18).take 2) 6251 72 3 3 f33v20 = f33v18 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q18 : Jet.Dense.pack (grid021F.drop 18) 6251 72 3 3 0 = f33v18 :=
  Jet.Dense.suffix (start := 18) (count := 2) f33q20 f33p18

noncomputable def f33v16 : Nat := sevenBlock! grid021F 6251 72 3 3 16 2 f33v18

private theorem f33p16 : Jet.Dense.pack ((grid021F.drop 16).take 2) 6251 72 3 3 f33v18 = f33v16 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q16 : Jet.Dense.pack (grid021F.drop 16) 6251 72 3 3 0 = f33v16 :=
  Jet.Dense.suffix (start := 16) (count := 2) f33q18 f33p16

noncomputable def f33v14 : Nat := sevenBlock! grid021F 6251 72 3 3 14 2 f33v16

private theorem f33p14 : Jet.Dense.pack ((grid021F.drop 14).take 2) 6251 72 3 3 f33v16 = f33v14 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q14 : Jet.Dense.pack (grid021F.drop 14) 6251 72 3 3 0 = f33v14 :=
  Jet.Dense.suffix (start := 14) (count := 2) f33q16 f33p14

noncomputable def f33v12 : Nat := sevenBlock! grid021F 6251 72 3 3 12 2 f33v14

private theorem f33p12 : Jet.Dense.pack ((grid021F.drop 12).take 2) 6251 72 3 3 f33v14 = f33v12 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q12 : Jet.Dense.pack (grid021F.drop 12) 6251 72 3 3 0 = f33v12 :=
  Jet.Dense.suffix (start := 12) (count := 2) f33q14 f33p12

noncomputable def f33v10 : Nat := sevenBlock! grid021F 6251 72 3 3 10 2 f33v12

private theorem f33p10 : Jet.Dense.pack ((grid021F.drop 10).take 2) 6251 72 3 3 f33v12 = f33v10 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q10 : Jet.Dense.pack (grid021F.drop 10) 6251 72 3 3 0 = f33v10 :=
  Jet.Dense.suffix (start := 10) (count := 2) f33q12 f33p10

noncomputable def f33v8 : Nat := sevenBlock! grid021F 6251 72 3 3 8 2 f33v10

private theorem f33p8 : Jet.Dense.pack ((grid021F.drop 8).take 2) 6251 72 3 3 f33v10 = f33v8 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q8 : Jet.Dense.pack (grid021F.drop 8) 6251 72 3 3 0 = f33v8 :=
  Jet.Dense.suffix (start := 8) (count := 2) f33q10 f33p8

noncomputable def f33v6 : Nat := sevenBlock! grid021F 6251 72 3 3 6 2 f33v8

private theorem f33p6 : Jet.Dense.pack ((grid021F.drop 6).take 2) 6251 72 3 3 f33v8 = f33v6 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q6 : Jet.Dense.pack (grid021F.drop 6) 6251 72 3 3 0 = f33v6 :=
  Jet.Dense.suffix (start := 6) (count := 2) f33q8 f33p6

noncomputable def f33v4 : Nat := sevenBlock! grid021F 6251 72 3 3 4 2 f33v6

private theorem f33p4 : Jet.Dense.pack ((grid021F.drop 4).take 2) 6251 72 3 3 f33v6 = f33v4 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q4 : Jet.Dense.pack (grid021F.drop 4) 6251 72 3 3 0 = f33v4 :=
  Jet.Dense.suffix (start := 4) (count := 2) f33q6 f33p4

noncomputable def f33v2 : Nat := sevenBlock! grid021F 6251 72 3 3 2 2 f33v4

private theorem f33p2 : Jet.Dense.pack ((grid021F.drop 2).take 2) 6251 72 3 3 f33v4 = f33v2 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f33q2 : Jet.Dense.pack (grid021F.drop 2) 6251 72 3 3 0 = f33v2 :=
  Jet.Dense.suffix (start := 2) (count := 2) f33q4 f33p2

private theorem f33p0 : Jet.Dense.pack (grid021F.take 2) 6251 72 3 3 f33v2 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F33 : Jet.Dense.pack grid021F 6251 72 3 3 0 = 0 :=
  Jet.Dense.first (count := 2) f33q2 f33p0

end Erdos699.Seven
