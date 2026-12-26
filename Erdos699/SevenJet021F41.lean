module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F41P0

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f41v120 : Nat := sevenBlock! grid021F 6251 51 4 1 120 4 f41v124

private theorem f41p120 : Jet.Dense.pack ((grid021F.drop 120).take 4) 6251 51 4 1 f41v124 = f41v120 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q120 : Jet.Dense.pack (grid021F.drop 120) 6251 51 4 1 0 = f41v120 :=
  Jet.Dense.suffix (start := 120) (count := 4) f41q124 f41p120

noncomputable def f41v116 : Nat := sevenBlock! grid021F 6251 51 4 1 116 4 f41v120

private theorem f41p116 : Jet.Dense.pack ((grid021F.drop 116).take 4) 6251 51 4 1 f41v120 = f41v116 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q116 : Jet.Dense.pack (grid021F.drop 116) 6251 51 4 1 0 = f41v116 :=
  Jet.Dense.suffix (start := 116) (count := 4) f41q120 f41p116

noncomputable def f41v112 : Nat := sevenBlock! grid021F 6251 51 4 1 112 4 f41v116

private theorem f41p112 : Jet.Dense.pack ((grid021F.drop 112).take 4) 6251 51 4 1 f41v116 = f41v112 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q112 : Jet.Dense.pack (grid021F.drop 112) 6251 51 4 1 0 = f41v112 :=
  Jet.Dense.suffix (start := 112) (count := 4) f41q116 f41p112

noncomputable def f41v108 : Nat := sevenBlock! grid021F 6251 51 4 1 108 4 f41v112

private theorem f41p108 : Jet.Dense.pack ((grid021F.drop 108).take 4) 6251 51 4 1 f41v112 = f41v108 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q108 : Jet.Dense.pack (grid021F.drop 108) 6251 51 4 1 0 = f41v108 :=
  Jet.Dense.suffix (start := 108) (count := 4) f41q112 f41p108

noncomputable def f41v104 : Nat := sevenBlock! grid021F 6251 51 4 1 104 4 f41v108

private theorem f41p104 : Jet.Dense.pack ((grid021F.drop 104).take 4) 6251 51 4 1 f41v108 = f41v104 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q104 : Jet.Dense.pack (grid021F.drop 104) 6251 51 4 1 0 = f41v104 :=
  Jet.Dense.suffix (start := 104) (count := 4) f41q108 f41p104

noncomputable def f41v100 : Nat := sevenBlock! grid021F 6251 51 4 1 100 4 f41v104

private theorem f41p100 : Jet.Dense.pack ((grid021F.drop 100).take 4) 6251 51 4 1 f41v104 = f41v100 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q100 : Jet.Dense.pack (grid021F.drop 100) 6251 51 4 1 0 = f41v100 :=
  Jet.Dense.suffix (start := 100) (count := 4) f41q104 f41p100

noncomputable def f41v96 : Nat := sevenBlock! grid021F 6251 51 4 1 96 4 f41v100

private theorem f41p96 : Jet.Dense.pack ((grid021F.drop 96).take 4) 6251 51 4 1 f41v100 = f41v96 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q96 : Jet.Dense.pack (grid021F.drop 96) 6251 51 4 1 0 = f41v96 :=
  Jet.Dense.suffix (start := 96) (count := 4) f41q100 f41p96

noncomputable def f41v92 : Nat := sevenBlock! grid021F 6251 51 4 1 92 4 f41v96

private theorem f41p92 : Jet.Dense.pack ((grid021F.drop 92).take 4) 6251 51 4 1 f41v96 = f41v92 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q92 : Jet.Dense.pack (grid021F.drop 92) 6251 51 4 1 0 = f41v92 :=
  Jet.Dense.suffix (start := 92) (count := 4) f41q96 f41p92

noncomputable def f41v88 : Nat := sevenBlock! grid021F 6251 51 4 1 88 4 f41v92

private theorem f41p88 : Jet.Dense.pack ((grid021F.drop 88).take 4) 6251 51 4 1 f41v92 = f41v88 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q88 : Jet.Dense.pack (grid021F.drop 88) 6251 51 4 1 0 = f41v88 :=
  Jet.Dense.suffix (start := 88) (count := 4) f41q92 f41p88

noncomputable def f41v84 : Nat := sevenBlock! grid021F 6251 51 4 1 84 4 f41v88

private theorem f41p84 : Jet.Dense.pack ((grid021F.drop 84).take 4) 6251 51 4 1 f41v88 = f41v84 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q84 : Jet.Dense.pack (grid021F.drop 84) 6251 51 4 1 0 = f41v84 :=
  Jet.Dense.suffix (start := 84) (count := 4) f41q88 f41p84

noncomputable def f41v80 : Nat := sevenBlock! grid021F 6251 51 4 1 80 4 f41v84

private theorem f41p80 : Jet.Dense.pack ((grid021F.drop 80).take 4) 6251 51 4 1 f41v84 = f41v80 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q80 : Jet.Dense.pack (grid021F.drop 80) 6251 51 4 1 0 = f41v80 :=
  Jet.Dense.suffix (start := 80) (count := 4) f41q84 f41p80

noncomputable def f41v76 : Nat := sevenBlock! grid021F 6251 51 4 1 76 4 f41v80

private theorem f41p76 : Jet.Dense.pack ((grid021F.drop 76).take 4) 6251 51 4 1 f41v80 = f41v76 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q76 : Jet.Dense.pack (grid021F.drop 76) 6251 51 4 1 0 = f41v76 :=
  Jet.Dense.suffix (start := 76) (count := 4) f41q80 f41p76

noncomputable def f41v72 : Nat := sevenBlock! grid021F 6251 51 4 1 72 4 f41v76

private theorem f41p72 : Jet.Dense.pack ((grid021F.drop 72).take 4) 6251 51 4 1 f41v76 = f41v72 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q72 : Jet.Dense.pack (grid021F.drop 72) 6251 51 4 1 0 = f41v72 :=
  Jet.Dense.suffix (start := 72) (count := 4) f41q76 f41p72

noncomputable def f41v68 : Nat := sevenBlock! grid021F 6251 51 4 1 68 4 f41v72

private theorem f41p68 : Jet.Dense.pack ((grid021F.drop 68).take 4) 6251 51 4 1 f41v72 = f41v68 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q68 : Jet.Dense.pack (grid021F.drop 68) 6251 51 4 1 0 = f41v68 :=
  Jet.Dense.suffix (start := 68) (count := 4) f41q72 f41p68

noncomputable def f41v64 : Nat := sevenBlock! grid021F 6251 51 4 1 64 4 f41v68

private theorem f41p64 : Jet.Dense.pack ((grid021F.drop 64).take 4) 6251 51 4 1 f41v68 = f41v64 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q64 : Jet.Dense.pack (grid021F.drop 64) 6251 51 4 1 0 = f41v64 :=
  Jet.Dense.suffix (start := 64) (count := 4) f41q68 f41p64

noncomputable def f41v60 : Nat := sevenBlock! grid021F 6251 51 4 1 60 4 f41v64

private theorem f41p60 : Jet.Dense.pack ((grid021F.drop 60).take 4) 6251 51 4 1 f41v64 = f41v60 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q60 : Jet.Dense.pack (grid021F.drop 60) 6251 51 4 1 0 = f41v60 :=
  Jet.Dense.suffix (start := 60) (count := 4) f41q64 f41p60

noncomputable def f41v56 : Nat := sevenBlock! grid021F 6251 51 4 1 56 4 f41v60

private theorem f41p56 : Jet.Dense.pack ((grid021F.drop 56).take 4) 6251 51 4 1 f41v60 = f41v56 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q56 : Jet.Dense.pack (grid021F.drop 56) 6251 51 4 1 0 = f41v56 :=
  Jet.Dense.suffix (start := 56) (count := 4) f41q60 f41p56

noncomputable def f41v52 : Nat := sevenBlock! grid021F 6251 51 4 1 52 4 f41v56

private theorem f41p52 : Jet.Dense.pack ((grid021F.drop 52).take 4) 6251 51 4 1 f41v56 = f41v52 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q52 : Jet.Dense.pack (grid021F.drop 52) 6251 51 4 1 0 = f41v52 :=
  Jet.Dense.suffix (start := 52) (count := 4) f41q56 f41p52

noncomputable def f41v48 : Nat := sevenBlock! grid021F 6251 51 4 1 48 4 f41v52

private theorem f41p48 : Jet.Dense.pack ((grid021F.drop 48).take 4) 6251 51 4 1 f41v52 = f41v48 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q48 : Jet.Dense.pack (grid021F.drop 48) 6251 51 4 1 0 = f41v48 :=
  Jet.Dense.suffix (start := 48) (count := 4) f41q52 f41p48

noncomputable def f41v44 : Nat := sevenBlock! grid021F 6251 51 4 1 44 4 f41v48

private theorem f41p44 : Jet.Dense.pack ((grid021F.drop 44).take 4) 6251 51 4 1 f41v48 = f41v44 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q44 : Jet.Dense.pack (grid021F.drop 44) 6251 51 4 1 0 = f41v44 :=
  Jet.Dense.suffix (start := 44) (count := 4) f41q48 f41p44

noncomputable def f41v40 : Nat := sevenBlock! grid021F 6251 51 4 1 40 4 f41v44

private theorem f41p40 : Jet.Dense.pack ((grid021F.drop 40).take 4) 6251 51 4 1 f41v44 = f41v40 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q40 : Jet.Dense.pack (grid021F.drop 40) 6251 51 4 1 0 = f41v40 :=
  Jet.Dense.suffix (start := 40) (count := 4) f41q44 f41p40

noncomputable def f41v36 : Nat := sevenBlock! grid021F 6251 51 4 1 36 4 f41v40

private theorem f41p36 : Jet.Dense.pack ((grid021F.drop 36).take 4) 6251 51 4 1 f41v40 = f41v36 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q36 : Jet.Dense.pack (grid021F.drop 36) 6251 51 4 1 0 = f41v36 :=
  Jet.Dense.suffix (start := 36) (count := 4) f41q40 f41p36

noncomputable def f41v32 : Nat := sevenBlock! grid021F 6251 51 4 1 32 4 f41v36

private theorem f41p32 : Jet.Dense.pack ((grid021F.drop 32).take 4) 6251 51 4 1 f41v36 = f41v32 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q32 : Jet.Dense.pack (grid021F.drop 32) 6251 51 4 1 0 = f41v32 :=
  Jet.Dense.suffix (start := 32) (count := 4) f41q36 f41p32

noncomputable def f41v28 : Nat := sevenBlock! grid021F 6251 51 4 1 28 4 f41v32

private theorem f41p28 : Jet.Dense.pack ((grid021F.drop 28).take 4) 6251 51 4 1 f41v32 = f41v28 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q28 : Jet.Dense.pack (grid021F.drop 28) 6251 51 4 1 0 = f41v28 :=
  Jet.Dense.suffix (start := 28) (count := 4) f41q32 f41p28

noncomputable def f41v24 : Nat := sevenBlock! grid021F 6251 51 4 1 24 4 f41v28

private theorem f41p24 : Jet.Dense.pack ((grid021F.drop 24).take 4) 6251 51 4 1 f41v28 = f41v24 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q24 : Jet.Dense.pack (grid021F.drop 24) 6251 51 4 1 0 = f41v24 :=
  Jet.Dense.suffix (start := 24) (count := 4) f41q28 f41p24

noncomputable def f41v20 : Nat := sevenBlock! grid021F 6251 51 4 1 20 4 f41v24

private theorem f41p20 : Jet.Dense.pack ((grid021F.drop 20).take 4) 6251 51 4 1 f41v24 = f41v20 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q20 : Jet.Dense.pack (grid021F.drop 20) 6251 51 4 1 0 = f41v20 :=
  Jet.Dense.suffix (start := 20) (count := 4) f41q24 f41p20

noncomputable def f41v16 : Nat := sevenBlock! grid021F 6251 51 4 1 16 4 f41v20

private theorem f41p16 : Jet.Dense.pack ((grid021F.drop 16).take 4) 6251 51 4 1 f41v20 = f41v16 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q16 : Jet.Dense.pack (grid021F.drop 16) 6251 51 4 1 0 = f41v16 :=
  Jet.Dense.suffix (start := 16) (count := 4) f41q20 f41p16

noncomputable def f41v12 : Nat := sevenBlock! grid021F 6251 51 4 1 12 4 f41v16

private theorem f41p12 : Jet.Dense.pack ((grid021F.drop 12).take 4) 6251 51 4 1 f41v16 = f41v12 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q12 : Jet.Dense.pack (grid021F.drop 12) 6251 51 4 1 0 = f41v12 :=
  Jet.Dense.suffix (start := 12) (count := 4) f41q16 f41p12

noncomputable def f41v8 : Nat := sevenBlock! grid021F 6251 51 4 1 8 4 f41v12

private theorem f41p8 : Jet.Dense.pack ((grid021F.drop 8).take 4) 6251 51 4 1 f41v12 = f41v8 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q8 : Jet.Dense.pack (grid021F.drop 8) 6251 51 4 1 0 = f41v8 :=
  Jet.Dense.suffix (start := 8) (count := 4) f41q12 f41p8

noncomputable def f41v4 : Nat := sevenBlock! grid021F 6251 51 4 1 4 4 f41v8

private theorem f41p4 : Jet.Dense.pack ((grid021F.drop 4).take 4) 6251 51 4 1 f41v8 = f41v4 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f41q4 : Jet.Dense.pack (grid021F.drop 4) 6251 51 4 1 0 = f41v4 :=
  Jet.Dense.suffix (start := 4) (count := 4) f41q8 f41p4

private theorem f41p0 : Jet.Dense.pack (grid021F.take 4) 6251 51 4 1 f41v4 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F41 : Jet.Dense.pack grid021F 6251 51 4 1 0 = 0 :=
  Jet.Dense.first (count := 4) f41q4 f41p0

end Erdos699.Seven
