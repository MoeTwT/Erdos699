module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F31P0

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f31v120 : Nat := sevenBlock! grid021F 6251 52 3 1 120 4 f31v124

private theorem f31p120 : Jet.Dense.pack ((grid021F.drop 120).take 4) 6251 52 3 1 f31v124 = f31v120 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q120 : Jet.Dense.pack (grid021F.drop 120) 6251 52 3 1 0 = f31v120 :=
  Jet.Dense.suffix (start := 120) (count := 4) f31q124 f31p120

noncomputable def f31v116 : Nat := sevenBlock! grid021F 6251 52 3 1 116 4 f31v120

private theorem f31p116 : Jet.Dense.pack ((grid021F.drop 116).take 4) 6251 52 3 1 f31v120 = f31v116 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q116 : Jet.Dense.pack (grid021F.drop 116) 6251 52 3 1 0 = f31v116 :=
  Jet.Dense.suffix (start := 116) (count := 4) f31q120 f31p116

noncomputable def f31v112 : Nat := sevenBlock! grid021F 6251 52 3 1 112 4 f31v116

private theorem f31p112 : Jet.Dense.pack ((grid021F.drop 112).take 4) 6251 52 3 1 f31v116 = f31v112 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q112 : Jet.Dense.pack (grid021F.drop 112) 6251 52 3 1 0 = f31v112 :=
  Jet.Dense.suffix (start := 112) (count := 4) f31q116 f31p112

noncomputable def f31v108 : Nat := sevenBlock! grid021F 6251 52 3 1 108 4 f31v112

private theorem f31p108 : Jet.Dense.pack ((grid021F.drop 108).take 4) 6251 52 3 1 f31v112 = f31v108 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q108 : Jet.Dense.pack (grid021F.drop 108) 6251 52 3 1 0 = f31v108 :=
  Jet.Dense.suffix (start := 108) (count := 4) f31q112 f31p108

noncomputable def f31v104 : Nat := sevenBlock! grid021F 6251 52 3 1 104 4 f31v108

private theorem f31p104 : Jet.Dense.pack ((grid021F.drop 104).take 4) 6251 52 3 1 f31v108 = f31v104 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q104 : Jet.Dense.pack (grid021F.drop 104) 6251 52 3 1 0 = f31v104 :=
  Jet.Dense.suffix (start := 104) (count := 4) f31q108 f31p104

noncomputable def f31v100 : Nat := sevenBlock! grid021F 6251 52 3 1 100 4 f31v104

private theorem f31p100 : Jet.Dense.pack ((grid021F.drop 100).take 4) 6251 52 3 1 f31v104 = f31v100 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q100 : Jet.Dense.pack (grid021F.drop 100) 6251 52 3 1 0 = f31v100 :=
  Jet.Dense.suffix (start := 100) (count := 4) f31q104 f31p100

noncomputable def f31v96 : Nat := sevenBlock! grid021F 6251 52 3 1 96 4 f31v100

private theorem f31p96 : Jet.Dense.pack ((grid021F.drop 96).take 4) 6251 52 3 1 f31v100 = f31v96 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q96 : Jet.Dense.pack (grid021F.drop 96) 6251 52 3 1 0 = f31v96 :=
  Jet.Dense.suffix (start := 96) (count := 4) f31q100 f31p96

noncomputable def f31v92 : Nat := sevenBlock! grid021F 6251 52 3 1 92 4 f31v96

private theorem f31p92 : Jet.Dense.pack ((grid021F.drop 92).take 4) 6251 52 3 1 f31v96 = f31v92 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q92 : Jet.Dense.pack (grid021F.drop 92) 6251 52 3 1 0 = f31v92 :=
  Jet.Dense.suffix (start := 92) (count := 4) f31q96 f31p92

noncomputable def f31v88 : Nat := sevenBlock! grid021F 6251 52 3 1 88 4 f31v92

private theorem f31p88 : Jet.Dense.pack ((grid021F.drop 88).take 4) 6251 52 3 1 f31v92 = f31v88 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q88 : Jet.Dense.pack (grid021F.drop 88) 6251 52 3 1 0 = f31v88 :=
  Jet.Dense.suffix (start := 88) (count := 4) f31q92 f31p88

noncomputable def f31v84 : Nat := sevenBlock! grid021F 6251 52 3 1 84 4 f31v88

private theorem f31p84 : Jet.Dense.pack ((grid021F.drop 84).take 4) 6251 52 3 1 f31v88 = f31v84 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q84 : Jet.Dense.pack (grid021F.drop 84) 6251 52 3 1 0 = f31v84 :=
  Jet.Dense.suffix (start := 84) (count := 4) f31q88 f31p84

noncomputable def f31v80 : Nat := sevenBlock! grid021F 6251 52 3 1 80 4 f31v84

private theorem f31p80 : Jet.Dense.pack ((grid021F.drop 80).take 4) 6251 52 3 1 f31v84 = f31v80 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q80 : Jet.Dense.pack (grid021F.drop 80) 6251 52 3 1 0 = f31v80 :=
  Jet.Dense.suffix (start := 80) (count := 4) f31q84 f31p80

noncomputable def f31v76 : Nat := sevenBlock! grid021F 6251 52 3 1 76 4 f31v80

private theorem f31p76 : Jet.Dense.pack ((grid021F.drop 76).take 4) 6251 52 3 1 f31v80 = f31v76 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q76 : Jet.Dense.pack (grid021F.drop 76) 6251 52 3 1 0 = f31v76 :=
  Jet.Dense.suffix (start := 76) (count := 4) f31q80 f31p76

noncomputable def f31v72 : Nat := sevenBlock! grid021F 6251 52 3 1 72 4 f31v76

private theorem f31p72 : Jet.Dense.pack ((grid021F.drop 72).take 4) 6251 52 3 1 f31v76 = f31v72 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q72 : Jet.Dense.pack (grid021F.drop 72) 6251 52 3 1 0 = f31v72 :=
  Jet.Dense.suffix (start := 72) (count := 4) f31q76 f31p72

noncomputable def f31v68 : Nat := sevenBlock! grid021F 6251 52 3 1 68 4 f31v72

private theorem f31p68 : Jet.Dense.pack ((grid021F.drop 68).take 4) 6251 52 3 1 f31v72 = f31v68 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q68 : Jet.Dense.pack (grid021F.drop 68) 6251 52 3 1 0 = f31v68 :=
  Jet.Dense.suffix (start := 68) (count := 4) f31q72 f31p68

noncomputable def f31v64 : Nat := sevenBlock! grid021F 6251 52 3 1 64 4 f31v68

private theorem f31p64 : Jet.Dense.pack ((grid021F.drop 64).take 4) 6251 52 3 1 f31v68 = f31v64 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q64 : Jet.Dense.pack (grid021F.drop 64) 6251 52 3 1 0 = f31v64 :=
  Jet.Dense.suffix (start := 64) (count := 4) f31q68 f31p64

noncomputable def f31v60 : Nat := sevenBlock! grid021F 6251 52 3 1 60 4 f31v64

private theorem f31p60 : Jet.Dense.pack ((grid021F.drop 60).take 4) 6251 52 3 1 f31v64 = f31v60 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q60 : Jet.Dense.pack (grid021F.drop 60) 6251 52 3 1 0 = f31v60 :=
  Jet.Dense.suffix (start := 60) (count := 4) f31q64 f31p60

noncomputable def f31v56 : Nat := sevenBlock! grid021F 6251 52 3 1 56 4 f31v60

private theorem f31p56 : Jet.Dense.pack ((grid021F.drop 56).take 4) 6251 52 3 1 f31v60 = f31v56 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q56 : Jet.Dense.pack (grid021F.drop 56) 6251 52 3 1 0 = f31v56 :=
  Jet.Dense.suffix (start := 56) (count := 4) f31q60 f31p56

noncomputable def f31v52 : Nat := sevenBlock! grid021F 6251 52 3 1 52 4 f31v56

private theorem f31p52 : Jet.Dense.pack ((grid021F.drop 52).take 4) 6251 52 3 1 f31v56 = f31v52 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q52 : Jet.Dense.pack (grid021F.drop 52) 6251 52 3 1 0 = f31v52 :=
  Jet.Dense.suffix (start := 52) (count := 4) f31q56 f31p52

noncomputable def f31v48 : Nat := sevenBlock! grid021F 6251 52 3 1 48 4 f31v52

private theorem f31p48 : Jet.Dense.pack ((grid021F.drop 48).take 4) 6251 52 3 1 f31v52 = f31v48 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q48 : Jet.Dense.pack (grid021F.drop 48) 6251 52 3 1 0 = f31v48 :=
  Jet.Dense.suffix (start := 48) (count := 4) f31q52 f31p48

noncomputable def f31v44 : Nat := sevenBlock! grid021F 6251 52 3 1 44 4 f31v48

private theorem f31p44 : Jet.Dense.pack ((grid021F.drop 44).take 4) 6251 52 3 1 f31v48 = f31v44 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q44 : Jet.Dense.pack (grid021F.drop 44) 6251 52 3 1 0 = f31v44 :=
  Jet.Dense.suffix (start := 44) (count := 4) f31q48 f31p44

noncomputable def f31v40 : Nat := sevenBlock! grid021F 6251 52 3 1 40 4 f31v44

private theorem f31p40 : Jet.Dense.pack ((grid021F.drop 40).take 4) 6251 52 3 1 f31v44 = f31v40 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q40 : Jet.Dense.pack (grid021F.drop 40) 6251 52 3 1 0 = f31v40 :=
  Jet.Dense.suffix (start := 40) (count := 4) f31q44 f31p40

noncomputable def f31v36 : Nat := sevenBlock! grid021F 6251 52 3 1 36 4 f31v40

private theorem f31p36 : Jet.Dense.pack ((grid021F.drop 36).take 4) 6251 52 3 1 f31v40 = f31v36 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q36 : Jet.Dense.pack (grid021F.drop 36) 6251 52 3 1 0 = f31v36 :=
  Jet.Dense.suffix (start := 36) (count := 4) f31q40 f31p36

noncomputable def f31v32 : Nat := sevenBlock! grid021F 6251 52 3 1 32 4 f31v36

private theorem f31p32 : Jet.Dense.pack ((grid021F.drop 32).take 4) 6251 52 3 1 f31v36 = f31v32 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q32 : Jet.Dense.pack (grid021F.drop 32) 6251 52 3 1 0 = f31v32 :=
  Jet.Dense.suffix (start := 32) (count := 4) f31q36 f31p32

noncomputable def f31v28 : Nat := sevenBlock! grid021F 6251 52 3 1 28 4 f31v32

private theorem f31p28 : Jet.Dense.pack ((grid021F.drop 28).take 4) 6251 52 3 1 f31v32 = f31v28 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q28 : Jet.Dense.pack (grid021F.drop 28) 6251 52 3 1 0 = f31v28 :=
  Jet.Dense.suffix (start := 28) (count := 4) f31q32 f31p28

noncomputable def f31v24 : Nat := sevenBlock! grid021F 6251 52 3 1 24 4 f31v28

private theorem f31p24 : Jet.Dense.pack ((grid021F.drop 24).take 4) 6251 52 3 1 f31v28 = f31v24 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q24 : Jet.Dense.pack (grid021F.drop 24) 6251 52 3 1 0 = f31v24 :=
  Jet.Dense.suffix (start := 24) (count := 4) f31q28 f31p24

noncomputable def f31v20 : Nat := sevenBlock! grid021F 6251 52 3 1 20 4 f31v24

private theorem f31p20 : Jet.Dense.pack ((grid021F.drop 20).take 4) 6251 52 3 1 f31v24 = f31v20 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q20 : Jet.Dense.pack (grid021F.drop 20) 6251 52 3 1 0 = f31v20 :=
  Jet.Dense.suffix (start := 20) (count := 4) f31q24 f31p20

noncomputable def f31v16 : Nat := sevenBlock! grid021F 6251 52 3 1 16 4 f31v20

private theorem f31p16 : Jet.Dense.pack ((grid021F.drop 16).take 4) 6251 52 3 1 f31v20 = f31v16 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q16 : Jet.Dense.pack (grid021F.drop 16) 6251 52 3 1 0 = f31v16 :=
  Jet.Dense.suffix (start := 16) (count := 4) f31q20 f31p16

noncomputable def f31v12 : Nat := sevenBlock! grid021F 6251 52 3 1 12 4 f31v16

private theorem f31p12 : Jet.Dense.pack ((grid021F.drop 12).take 4) 6251 52 3 1 f31v16 = f31v12 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q12 : Jet.Dense.pack (grid021F.drop 12) 6251 52 3 1 0 = f31v12 :=
  Jet.Dense.suffix (start := 12) (count := 4) f31q16 f31p12

noncomputable def f31v8 : Nat := sevenBlock! grid021F 6251 52 3 1 8 4 f31v12

private theorem f31p8 : Jet.Dense.pack ((grid021F.drop 8).take 4) 6251 52 3 1 f31v12 = f31v8 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q8 : Jet.Dense.pack (grid021F.drop 8) 6251 52 3 1 0 = f31v8 :=
  Jet.Dense.suffix (start := 8) (count := 4) f31q12 f31p8

noncomputable def f31v4 : Nat := sevenBlock! grid021F 6251 52 3 1 4 4 f31v8

private theorem f31p4 : Jet.Dense.pack ((grid021F.drop 4).take 4) 6251 52 3 1 f31v8 = f31v4 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f31q4 : Jet.Dense.pack (grid021F.drop 4) 6251 52 3 1 0 = f31v4 :=
  Jet.Dense.suffix (start := 4) (count := 4) f31q8 f31p4

private theorem f31p0 : Jet.Dense.pack (grid021F.take 4) 6251 52 3 1 f31v4 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F31 : Jet.Dense.pack grid021F 6251 52 3 1 0 = 0 :=
  Jet.Dense.first (count := 4) f31q4 f31p0

end Erdos699.Seven
