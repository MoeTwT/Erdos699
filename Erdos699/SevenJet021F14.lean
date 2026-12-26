module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F14P0

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f14v120 : Nat := sevenBlock! grid021F 6251 51 1 4 120 4 f14v124

private theorem f14p120 : Jet.Dense.pack ((grid021F.drop 120).take 4) 6251 51 1 4 f14v124 = f14v120 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q120 : Jet.Dense.pack (grid021F.drop 120) 6251 51 1 4 0 = f14v120 :=
  Jet.Dense.suffix (start := 120) (count := 4) f14q124 f14p120

noncomputable def f14v116 : Nat := sevenBlock! grid021F 6251 51 1 4 116 4 f14v120

private theorem f14p116 : Jet.Dense.pack ((grid021F.drop 116).take 4) 6251 51 1 4 f14v120 = f14v116 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q116 : Jet.Dense.pack (grid021F.drop 116) 6251 51 1 4 0 = f14v116 :=
  Jet.Dense.suffix (start := 116) (count := 4) f14q120 f14p116

noncomputable def f14v112 : Nat := sevenBlock! grid021F 6251 51 1 4 112 4 f14v116

private theorem f14p112 : Jet.Dense.pack ((grid021F.drop 112).take 4) 6251 51 1 4 f14v116 = f14v112 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q112 : Jet.Dense.pack (grid021F.drop 112) 6251 51 1 4 0 = f14v112 :=
  Jet.Dense.suffix (start := 112) (count := 4) f14q116 f14p112

noncomputable def f14v108 : Nat := sevenBlock! grid021F 6251 51 1 4 108 4 f14v112

private theorem f14p108 : Jet.Dense.pack ((grid021F.drop 108).take 4) 6251 51 1 4 f14v112 = f14v108 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q108 : Jet.Dense.pack (grid021F.drop 108) 6251 51 1 4 0 = f14v108 :=
  Jet.Dense.suffix (start := 108) (count := 4) f14q112 f14p108

noncomputable def f14v104 : Nat := sevenBlock! grid021F 6251 51 1 4 104 4 f14v108

private theorem f14p104 : Jet.Dense.pack ((grid021F.drop 104).take 4) 6251 51 1 4 f14v108 = f14v104 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q104 : Jet.Dense.pack (grid021F.drop 104) 6251 51 1 4 0 = f14v104 :=
  Jet.Dense.suffix (start := 104) (count := 4) f14q108 f14p104

noncomputable def f14v100 : Nat := sevenBlock! grid021F 6251 51 1 4 100 4 f14v104

private theorem f14p100 : Jet.Dense.pack ((grid021F.drop 100).take 4) 6251 51 1 4 f14v104 = f14v100 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q100 : Jet.Dense.pack (grid021F.drop 100) 6251 51 1 4 0 = f14v100 :=
  Jet.Dense.suffix (start := 100) (count := 4) f14q104 f14p100

noncomputable def f14v96 : Nat := sevenBlock! grid021F 6251 51 1 4 96 4 f14v100

private theorem f14p96 : Jet.Dense.pack ((grid021F.drop 96).take 4) 6251 51 1 4 f14v100 = f14v96 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q96 : Jet.Dense.pack (grid021F.drop 96) 6251 51 1 4 0 = f14v96 :=
  Jet.Dense.suffix (start := 96) (count := 4) f14q100 f14p96

noncomputable def f14v92 : Nat := sevenBlock! grid021F 6251 51 1 4 92 4 f14v96

private theorem f14p92 : Jet.Dense.pack ((grid021F.drop 92).take 4) 6251 51 1 4 f14v96 = f14v92 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q92 : Jet.Dense.pack (grid021F.drop 92) 6251 51 1 4 0 = f14v92 :=
  Jet.Dense.suffix (start := 92) (count := 4) f14q96 f14p92

noncomputable def f14v88 : Nat := sevenBlock! grid021F 6251 51 1 4 88 4 f14v92

private theorem f14p88 : Jet.Dense.pack ((grid021F.drop 88).take 4) 6251 51 1 4 f14v92 = f14v88 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q88 : Jet.Dense.pack (grid021F.drop 88) 6251 51 1 4 0 = f14v88 :=
  Jet.Dense.suffix (start := 88) (count := 4) f14q92 f14p88

noncomputable def f14v84 : Nat := sevenBlock! grid021F 6251 51 1 4 84 4 f14v88

private theorem f14p84 : Jet.Dense.pack ((grid021F.drop 84).take 4) 6251 51 1 4 f14v88 = f14v84 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q84 : Jet.Dense.pack (grid021F.drop 84) 6251 51 1 4 0 = f14v84 :=
  Jet.Dense.suffix (start := 84) (count := 4) f14q88 f14p84

noncomputable def f14v80 : Nat := sevenBlock! grid021F 6251 51 1 4 80 4 f14v84

private theorem f14p80 : Jet.Dense.pack ((grid021F.drop 80).take 4) 6251 51 1 4 f14v84 = f14v80 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q80 : Jet.Dense.pack (grid021F.drop 80) 6251 51 1 4 0 = f14v80 :=
  Jet.Dense.suffix (start := 80) (count := 4) f14q84 f14p80

noncomputable def f14v76 : Nat := sevenBlock! grid021F 6251 51 1 4 76 4 f14v80

private theorem f14p76 : Jet.Dense.pack ((grid021F.drop 76).take 4) 6251 51 1 4 f14v80 = f14v76 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q76 : Jet.Dense.pack (grid021F.drop 76) 6251 51 1 4 0 = f14v76 :=
  Jet.Dense.suffix (start := 76) (count := 4) f14q80 f14p76

noncomputable def f14v72 : Nat := sevenBlock! grid021F 6251 51 1 4 72 4 f14v76

private theorem f14p72 : Jet.Dense.pack ((grid021F.drop 72).take 4) 6251 51 1 4 f14v76 = f14v72 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q72 : Jet.Dense.pack (grid021F.drop 72) 6251 51 1 4 0 = f14v72 :=
  Jet.Dense.suffix (start := 72) (count := 4) f14q76 f14p72

noncomputable def f14v68 : Nat := sevenBlock! grid021F 6251 51 1 4 68 4 f14v72

private theorem f14p68 : Jet.Dense.pack ((grid021F.drop 68).take 4) 6251 51 1 4 f14v72 = f14v68 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q68 : Jet.Dense.pack (grid021F.drop 68) 6251 51 1 4 0 = f14v68 :=
  Jet.Dense.suffix (start := 68) (count := 4) f14q72 f14p68

noncomputable def f14v64 : Nat := sevenBlock! grid021F 6251 51 1 4 64 4 f14v68

private theorem f14p64 : Jet.Dense.pack ((grid021F.drop 64).take 4) 6251 51 1 4 f14v68 = f14v64 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q64 : Jet.Dense.pack (grid021F.drop 64) 6251 51 1 4 0 = f14v64 :=
  Jet.Dense.suffix (start := 64) (count := 4) f14q68 f14p64

noncomputable def f14v60 : Nat := sevenBlock! grid021F 6251 51 1 4 60 4 f14v64

private theorem f14p60 : Jet.Dense.pack ((grid021F.drop 60).take 4) 6251 51 1 4 f14v64 = f14v60 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q60 : Jet.Dense.pack (grid021F.drop 60) 6251 51 1 4 0 = f14v60 :=
  Jet.Dense.suffix (start := 60) (count := 4) f14q64 f14p60

noncomputable def f14v56 : Nat := sevenBlock! grid021F 6251 51 1 4 56 4 f14v60

private theorem f14p56 : Jet.Dense.pack ((grid021F.drop 56).take 4) 6251 51 1 4 f14v60 = f14v56 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q56 : Jet.Dense.pack (grid021F.drop 56) 6251 51 1 4 0 = f14v56 :=
  Jet.Dense.suffix (start := 56) (count := 4) f14q60 f14p56

noncomputable def f14v52 : Nat := sevenBlock! grid021F 6251 51 1 4 52 4 f14v56

private theorem f14p52 : Jet.Dense.pack ((grid021F.drop 52).take 4) 6251 51 1 4 f14v56 = f14v52 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q52 : Jet.Dense.pack (grid021F.drop 52) 6251 51 1 4 0 = f14v52 :=
  Jet.Dense.suffix (start := 52) (count := 4) f14q56 f14p52

noncomputable def f14v48 : Nat := sevenBlock! grid021F 6251 51 1 4 48 4 f14v52

private theorem f14p48 : Jet.Dense.pack ((grid021F.drop 48).take 4) 6251 51 1 4 f14v52 = f14v48 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q48 : Jet.Dense.pack (grid021F.drop 48) 6251 51 1 4 0 = f14v48 :=
  Jet.Dense.suffix (start := 48) (count := 4) f14q52 f14p48

noncomputable def f14v44 : Nat := sevenBlock! grid021F 6251 51 1 4 44 4 f14v48

private theorem f14p44 : Jet.Dense.pack ((grid021F.drop 44).take 4) 6251 51 1 4 f14v48 = f14v44 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q44 : Jet.Dense.pack (grid021F.drop 44) 6251 51 1 4 0 = f14v44 :=
  Jet.Dense.suffix (start := 44) (count := 4) f14q48 f14p44

noncomputable def f14v40 : Nat := sevenBlock! grid021F 6251 51 1 4 40 4 f14v44

private theorem f14p40 : Jet.Dense.pack ((grid021F.drop 40).take 4) 6251 51 1 4 f14v44 = f14v40 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q40 : Jet.Dense.pack (grid021F.drop 40) 6251 51 1 4 0 = f14v40 :=
  Jet.Dense.suffix (start := 40) (count := 4) f14q44 f14p40

noncomputable def f14v36 : Nat := sevenBlock! grid021F 6251 51 1 4 36 4 f14v40

private theorem f14p36 : Jet.Dense.pack ((grid021F.drop 36).take 4) 6251 51 1 4 f14v40 = f14v36 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q36 : Jet.Dense.pack (grid021F.drop 36) 6251 51 1 4 0 = f14v36 :=
  Jet.Dense.suffix (start := 36) (count := 4) f14q40 f14p36

noncomputable def f14v32 : Nat := sevenBlock! grid021F 6251 51 1 4 32 4 f14v36

private theorem f14p32 : Jet.Dense.pack ((grid021F.drop 32).take 4) 6251 51 1 4 f14v36 = f14v32 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q32 : Jet.Dense.pack (grid021F.drop 32) 6251 51 1 4 0 = f14v32 :=
  Jet.Dense.suffix (start := 32) (count := 4) f14q36 f14p32

noncomputable def f14v28 : Nat := sevenBlock! grid021F 6251 51 1 4 28 4 f14v32

private theorem f14p28 : Jet.Dense.pack ((grid021F.drop 28).take 4) 6251 51 1 4 f14v32 = f14v28 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q28 : Jet.Dense.pack (grid021F.drop 28) 6251 51 1 4 0 = f14v28 :=
  Jet.Dense.suffix (start := 28) (count := 4) f14q32 f14p28

noncomputable def f14v24 : Nat := sevenBlock! grid021F 6251 51 1 4 24 4 f14v28

private theorem f14p24 : Jet.Dense.pack ((grid021F.drop 24).take 4) 6251 51 1 4 f14v28 = f14v24 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q24 : Jet.Dense.pack (grid021F.drop 24) 6251 51 1 4 0 = f14v24 :=
  Jet.Dense.suffix (start := 24) (count := 4) f14q28 f14p24

noncomputable def f14v20 : Nat := sevenBlock! grid021F 6251 51 1 4 20 4 f14v24

private theorem f14p20 : Jet.Dense.pack ((grid021F.drop 20).take 4) 6251 51 1 4 f14v24 = f14v20 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q20 : Jet.Dense.pack (grid021F.drop 20) 6251 51 1 4 0 = f14v20 :=
  Jet.Dense.suffix (start := 20) (count := 4) f14q24 f14p20

noncomputable def f14v16 : Nat := sevenBlock! grid021F 6251 51 1 4 16 4 f14v20

private theorem f14p16 : Jet.Dense.pack ((grid021F.drop 16).take 4) 6251 51 1 4 f14v20 = f14v16 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q16 : Jet.Dense.pack (grid021F.drop 16) 6251 51 1 4 0 = f14v16 :=
  Jet.Dense.suffix (start := 16) (count := 4) f14q20 f14p16

noncomputable def f14v12 : Nat := sevenBlock! grid021F 6251 51 1 4 12 4 f14v16

private theorem f14p12 : Jet.Dense.pack ((grid021F.drop 12).take 4) 6251 51 1 4 f14v16 = f14v12 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q12 : Jet.Dense.pack (grid021F.drop 12) 6251 51 1 4 0 = f14v12 :=
  Jet.Dense.suffix (start := 12) (count := 4) f14q16 f14p12

noncomputable def f14v8 : Nat := sevenBlock! grid021F 6251 51 1 4 8 4 f14v12

private theorem f14p8 : Jet.Dense.pack ((grid021F.drop 8).take 4) 6251 51 1 4 f14v12 = f14v8 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q8 : Jet.Dense.pack (grid021F.drop 8) 6251 51 1 4 0 = f14v8 :=
  Jet.Dense.suffix (start := 8) (count := 4) f14q12 f14p8

noncomputable def f14v4 : Nat := sevenBlock! grid021F 6251 51 1 4 4 4 f14v8

private theorem f14p4 : Jet.Dense.pack ((grid021F.drop 4).take 4) 6251 51 1 4 f14v8 = f14v4 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f14q4 : Jet.Dense.pack (grid021F.drop 4) 6251 51 1 4 0 = f14v4 :=
  Jet.Dense.suffix (start := 4) (count := 4) f14q8 f14p4

private theorem f14p0 : Jet.Dense.pack (grid021F.take 4) 6251 51 1 4 f14v4 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F14 : Jet.Dense.pack grid021F 6251 51 1 4 0 = 0 :=
  Jet.Dense.first (count := 4) f14q4 f14p0

end Erdos699.Seven
