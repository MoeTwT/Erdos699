module

public import Erdos699.SevenJet021FValues
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide
public import Erdos699.SevenJet021F13P0

/-!
# Packed row check for the polynomial at peak positions 0, 2, 1
-/

@[expose] public section
namespace Erdos699.Seven

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

noncomputable def f13v120 : Nat := sevenBlock! grid021F 6251 52 1 3 120 4 f13v124

private theorem f13p120 : Jet.Dense.pack ((grid021F.drop 120).take 4) 6251 52 1 3 f13v124 = f13v120 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q120 : Jet.Dense.pack (grid021F.drop 120) 6251 52 1 3 0 = f13v120 :=
  Jet.Dense.suffix (start := 120) (count := 4) f13q124 f13p120

noncomputable def f13v116 : Nat := sevenBlock! grid021F 6251 52 1 3 116 4 f13v120

private theorem f13p116 : Jet.Dense.pack ((grid021F.drop 116).take 4) 6251 52 1 3 f13v120 = f13v116 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q116 : Jet.Dense.pack (grid021F.drop 116) 6251 52 1 3 0 = f13v116 :=
  Jet.Dense.suffix (start := 116) (count := 4) f13q120 f13p116

noncomputable def f13v112 : Nat := sevenBlock! grid021F 6251 52 1 3 112 4 f13v116

private theorem f13p112 : Jet.Dense.pack ((grid021F.drop 112).take 4) 6251 52 1 3 f13v116 = f13v112 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q112 : Jet.Dense.pack (grid021F.drop 112) 6251 52 1 3 0 = f13v112 :=
  Jet.Dense.suffix (start := 112) (count := 4) f13q116 f13p112

noncomputable def f13v108 : Nat := sevenBlock! grid021F 6251 52 1 3 108 4 f13v112

private theorem f13p108 : Jet.Dense.pack ((grid021F.drop 108).take 4) 6251 52 1 3 f13v112 = f13v108 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q108 : Jet.Dense.pack (grid021F.drop 108) 6251 52 1 3 0 = f13v108 :=
  Jet.Dense.suffix (start := 108) (count := 4) f13q112 f13p108

noncomputable def f13v104 : Nat := sevenBlock! grid021F 6251 52 1 3 104 4 f13v108

private theorem f13p104 : Jet.Dense.pack ((grid021F.drop 104).take 4) 6251 52 1 3 f13v108 = f13v104 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q104 : Jet.Dense.pack (grid021F.drop 104) 6251 52 1 3 0 = f13v104 :=
  Jet.Dense.suffix (start := 104) (count := 4) f13q108 f13p104

noncomputable def f13v100 : Nat := sevenBlock! grid021F 6251 52 1 3 100 4 f13v104

private theorem f13p100 : Jet.Dense.pack ((grid021F.drop 100).take 4) 6251 52 1 3 f13v104 = f13v100 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q100 : Jet.Dense.pack (grid021F.drop 100) 6251 52 1 3 0 = f13v100 :=
  Jet.Dense.suffix (start := 100) (count := 4) f13q104 f13p100

noncomputable def f13v96 : Nat := sevenBlock! grid021F 6251 52 1 3 96 4 f13v100

private theorem f13p96 : Jet.Dense.pack ((grid021F.drop 96).take 4) 6251 52 1 3 f13v100 = f13v96 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q96 : Jet.Dense.pack (grid021F.drop 96) 6251 52 1 3 0 = f13v96 :=
  Jet.Dense.suffix (start := 96) (count := 4) f13q100 f13p96

noncomputable def f13v92 : Nat := sevenBlock! grid021F 6251 52 1 3 92 4 f13v96

private theorem f13p92 : Jet.Dense.pack ((grid021F.drop 92).take 4) 6251 52 1 3 f13v96 = f13v92 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q92 : Jet.Dense.pack (grid021F.drop 92) 6251 52 1 3 0 = f13v92 :=
  Jet.Dense.suffix (start := 92) (count := 4) f13q96 f13p92

noncomputable def f13v88 : Nat := sevenBlock! grid021F 6251 52 1 3 88 4 f13v92

private theorem f13p88 : Jet.Dense.pack ((grid021F.drop 88).take 4) 6251 52 1 3 f13v92 = f13v88 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q88 : Jet.Dense.pack (grid021F.drop 88) 6251 52 1 3 0 = f13v88 :=
  Jet.Dense.suffix (start := 88) (count := 4) f13q92 f13p88

noncomputable def f13v84 : Nat := sevenBlock! grid021F 6251 52 1 3 84 4 f13v88

private theorem f13p84 : Jet.Dense.pack ((grid021F.drop 84).take 4) 6251 52 1 3 f13v88 = f13v84 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q84 : Jet.Dense.pack (grid021F.drop 84) 6251 52 1 3 0 = f13v84 :=
  Jet.Dense.suffix (start := 84) (count := 4) f13q88 f13p84

noncomputable def f13v80 : Nat := sevenBlock! grid021F 6251 52 1 3 80 4 f13v84

private theorem f13p80 : Jet.Dense.pack ((grid021F.drop 80).take 4) 6251 52 1 3 f13v84 = f13v80 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q80 : Jet.Dense.pack (grid021F.drop 80) 6251 52 1 3 0 = f13v80 :=
  Jet.Dense.suffix (start := 80) (count := 4) f13q84 f13p80

noncomputable def f13v76 : Nat := sevenBlock! grid021F 6251 52 1 3 76 4 f13v80

private theorem f13p76 : Jet.Dense.pack ((grid021F.drop 76).take 4) 6251 52 1 3 f13v80 = f13v76 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q76 : Jet.Dense.pack (grid021F.drop 76) 6251 52 1 3 0 = f13v76 :=
  Jet.Dense.suffix (start := 76) (count := 4) f13q80 f13p76

noncomputable def f13v72 : Nat := sevenBlock! grid021F 6251 52 1 3 72 4 f13v76

private theorem f13p72 : Jet.Dense.pack ((grid021F.drop 72).take 4) 6251 52 1 3 f13v76 = f13v72 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q72 : Jet.Dense.pack (grid021F.drop 72) 6251 52 1 3 0 = f13v72 :=
  Jet.Dense.suffix (start := 72) (count := 4) f13q76 f13p72

noncomputable def f13v68 : Nat := sevenBlock! grid021F 6251 52 1 3 68 4 f13v72

private theorem f13p68 : Jet.Dense.pack ((grid021F.drop 68).take 4) 6251 52 1 3 f13v72 = f13v68 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q68 : Jet.Dense.pack (grid021F.drop 68) 6251 52 1 3 0 = f13v68 :=
  Jet.Dense.suffix (start := 68) (count := 4) f13q72 f13p68

noncomputable def f13v64 : Nat := sevenBlock! grid021F 6251 52 1 3 64 4 f13v68

private theorem f13p64 : Jet.Dense.pack ((grid021F.drop 64).take 4) 6251 52 1 3 f13v68 = f13v64 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q64 : Jet.Dense.pack (grid021F.drop 64) 6251 52 1 3 0 = f13v64 :=
  Jet.Dense.suffix (start := 64) (count := 4) f13q68 f13p64

noncomputable def f13v60 : Nat := sevenBlock! grid021F 6251 52 1 3 60 4 f13v64

private theorem f13p60 : Jet.Dense.pack ((grid021F.drop 60).take 4) 6251 52 1 3 f13v64 = f13v60 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q60 : Jet.Dense.pack (grid021F.drop 60) 6251 52 1 3 0 = f13v60 :=
  Jet.Dense.suffix (start := 60) (count := 4) f13q64 f13p60

noncomputable def f13v56 : Nat := sevenBlock! grid021F 6251 52 1 3 56 4 f13v60

private theorem f13p56 : Jet.Dense.pack ((grid021F.drop 56).take 4) 6251 52 1 3 f13v60 = f13v56 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q56 : Jet.Dense.pack (grid021F.drop 56) 6251 52 1 3 0 = f13v56 :=
  Jet.Dense.suffix (start := 56) (count := 4) f13q60 f13p56

noncomputable def f13v52 : Nat := sevenBlock! grid021F 6251 52 1 3 52 4 f13v56

private theorem f13p52 : Jet.Dense.pack ((grid021F.drop 52).take 4) 6251 52 1 3 f13v56 = f13v52 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q52 : Jet.Dense.pack (grid021F.drop 52) 6251 52 1 3 0 = f13v52 :=
  Jet.Dense.suffix (start := 52) (count := 4) f13q56 f13p52

noncomputable def f13v48 : Nat := sevenBlock! grid021F 6251 52 1 3 48 4 f13v52

private theorem f13p48 : Jet.Dense.pack ((grid021F.drop 48).take 4) 6251 52 1 3 f13v52 = f13v48 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q48 : Jet.Dense.pack (grid021F.drop 48) 6251 52 1 3 0 = f13v48 :=
  Jet.Dense.suffix (start := 48) (count := 4) f13q52 f13p48

noncomputable def f13v44 : Nat := sevenBlock! grid021F 6251 52 1 3 44 4 f13v48

private theorem f13p44 : Jet.Dense.pack ((grid021F.drop 44).take 4) 6251 52 1 3 f13v48 = f13v44 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q44 : Jet.Dense.pack (grid021F.drop 44) 6251 52 1 3 0 = f13v44 :=
  Jet.Dense.suffix (start := 44) (count := 4) f13q48 f13p44

noncomputable def f13v40 : Nat := sevenBlock! grid021F 6251 52 1 3 40 4 f13v44

private theorem f13p40 : Jet.Dense.pack ((grid021F.drop 40).take 4) 6251 52 1 3 f13v44 = f13v40 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q40 : Jet.Dense.pack (grid021F.drop 40) 6251 52 1 3 0 = f13v40 :=
  Jet.Dense.suffix (start := 40) (count := 4) f13q44 f13p40

noncomputable def f13v36 : Nat := sevenBlock! grid021F 6251 52 1 3 36 4 f13v40

private theorem f13p36 : Jet.Dense.pack ((grid021F.drop 36).take 4) 6251 52 1 3 f13v40 = f13v36 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q36 : Jet.Dense.pack (grid021F.drop 36) 6251 52 1 3 0 = f13v36 :=
  Jet.Dense.suffix (start := 36) (count := 4) f13q40 f13p36

noncomputable def f13v32 : Nat := sevenBlock! grid021F 6251 52 1 3 32 4 f13v36

private theorem f13p32 : Jet.Dense.pack ((grid021F.drop 32).take 4) 6251 52 1 3 f13v36 = f13v32 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q32 : Jet.Dense.pack (grid021F.drop 32) 6251 52 1 3 0 = f13v32 :=
  Jet.Dense.suffix (start := 32) (count := 4) f13q36 f13p32

noncomputable def f13v28 : Nat := sevenBlock! grid021F 6251 52 1 3 28 4 f13v32

private theorem f13p28 : Jet.Dense.pack ((grid021F.drop 28).take 4) 6251 52 1 3 f13v32 = f13v28 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q28 : Jet.Dense.pack (grid021F.drop 28) 6251 52 1 3 0 = f13v28 :=
  Jet.Dense.suffix (start := 28) (count := 4) f13q32 f13p28

noncomputable def f13v24 : Nat := sevenBlock! grid021F 6251 52 1 3 24 4 f13v28

private theorem f13p24 : Jet.Dense.pack ((grid021F.drop 24).take 4) 6251 52 1 3 f13v28 = f13v24 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q24 : Jet.Dense.pack (grid021F.drop 24) 6251 52 1 3 0 = f13v24 :=
  Jet.Dense.suffix (start := 24) (count := 4) f13q28 f13p24

noncomputable def f13v20 : Nat := sevenBlock! grid021F 6251 52 1 3 20 4 f13v24

private theorem f13p20 : Jet.Dense.pack ((grid021F.drop 20).take 4) 6251 52 1 3 f13v24 = f13v20 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q20 : Jet.Dense.pack (grid021F.drop 20) 6251 52 1 3 0 = f13v20 :=
  Jet.Dense.suffix (start := 20) (count := 4) f13q24 f13p20

noncomputable def f13v16 : Nat := sevenBlock! grid021F 6251 52 1 3 16 4 f13v20

private theorem f13p16 : Jet.Dense.pack ((grid021F.drop 16).take 4) 6251 52 1 3 f13v20 = f13v16 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q16 : Jet.Dense.pack (grid021F.drop 16) 6251 52 1 3 0 = f13v16 :=
  Jet.Dense.suffix (start := 16) (count := 4) f13q20 f13p16

noncomputable def f13v12 : Nat := sevenBlock! grid021F 6251 52 1 3 12 4 f13v16

private theorem f13p12 : Jet.Dense.pack ((grid021F.drop 12).take 4) 6251 52 1 3 f13v16 = f13v12 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q12 : Jet.Dense.pack (grid021F.drop 12) 6251 52 1 3 0 = f13v12 :=
  Jet.Dense.suffix (start := 12) (count := 4) f13q16 f13p12

noncomputable def f13v8 : Nat := sevenBlock! grid021F 6251 52 1 3 8 4 f13v12

private theorem f13p8 : Jet.Dense.pack ((grid021F.drop 8).take 4) 6251 52 1 3 f13v12 = f13v8 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q8 : Jet.Dense.pack (grid021F.drop 8) 6251 52 1 3 0 = f13v8 :=
  Jet.Dense.suffix (start := 8) (count := 4) f13q12 f13p8

noncomputable def f13v4 : Nat := sevenBlock! grid021F 6251 52 1 3 4 4 f13v8

private theorem f13p4 : Jet.Dense.pack ((grid021F.drop 4).take 4) 6251 52 1 3 f13v8 = f13v4 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

private theorem f13q4 : Jet.Dense.pack (grid021F.drop 4) 6251 52 1 3 0 = f13v4 :=
  Jet.Dense.suffix (start := 4) (count := 4) f13q8 f13p4

private theorem f13p0 : Jet.Dense.pack (grid021F.take 4) 6251 52 1 3 f13v4 = 0 := by
  rw [← Jet.Dense.widePack_eq]
  decide +kernel

theorem packed021F13 : Jet.Dense.pack grid021F 6251 52 1 3 0 = 0 :=
  Jet.Dense.first (count := 4) f13q4 f13p0

end Erdos699.Seven
