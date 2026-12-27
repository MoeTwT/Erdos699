module

public import Erdos699.EightPoly1043Data
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Taylor conditions at first coordinates 2, 3
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.P1043Case108
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

private noncomputable def v20_104 : Nat :=
  sevenBlock! data 1934 36 2 0 104 5 0

private theorem q20_104 : Dense.pack (data.drop 104) 1934 36 2 0 0 = v20_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v20_96 : Nat :=
  sevenBlock! data 1934 36 2 0 96 8 v20_104

private theorem p20_96 :
    Dense.pack ((data.drop 96).take 8) 1934 36 2 0 v20_104 = v20_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_96 : Dense.pack (data.drop 96) 1934 36 2 0 0 = v20_96 :=
  Dense.suffix (start := 96) (count := 8) q20_104 p20_96

private noncomputable def v20_88 : Nat :=
  sevenBlock! data 1934 36 2 0 88 8 v20_96

private theorem p20_88 :
    Dense.pack ((data.drop 88).take 8) 1934 36 2 0 v20_96 = v20_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_88 : Dense.pack (data.drop 88) 1934 36 2 0 0 = v20_88 :=
  Dense.suffix (start := 88) (count := 8) q20_96 p20_88

private noncomputable def v20_80 : Nat :=
  sevenBlock! data 1934 36 2 0 80 8 v20_88

private theorem p20_80 :
    Dense.pack ((data.drop 80).take 8) 1934 36 2 0 v20_88 = v20_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_80 : Dense.pack (data.drop 80) 1934 36 2 0 0 = v20_80 :=
  Dense.suffix (start := 80) (count := 8) q20_88 p20_80

private noncomputable def v20_72 : Nat :=
  sevenBlock! data 1934 36 2 0 72 8 v20_80

private theorem p20_72 :
    Dense.pack ((data.drop 72).take 8) 1934 36 2 0 v20_80 = v20_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_72 : Dense.pack (data.drop 72) 1934 36 2 0 0 = v20_72 :=
  Dense.suffix (start := 72) (count := 8) q20_80 p20_72

private noncomputable def v20_64 : Nat :=
  sevenBlock! data 1934 36 2 0 64 8 v20_72

private theorem p20_64 :
    Dense.pack ((data.drop 64).take 8) 1934 36 2 0 v20_72 = v20_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_64 : Dense.pack (data.drop 64) 1934 36 2 0 0 = v20_64 :=
  Dense.suffix (start := 64) (count := 8) q20_72 p20_64

private noncomputable def v20_56 : Nat :=
  sevenBlock! data 1934 36 2 0 56 8 v20_64

private theorem p20_56 :
    Dense.pack ((data.drop 56).take 8) 1934 36 2 0 v20_64 = v20_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_56 : Dense.pack (data.drop 56) 1934 36 2 0 0 = v20_56 :=
  Dense.suffix (start := 56) (count := 8) q20_64 p20_56

private noncomputable def v20_48 : Nat :=
  sevenBlock! data 1934 36 2 0 48 8 v20_56

private theorem p20_48 :
    Dense.pack ((data.drop 48).take 8) 1934 36 2 0 v20_56 = v20_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_48 : Dense.pack (data.drop 48) 1934 36 2 0 0 = v20_48 :=
  Dense.suffix (start := 48) (count := 8) q20_56 p20_48

private noncomputable def v20_40 : Nat :=
  sevenBlock! data 1934 36 2 0 40 8 v20_48

private theorem p20_40 :
    Dense.pack ((data.drop 40).take 8) 1934 36 2 0 v20_48 = v20_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_40 : Dense.pack (data.drop 40) 1934 36 2 0 0 = v20_40 :=
  Dense.suffix (start := 40) (count := 8) q20_48 p20_40

private noncomputable def v20_32 : Nat :=
  sevenBlock! data 1934 36 2 0 32 8 v20_40

private theorem p20_32 :
    Dense.pack ((data.drop 32).take 8) 1934 36 2 0 v20_40 = v20_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_32 : Dense.pack (data.drop 32) 1934 36 2 0 0 = v20_32 :=
  Dense.suffix (start := 32) (count := 8) q20_40 p20_32

private noncomputable def v20_24 : Nat :=
  sevenBlock! data 1934 36 2 0 24 8 v20_32

private theorem p20_24 :
    Dense.pack ((data.drop 24).take 8) 1934 36 2 0 v20_32 = v20_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_24 : Dense.pack (data.drop 24) 1934 36 2 0 0 = v20_24 :=
  Dense.suffix (start := 24) (count := 8) q20_32 p20_24

private noncomputable def v20_16 : Nat :=
  sevenBlock! data 1934 36 2 0 16 8 v20_24

private theorem p20_16 :
    Dense.pack ((data.drop 16).take 8) 1934 36 2 0 v20_24 = v20_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_16 : Dense.pack (data.drop 16) 1934 36 2 0 0 = v20_16 :=
  Dense.suffix (start := 16) (count := 8) q20_24 p20_16

private noncomputable def v20_8 : Nat :=
  sevenBlock! data 1934 36 2 0 8 8 v20_16

private theorem p20_8 :
    Dense.pack ((data.drop 8).take 8) 1934 36 2 0 v20_16 = v20_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q20_8 : Dense.pack (data.drop 8) 1934 36 2 0 0 = v20_8 :=
  Dense.suffix (start := 8) (count := 8) q20_16 p20_8

private theorem p20_0 : Dense.pack (data.take 8) 1934 36 2 0 v20_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed20 : Dense.widePack data 1934 36 2 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q20_8 p20_0

private noncomputable def v21_104 : Nat :=
  sevenBlock! data 1934 1 2 1 104 5 0

private theorem q21_104 : Dense.pack (data.drop 104) 1934 1 2 1 0 = v21_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v21_96 : Nat :=
  sevenBlock! data 1934 1 2 1 96 8 v21_104

private theorem p21_96 :
    Dense.pack ((data.drop 96).take 8) 1934 1 2 1 v21_104 = v21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_96 : Dense.pack (data.drop 96) 1934 1 2 1 0 = v21_96 :=
  Dense.suffix (start := 96) (count := 8) q21_104 p21_96

private noncomputable def v21_88 : Nat :=
  sevenBlock! data 1934 1 2 1 88 8 v21_96

private theorem p21_88 :
    Dense.pack ((data.drop 88).take 8) 1934 1 2 1 v21_96 = v21_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_88 : Dense.pack (data.drop 88) 1934 1 2 1 0 = v21_88 :=
  Dense.suffix (start := 88) (count := 8) q21_96 p21_88

private noncomputable def v21_80 : Nat :=
  sevenBlock! data 1934 1 2 1 80 8 v21_88

private theorem p21_80 :
    Dense.pack ((data.drop 80).take 8) 1934 1 2 1 v21_88 = v21_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_80 : Dense.pack (data.drop 80) 1934 1 2 1 0 = v21_80 :=
  Dense.suffix (start := 80) (count := 8) q21_88 p21_80

private noncomputable def v21_72 : Nat :=
  sevenBlock! data 1934 1 2 1 72 8 v21_80

private theorem p21_72 :
    Dense.pack ((data.drop 72).take 8) 1934 1 2 1 v21_80 = v21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_72 : Dense.pack (data.drop 72) 1934 1 2 1 0 = v21_72 :=
  Dense.suffix (start := 72) (count := 8) q21_80 p21_72

private noncomputable def v21_64 : Nat :=
  sevenBlock! data 1934 1 2 1 64 8 v21_72

private theorem p21_64 :
    Dense.pack ((data.drop 64).take 8) 1934 1 2 1 v21_72 = v21_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_64 : Dense.pack (data.drop 64) 1934 1 2 1 0 = v21_64 :=
  Dense.suffix (start := 64) (count := 8) q21_72 p21_64

private noncomputable def v21_56 : Nat :=
  sevenBlock! data 1934 1 2 1 56 8 v21_64

private theorem p21_56 :
    Dense.pack ((data.drop 56).take 8) 1934 1 2 1 v21_64 = v21_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_56 : Dense.pack (data.drop 56) 1934 1 2 1 0 = v21_56 :=
  Dense.suffix (start := 56) (count := 8) q21_64 p21_56

private noncomputable def v21_48 : Nat :=
  sevenBlock! data 1934 1 2 1 48 8 v21_56

private theorem p21_48 :
    Dense.pack ((data.drop 48).take 8) 1934 1 2 1 v21_56 = v21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_48 : Dense.pack (data.drop 48) 1934 1 2 1 0 = v21_48 :=
  Dense.suffix (start := 48) (count := 8) q21_56 p21_48

private noncomputable def v21_40 : Nat :=
  sevenBlock! data 1934 1 2 1 40 8 v21_48

private theorem p21_40 :
    Dense.pack ((data.drop 40).take 8) 1934 1 2 1 v21_48 = v21_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_40 : Dense.pack (data.drop 40) 1934 1 2 1 0 = v21_40 :=
  Dense.suffix (start := 40) (count := 8) q21_48 p21_40

private noncomputable def v21_32 : Nat :=
  sevenBlock! data 1934 1 2 1 32 8 v21_40

private theorem p21_32 :
    Dense.pack ((data.drop 32).take 8) 1934 1 2 1 v21_40 = v21_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_32 : Dense.pack (data.drop 32) 1934 1 2 1 0 = v21_32 :=
  Dense.suffix (start := 32) (count := 8) q21_40 p21_32

private noncomputable def v21_24 : Nat :=
  sevenBlock! data 1934 1 2 1 24 8 v21_32

private theorem p21_24 :
    Dense.pack ((data.drop 24).take 8) 1934 1 2 1 v21_32 = v21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_24 : Dense.pack (data.drop 24) 1934 1 2 1 0 = v21_24 :=
  Dense.suffix (start := 24) (count := 8) q21_32 p21_24

private noncomputable def v21_16 : Nat :=
  sevenBlock! data 1934 1 2 1 16 8 v21_24

private theorem p21_16 :
    Dense.pack ((data.drop 16).take 8) 1934 1 2 1 v21_24 = v21_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_16 : Dense.pack (data.drop 16) 1934 1 2 1 0 = v21_16 :=
  Dense.suffix (start := 16) (count := 8) q21_24 p21_16

private noncomputable def v21_8 : Nat :=
  sevenBlock! data 1934 1 2 1 8 8 v21_16

private theorem p21_8 :
    Dense.pack ((data.drop 8).take 8) 1934 1 2 1 v21_16 = v21_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q21_8 : Dense.pack (data.drop 8) 1934 1 2 1 0 = v21_8 :=
  Dense.suffix (start := 8) (count := 8) q21_16 p21_8

private theorem p21_0 : Dense.pack (data.take 8) 1934 1 2 1 v21_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed21 : Dense.widePack data 1934 1 2 1 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q21_8 p21_0

private noncomputable def v22_104 : Nat :=
  sevenBlock! data 1934 8 2 2 104 5 0

private theorem q22_104 : Dense.pack (data.drop 104) 1934 8 2 2 0 = v22_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v22_96 : Nat :=
  sevenBlock! data 1934 8 2 2 96 8 v22_104

private theorem p22_96 :
    Dense.pack ((data.drop 96).take 8) 1934 8 2 2 v22_104 = v22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_96 : Dense.pack (data.drop 96) 1934 8 2 2 0 = v22_96 :=
  Dense.suffix (start := 96) (count := 8) q22_104 p22_96

private noncomputable def v22_88 : Nat :=
  sevenBlock! data 1934 8 2 2 88 8 v22_96

private theorem p22_88 :
    Dense.pack ((data.drop 88).take 8) 1934 8 2 2 v22_96 = v22_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_88 : Dense.pack (data.drop 88) 1934 8 2 2 0 = v22_88 :=
  Dense.suffix (start := 88) (count := 8) q22_96 p22_88

private noncomputable def v22_80 : Nat :=
  sevenBlock! data 1934 8 2 2 80 8 v22_88

private theorem p22_80 :
    Dense.pack ((data.drop 80).take 8) 1934 8 2 2 v22_88 = v22_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_80 : Dense.pack (data.drop 80) 1934 8 2 2 0 = v22_80 :=
  Dense.suffix (start := 80) (count := 8) q22_88 p22_80

private noncomputable def v22_72 : Nat :=
  sevenBlock! data 1934 8 2 2 72 8 v22_80

private theorem p22_72 :
    Dense.pack ((data.drop 72).take 8) 1934 8 2 2 v22_80 = v22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_72 : Dense.pack (data.drop 72) 1934 8 2 2 0 = v22_72 :=
  Dense.suffix (start := 72) (count := 8) q22_80 p22_72

private noncomputable def v22_64 : Nat :=
  sevenBlock! data 1934 8 2 2 64 8 v22_72

private theorem p22_64 :
    Dense.pack ((data.drop 64).take 8) 1934 8 2 2 v22_72 = v22_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_64 : Dense.pack (data.drop 64) 1934 8 2 2 0 = v22_64 :=
  Dense.suffix (start := 64) (count := 8) q22_72 p22_64

private noncomputable def v22_56 : Nat :=
  sevenBlock! data 1934 8 2 2 56 8 v22_64

private theorem p22_56 :
    Dense.pack ((data.drop 56).take 8) 1934 8 2 2 v22_64 = v22_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_56 : Dense.pack (data.drop 56) 1934 8 2 2 0 = v22_56 :=
  Dense.suffix (start := 56) (count := 8) q22_64 p22_56

private noncomputable def v22_48 : Nat :=
  sevenBlock! data 1934 8 2 2 48 8 v22_56

private theorem p22_48 :
    Dense.pack ((data.drop 48).take 8) 1934 8 2 2 v22_56 = v22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_48 : Dense.pack (data.drop 48) 1934 8 2 2 0 = v22_48 :=
  Dense.suffix (start := 48) (count := 8) q22_56 p22_48

private noncomputable def v22_40 : Nat :=
  sevenBlock! data 1934 8 2 2 40 8 v22_48

private theorem p22_40 :
    Dense.pack ((data.drop 40).take 8) 1934 8 2 2 v22_48 = v22_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_40 : Dense.pack (data.drop 40) 1934 8 2 2 0 = v22_40 :=
  Dense.suffix (start := 40) (count := 8) q22_48 p22_40

private noncomputable def v22_32 : Nat :=
  sevenBlock! data 1934 8 2 2 32 8 v22_40

private theorem p22_32 :
    Dense.pack ((data.drop 32).take 8) 1934 8 2 2 v22_40 = v22_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_32 : Dense.pack (data.drop 32) 1934 8 2 2 0 = v22_32 :=
  Dense.suffix (start := 32) (count := 8) q22_40 p22_32

private noncomputable def v22_24 : Nat :=
  sevenBlock! data 1934 8 2 2 24 8 v22_32

private theorem p22_24 :
    Dense.pack ((data.drop 24).take 8) 1934 8 2 2 v22_32 = v22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_24 : Dense.pack (data.drop 24) 1934 8 2 2 0 = v22_24 :=
  Dense.suffix (start := 24) (count := 8) q22_32 p22_24

private noncomputable def v22_16 : Nat :=
  sevenBlock! data 1934 8 2 2 16 8 v22_24

private theorem p22_16 :
    Dense.pack ((data.drop 16).take 8) 1934 8 2 2 v22_24 = v22_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_16 : Dense.pack (data.drop 16) 1934 8 2 2 0 = v22_16 :=
  Dense.suffix (start := 16) (count := 8) q22_24 p22_16

private noncomputable def v22_8 : Nat :=
  sevenBlock! data 1934 8 2 2 8 8 v22_16

private theorem p22_8 :
    Dense.pack ((data.drop 8).take 8) 1934 8 2 2 v22_16 = v22_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q22_8 : Dense.pack (data.drop 8) 1934 8 2 2 0 = v22_8 :=
  Dense.suffix (start := 8) (count := 8) q22_16 p22_8

private theorem p22_0 : Dense.pack (data.take 8) 1934 8 2 2 v22_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed22 : Dense.widePack data 1934 8 2 2 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q22_8 p22_0

private noncomputable def v23_104 : Nat :=
  sevenBlock! data 1934 24 2 3 104 5 0

private theorem q23_104 : Dense.pack (data.drop 104) 1934 24 2 3 0 = v23_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v23_96 : Nat :=
  sevenBlock! data 1934 24 2 3 96 8 v23_104

private theorem p23_96 :
    Dense.pack ((data.drop 96).take 8) 1934 24 2 3 v23_104 = v23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_96 : Dense.pack (data.drop 96) 1934 24 2 3 0 = v23_96 :=
  Dense.suffix (start := 96) (count := 8) q23_104 p23_96

private noncomputable def v23_88 : Nat :=
  sevenBlock! data 1934 24 2 3 88 8 v23_96

private theorem p23_88 :
    Dense.pack ((data.drop 88).take 8) 1934 24 2 3 v23_96 = v23_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_88 : Dense.pack (data.drop 88) 1934 24 2 3 0 = v23_88 :=
  Dense.suffix (start := 88) (count := 8) q23_96 p23_88

private noncomputable def v23_80 : Nat :=
  sevenBlock! data 1934 24 2 3 80 8 v23_88

private theorem p23_80 :
    Dense.pack ((data.drop 80).take 8) 1934 24 2 3 v23_88 = v23_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_80 : Dense.pack (data.drop 80) 1934 24 2 3 0 = v23_80 :=
  Dense.suffix (start := 80) (count := 8) q23_88 p23_80

private noncomputable def v23_72 : Nat :=
  sevenBlock! data 1934 24 2 3 72 8 v23_80

private theorem p23_72 :
    Dense.pack ((data.drop 72).take 8) 1934 24 2 3 v23_80 = v23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_72 : Dense.pack (data.drop 72) 1934 24 2 3 0 = v23_72 :=
  Dense.suffix (start := 72) (count := 8) q23_80 p23_72

private noncomputable def v23_64 : Nat :=
  sevenBlock! data 1934 24 2 3 64 8 v23_72

private theorem p23_64 :
    Dense.pack ((data.drop 64).take 8) 1934 24 2 3 v23_72 = v23_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_64 : Dense.pack (data.drop 64) 1934 24 2 3 0 = v23_64 :=
  Dense.suffix (start := 64) (count := 8) q23_72 p23_64

private noncomputable def v23_56 : Nat :=
  sevenBlock! data 1934 24 2 3 56 8 v23_64

private theorem p23_56 :
    Dense.pack ((data.drop 56).take 8) 1934 24 2 3 v23_64 = v23_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_56 : Dense.pack (data.drop 56) 1934 24 2 3 0 = v23_56 :=
  Dense.suffix (start := 56) (count := 8) q23_64 p23_56

private noncomputable def v23_48 : Nat :=
  sevenBlock! data 1934 24 2 3 48 8 v23_56

private theorem p23_48 :
    Dense.pack ((data.drop 48).take 8) 1934 24 2 3 v23_56 = v23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_48 : Dense.pack (data.drop 48) 1934 24 2 3 0 = v23_48 :=
  Dense.suffix (start := 48) (count := 8) q23_56 p23_48

private noncomputable def v23_40 : Nat :=
  sevenBlock! data 1934 24 2 3 40 8 v23_48

private theorem p23_40 :
    Dense.pack ((data.drop 40).take 8) 1934 24 2 3 v23_48 = v23_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_40 : Dense.pack (data.drop 40) 1934 24 2 3 0 = v23_40 :=
  Dense.suffix (start := 40) (count := 8) q23_48 p23_40

private noncomputable def v23_32 : Nat :=
  sevenBlock! data 1934 24 2 3 32 8 v23_40

private theorem p23_32 :
    Dense.pack ((data.drop 32).take 8) 1934 24 2 3 v23_40 = v23_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_32 : Dense.pack (data.drop 32) 1934 24 2 3 0 = v23_32 :=
  Dense.suffix (start := 32) (count := 8) q23_40 p23_32

private noncomputable def v23_24 : Nat :=
  sevenBlock! data 1934 24 2 3 24 8 v23_32

private theorem p23_24 :
    Dense.pack ((data.drop 24).take 8) 1934 24 2 3 v23_32 = v23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_24 : Dense.pack (data.drop 24) 1934 24 2 3 0 = v23_24 :=
  Dense.suffix (start := 24) (count := 8) q23_32 p23_24

private noncomputable def v23_16 : Nat :=
  sevenBlock! data 1934 24 2 3 16 8 v23_24

private theorem p23_16 :
    Dense.pack ((data.drop 16).take 8) 1934 24 2 3 v23_24 = v23_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_16 : Dense.pack (data.drop 16) 1934 24 2 3 0 = v23_16 :=
  Dense.suffix (start := 16) (count := 8) q23_24 p23_16

private noncomputable def v23_8 : Nat :=
  sevenBlock! data 1934 24 2 3 8 8 v23_16

private theorem p23_8 :
    Dense.pack ((data.drop 8).take 8) 1934 24 2 3 v23_16 = v23_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q23_8 : Dense.pack (data.drop 8) 1934 24 2 3 0 = v23_8 :=
  Dense.suffix (start := 8) (count := 8) q23_16 p23_8

private theorem p23_0 : Dense.pack (data.take 8) 1934 24 2 3 v23_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed23 : Dense.widePack data 1934 24 2 3 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q23_8 p23_0

private noncomputable def v24_104 : Nat :=
  sevenBlock! data 1934 19 2 4 104 5 0

private theorem q24_104 : Dense.pack (data.drop 104) 1934 19 2 4 0 = v24_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v24_96 : Nat :=
  sevenBlock! data 1934 19 2 4 96 8 v24_104

private theorem p24_96 :
    Dense.pack ((data.drop 96).take 8) 1934 19 2 4 v24_104 = v24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_96 : Dense.pack (data.drop 96) 1934 19 2 4 0 = v24_96 :=
  Dense.suffix (start := 96) (count := 8) q24_104 p24_96

private noncomputable def v24_88 : Nat :=
  sevenBlock! data 1934 19 2 4 88 8 v24_96

private theorem p24_88 :
    Dense.pack ((data.drop 88).take 8) 1934 19 2 4 v24_96 = v24_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_88 : Dense.pack (data.drop 88) 1934 19 2 4 0 = v24_88 :=
  Dense.suffix (start := 88) (count := 8) q24_96 p24_88

private noncomputable def v24_80 : Nat :=
  sevenBlock! data 1934 19 2 4 80 8 v24_88

private theorem p24_80 :
    Dense.pack ((data.drop 80).take 8) 1934 19 2 4 v24_88 = v24_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_80 : Dense.pack (data.drop 80) 1934 19 2 4 0 = v24_80 :=
  Dense.suffix (start := 80) (count := 8) q24_88 p24_80

private noncomputable def v24_72 : Nat :=
  sevenBlock! data 1934 19 2 4 72 8 v24_80

private theorem p24_72 :
    Dense.pack ((data.drop 72).take 8) 1934 19 2 4 v24_80 = v24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_72 : Dense.pack (data.drop 72) 1934 19 2 4 0 = v24_72 :=
  Dense.suffix (start := 72) (count := 8) q24_80 p24_72

private noncomputable def v24_64 : Nat :=
  sevenBlock! data 1934 19 2 4 64 8 v24_72

private theorem p24_64 :
    Dense.pack ((data.drop 64).take 8) 1934 19 2 4 v24_72 = v24_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_64 : Dense.pack (data.drop 64) 1934 19 2 4 0 = v24_64 :=
  Dense.suffix (start := 64) (count := 8) q24_72 p24_64

private noncomputable def v24_56 : Nat :=
  sevenBlock! data 1934 19 2 4 56 8 v24_64

private theorem p24_56 :
    Dense.pack ((data.drop 56).take 8) 1934 19 2 4 v24_64 = v24_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_56 : Dense.pack (data.drop 56) 1934 19 2 4 0 = v24_56 :=
  Dense.suffix (start := 56) (count := 8) q24_64 p24_56

private noncomputable def v24_48 : Nat :=
  sevenBlock! data 1934 19 2 4 48 8 v24_56

private theorem p24_48 :
    Dense.pack ((data.drop 48).take 8) 1934 19 2 4 v24_56 = v24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_48 : Dense.pack (data.drop 48) 1934 19 2 4 0 = v24_48 :=
  Dense.suffix (start := 48) (count := 8) q24_56 p24_48

private noncomputable def v24_40 : Nat :=
  sevenBlock! data 1934 19 2 4 40 8 v24_48

private theorem p24_40 :
    Dense.pack ((data.drop 40).take 8) 1934 19 2 4 v24_48 = v24_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_40 : Dense.pack (data.drop 40) 1934 19 2 4 0 = v24_40 :=
  Dense.suffix (start := 40) (count := 8) q24_48 p24_40

private noncomputable def v24_32 : Nat :=
  sevenBlock! data 1934 19 2 4 32 8 v24_40

private theorem p24_32 :
    Dense.pack ((data.drop 32).take 8) 1934 19 2 4 v24_40 = v24_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_32 : Dense.pack (data.drop 32) 1934 19 2 4 0 = v24_32 :=
  Dense.suffix (start := 32) (count := 8) q24_40 p24_32

private noncomputable def v24_24 : Nat :=
  sevenBlock! data 1934 19 2 4 24 8 v24_32

private theorem p24_24 :
    Dense.pack ((data.drop 24).take 8) 1934 19 2 4 v24_32 = v24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_24 : Dense.pack (data.drop 24) 1934 19 2 4 0 = v24_24 :=
  Dense.suffix (start := 24) (count := 8) q24_32 p24_24

private noncomputable def v24_16 : Nat :=
  sevenBlock! data 1934 19 2 4 16 8 v24_24

private theorem p24_16 :
    Dense.pack ((data.drop 16).take 8) 1934 19 2 4 v24_24 = v24_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_16 : Dense.pack (data.drop 16) 1934 19 2 4 0 = v24_16 :=
  Dense.suffix (start := 16) (count := 8) q24_24 p24_16

private noncomputable def v24_8 : Nat :=
  sevenBlock! data 1934 19 2 4 8 8 v24_16

private theorem p24_8 :
    Dense.pack ((data.drop 8).take 8) 1934 19 2 4 v24_16 = v24_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q24_8 : Dense.pack (data.drop 8) 1934 19 2 4 0 = v24_8 :=
  Dense.suffix (start := 8) (count := 8) q24_16 p24_8

private theorem p24_0 : Dense.pack (data.take 8) 1934 19 2 4 v24_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed24 : Dense.widePack data 1934 19 2 4 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q24_8 p24_0

private noncomputable def v25_104 : Nat :=
  sevenBlock! data 1934 15 2 5 104 5 0

private theorem q25_104 : Dense.pack (data.drop 104) 1934 15 2 5 0 = v25_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v25_96 : Nat :=
  sevenBlock! data 1934 15 2 5 96 8 v25_104

private theorem p25_96 :
    Dense.pack ((data.drop 96).take 8) 1934 15 2 5 v25_104 = v25_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_96 : Dense.pack (data.drop 96) 1934 15 2 5 0 = v25_96 :=
  Dense.suffix (start := 96) (count := 8) q25_104 p25_96

private noncomputable def v25_88 : Nat :=
  sevenBlock! data 1934 15 2 5 88 8 v25_96

private theorem p25_88 :
    Dense.pack ((data.drop 88).take 8) 1934 15 2 5 v25_96 = v25_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_88 : Dense.pack (data.drop 88) 1934 15 2 5 0 = v25_88 :=
  Dense.suffix (start := 88) (count := 8) q25_96 p25_88

private noncomputable def v25_80 : Nat :=
  sevenBlock! data 1934 15 2 5 80 8 v25_88

private theorem p25_80 :
    Dense.pack ((data.drop 80).take 8) 1934 15 2 5 v25_88 = v25_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_80 : Dense.pack (data.drop 80) 1934 15 2 5 0 = v25_80 :=
  Dense.suffix (start := 80) (count := 8) q25_88 p25_80

private noncomputable def v25_72 : Nat :=
  sevenBlock! data 1934 15 2 5 72 8 v25_80

private theorem p25_72 :
    Dense.pack ((data.drop 72).take 8) 1934 15 2 5 v25_80 = v25_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_72 : Dense.pack (data.drop 72) 1934 15 2 5 0 = v25_72 :=
  Dense.suffix (start := 72) (count := 8) q25_80 p25_72

private noncomputable def v25_64 : Nat :=
  sevenBlock! data 1934 15 2 5 64 8 v25_72

private theorem p25_64 :
    Dense.pack ((data.drop 64).take 8) 1934 15 2 5 v25_72 = v25_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_64 : Dense.pack (data.drop 64) 1934 15 2 5 0 = v25_64 :=
  Dense.suffix (start := 64) (count := 8) q25_72 p25_64

private noncomputable def v25_56 : Nat :=
  sevenBlock! data 1934 15 2 5 56 8 v25_64

private theorem p25_56 :
    Dense.pack ((data.drop 56).take 8) 1934 15 2 5 v25_64 = v25_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_56 : Dense.pack (data.drop 56) 1934 15 2 5 0 = v25_56 :=
  Dense.suffix (start := 56) (count := 8) q25_64 p25_56

private noncomputable def v25_48 : Nat :=
  sevenBlock! data 1934 15 2 5 48 8 v25_56

private theorem p25_48 :
    Dense.pack ((data.drop 48).take 8) 1934 15 2 5 v25_56 = v25_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_48 : Dense.pack (data.drop 48) 1934 15 2 5 0 = v25_48 :=
  Dense.suffix (start := 48) (count := 8) q25_56 p25_48

private noncomputable def v25_40 : Nat :=
  sevenBlock! data 1934 15 2 5 40 8 v25_48

private theorem p25_40 :
    Dense.pack ((data.drop 40).take 8) 1934 15 2 5 v25_48 = v25_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_40 : Dense.pack (data.drop 40) 1934 15 2 5 0 = v25_40 :=
  Dense.suffix (start := 40) (count := 8) q25_48 p25_40

private noncomputable def v25_32 : Nat :=
  sevenBlock! data 1934 15 2 5 32 8 v25_40

private theorem p25_32 :
    Dense.pack ((data.drop 32).take 8) 1934 15 2 5 v25_40 = v25_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_32 : Dense.pack (data.drop 32) 1934 15 2 5 0 = v25_32 :=
  Dense.suffix (start := 32) (count := 8) q25_40 p25_32

private noncomputable def v25_24 : Nat :=
  sevenBlock! data 1934 15 2 5 24 8 v25_32

private theorem p25_24 :
    Dense.pack ((data.drop 24).take 8) 1934 15 2 5 v25_32 = v25_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_24 : Dense.pack (data.drop 24) 1934 15 2 5 0 = v25_24 :=
  Dense.suffix (start := 24) (count := 8) q25_32 p25_24

private noncomputable def v25_16 : Nat :=
  sevenBlock! data 1934 15 2 5 16 8 v25_24

private theorem p25_16 :
    Dense.pack ((data.drop 16).take 8) 1934 15 2 5 v25_24 = v25_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_16 : Dense.pack (data.drop 16) 1934 15 2 5 0 = v25_16 :=
  Dense.suffix (start := 16) (count := 8) q25_24 p25_16

private noncomputable def v25_8 : Nat :=
  sevenBlock! data 1934 15 2 5 8 8 v25_16

private theorem p25_8 :
    Dense.pack ((data.drop 8).take 8) 1934 15 2 5 v25_16 = v25_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q25_8 : Dense.pack (data.drop 8) 1934 15 2 5 0 = v25_8 :=
  Dense.suffix (start := 8) (count := 8) q25_16 p25_8

private theorem p25_0 : Dense.pack (data.take 8) 1934 15 2 5 v25_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed25 : Dense.widePack data 1934 15 2 5 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q25_8 p25_0

private noncomputable def v30_104 : Nat :=
  sevenBlock! data 1934 7 3 0 104 5 0

private theorem q30_104 : Dense.pack (data.drop 104) 1934 7 3 0 0 = v30_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v30_96 : Nat :=
  sevenBlock! data 1934 7 3 0 96 8 v30_104

private theorem p30_96 :
    Dense.pack ((data.drop 96).take 8) 1934 7 3 0 v30_104 = v30_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_96 : Dense.pack (data.drop 96) 1934 7 3 0 0 = v30_96 :=
  Dense.suffix (start := 96) (count := 8) q30_104 p30_96

private noncomputable def v30_88 : Nat :=
  sevenBlock! data 1934 7 3 0 88 8 v30_96

private theorem p30_88 :
    Dense.pack ((data.drop 88).take 8) 1934 7 3 0 v30_96 = v30_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_88 : Dense.pack (data.drop 88) 1934 7 3 0 0 = v30_88 :=
  Dense.suffix (start := 88) (count := 8) q30_96 p30_88

private noncomputable def v30_80 : Nat :=
  sevenBlock! data 1934 7 3 0 80 8 v30_88

private theorem p30_80 :
    Dense.pack ((data.drop 80).take 8) 1934 7 3 0 v30_88 = v30_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_80 : Dense.pack (data.drop 80) 1934 7 3 0 0 = v30_80 :=
  Dense.suffix (start := 80) (count := 8) q30_88 p30_80

private noncomputable def v30_72 : Nat :=
  sevenBlock! data 1934 7 3 0 72 8 v30_80

private theorem p30_72 :
    Dense.pack ((data.drop 72).take 8) 1934 7 3 0 v30_80 = v30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_72 : Dense.pack (data.drop 72) 1934 7 3 0 0 = v30_72 :=
  Dense.suffix (start := 72) (count := 8) q30_80 p30_72

private noncomputable def v30_64 : Nat :=
  sevenBlock! data 1934 7 3 0 64 8 v30_72

private theorem p30_64 :
    Dense.pack ((data.drop 64).take 8) 1934 7 3 0 v30_72 = v30_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_64 : Dense.pack (data.drop 64) 1934 7 3 0 0 = v30_64 :=
  Dense.suffix (start := 64) (count := 8) q30_72 p30_64

private noncomputable def v30_56 : Nat :=
  sevenBlock! data 1934 7 3 0 56 8 v30_64

private theorem p30_56 :
    Dense.pack ((data.drop 56).take 8) 1934 7 3 0 v30_64 = v30_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_56 : Dense.pack (data.drop 56) 1934 7 3 0 0 = v30_56 :=
  Dense.suffix (start := 56) (count := 8) q30_64 p30_56

private noncomputable def v30_48 : Nat :=
  sevenBlock! data 1934 7 3 0 48 8 v30_56

private theorem p30_48 :
    Dense.pack ((data.drop 48).take 8) 1934 7 3 0 v30_56 = v30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_48 : Dense.pack (data.drop 48) 1934 7 3 0 0 = v30_48 :=
  Dense.suffix (start := 48) (count := 8) q30_56 p30_48

private noncomputable def v30_40 : Nat :=
  sevenBlock! data 1934 7 3 0 40 8 v30_48

private theorem p30_40 :
    Dense.pack ((data.drop 40).take 8) 1934 7 3 0 v30_48 = v30_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_40 : Dense.pack (data.drop 40) 1934 7 3 0 0 = v30_40 :=
  Dense.suffix (start := 40) (count := 8) q30_48 p30_40

private noncomputable def v30_32 : Nat :=
  sevenBlock! data 1934 7 3 0 32 8 v30_40

private theorem p30_32 :
    Dense.pack ((data.drop 32).take 8) 1934 7 3 0 v30_40 = v30_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_32 : Dense.pack (data.drop 32) 1934 7 3 0 0 = v30_32 :=
  Dense.suffix (start := 32) (count := 8) q30_40 p30_32

private noncomputable def v30_24 : Nat :=
  sevenBlock! data 1934 7 3 0 24 8 v30_32

private theorem p30_24 :
    Dense.pack ((data.drop 24).take 8) 1934 7 3 0 v30_32 = v30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_24 : Dense.pack (data.drop 24) 1934 7 3 0 0 = v30_24 :=
  Dense.suffix (start := 24) (count := 8) q30_32 p30_24

private noncomputable def v30_16 : Nat :=
  sevenBlock! data 1934 7 3 0 16 8 v30_24

private theorem p30_16 :
    Dense.pack ((data.drop 16).take 8) 1934 7 3 0 v30_24 = v30_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_16 : Dense.pack (data.drop 16) 1934 7 3 0 0 = v30_16 :=
  Dense.suffix (start := 16) (count := 8) q30_24 p30_16

private noncomputable def v30_8 : Nat :=
  sevenBlock! data 1934 7 3 0 8 8 v30_16

private theorem p30_8 :
    Dense.pack ((data.drop 8).take 8) 1934 7 3 0 v30_16 = v30_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_8 : Dense.pack (data.drop 8) 1934 7 3 0 0 = v30_8 :=
  Dense.suffix (start := 8) (count := 8) q30_16 p30_8

private theorem p30_0 : Dense.pack (data.take 8) 1934 7 3 0 v30_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed30 : Dense.widePack data 1934 7 3 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q30_8 p30_0

private noncomputable def v31_104 : Nat :=
  sevenBlock! data 1934 13 3 1 104 5 0

private theorem q31_104 : Dense.pack (data.drop 104) 1934 13 3 1 0 = v31_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v31_96 : Nat :=
  sevenBlock! data 1934 13 3 1 96 8 v31_104

private theorem p31_96 :
    Dense.pack ((data.drop 96).take 8) 1934 13 3 1 v31_104 = v31_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_96 : Dense.pack (data.drop 96) 1934 13 3 1 0 = v31_96 :=
  Dense.suffix (start := 96) (count := 8) q31_104 p31_96

private noncomputable def v31_88 : Nat :=
  sevenBlock! data 1934 13 3 1 88 8 v31_96

private theorem p31_88 :
    Dense.pack ((data.drop 88).take 8) 1934 13 3 1 v31_96 = v31_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_88 : Dense.pack (data.drop 88) 1934 13 3 1 0 = v31_88 :=
  Dense.suffix (start := 88) (count := 8) q31_96 p31_88

private noncomputable def v31_80 : Nat :=
  sevenBlock! data 1934 13 3 1 80 8 v31_88

private theorem p31_80 :
    Dense.pack ((data.drop 80).take 8) 1934 13 3 1 v31_88 = v31_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_80 : Dense.pack (data.drop 80) 1934 13 3 1 0 = v31_80 :=
  Dense.suffix (start := 80) (count := 8) q31_88 p31_80

private noncomputable def v31_72 : Nat :=
  sevenBlock! data 1934 13 3 1 72 8 v31_80

private theorem p31_72 :
    Dense.pack ((data.drop 72).take 8) 1934 13 3 1 v31_80 = v31_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_72 : Dense.pack (data.drop 72) 1934 13 3 1 0 = v31_72 :=
  Dense.suffix (start := 72) (count := 8) q31_80 p31_72

private noncomputable def v31_64 : Nat :=
  sevenBlock! data 1934 13 3 1 64 8 v31_72

private theorem p31_64 :
    Dense.pack ((data.drop 64).take 8) 1934 13 3 1 v31_72 = v31_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_64 : Dense.pack (data.drop 64) 1934 13 3 1 0 = v31_64 :=
  Dense.suffix (start := 64) (count := 8) q31_72 p31_64

private noncomputable def v31_56 : Nat :=
  sevenBlock! data 1934 13 3 1 56 8 v31_64

private theorem p31_56 :
    Dense.pack ((data.drop 56).take 8) 1934 13 3 1 v31_64 = v31_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_56 : Dense.pack (data.drop 56) 1934 13 3 1 0 = v31_56 :=
  Dense.suffix (start := 56) (count := 8) q31_64 p31_56

private noncomputable def v31_48 : Nat :=
  sevenBlock! data 1934 13 3 1 48 8 v31_56

private theorem p31_48 :
    Dense.pack ((data.drop 48).take 8) 1934 13 3 1 v31_56 = v31_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_48 : Dense.pack (data.drop 48) 1934 13 3 1 0 = v31_48 :=
  Dense.suffix (start := 48) (count := 8) q31_56 p31_48

private noncomputable def v31_40 : Nat :=
  sevenBlock! data 1934 13 3 1 40 8 v31_48

private theorem p31_40 :
    Dense.pack ((data.drop 40).take 8) 1934 13 3 1 v31_48 = v31_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_40 : Dense.pack (data.drop 40) 1934 13 3 1 0 = v31_40 :=
  Dense.suffix (start := 40) (count := 8) q31_48 p31_40

private noncomputable def v31_32 : Nat :=
  sevenBlock! data 1934 13 3 1 32 8 v31_40

private theorem p31_32 :
    Dense.pack ((data.drop 32).take 8) 1934 13 3 1 v31_40 = v31_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_32 : Dense.pack (data.drop 32) 1934 13 3 1 0 = v31_32 :=
  Dense.suffix (start := 32) (count := 8) q31_40 p31_32

private noncomputable def v31_24 : Nat :=
  sevenBlock! data 1934 13 3 1 24 8 v31_32

private theorem p31_24 :
    Dense.pack ((data.drop 24).take 8) 1934 13 3 1 v31_32 = v31_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_24 : Dense.pack (data.drop 24) 1934 13 3 1 0 = v31_24 :=
  Dense.suffix (start := 24) (count := 8) q31_32 p31_24

private noncomputable def v31_16 : Nat :=
  sevenBlock! data 1934 13 3 1 16 8 v31_24

private theorem p31_16 :
    Dense.pack ((data.drop 16).take 8) 1934 13 3 1 v31_24 = v31_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_16 : Dense.pack (data.drop 16) 1934 13 3 1 0 = v31_16 :=
  Dense.suffix (start := 16) (count := 8) q31_24 p31_16

private noncomputable def v31_8 : Nat :=
  sevenBlock! data 1934 13 3 1 8 8 v31_16

private theorem p31_8 :
    Dense.pack ((data.drop 8).take 8) 1934 13 3 1 v31_16 = v31_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_8 : Dense.pack (data.drop 8) 1934 13 3 1 0 = v31_8 :=
  Dense.suffix (start := 8) (count := 8) q31_16 p31_8

private theorem p31_0 : Dense.pack (data.take 8) 1934 13 3 1 v31_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed31 : Dense.widePack data 1934 13 3 1 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q31_8 p31_0

private noncomputable def v32_104 : Nat :=
  sevenBlock! data 1934 24 3 2 104 5 0

private theorem q32_104 : Dense.pack (data.drop 104) 1934 24 3 2 0 = v32_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v32_96 : Nat :=
  sevenBlock! data 1934 24 3 2 96 8 v32_104

private theorem p32_96 :
    Dense.pack ((data.drop 96).take 8) 1934 24 3 2 v32_104 = v32_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_96 : Dense.pack (data.drop 96) 1934 24 3 2 0 = v32_96 :=
  Dense.suffix (start := 96) (count := 8) q32_104 p32_96

private noncomputable def v32_88 : Nat :=
  sevenBlock! data 1934 24 3 2 88 8 v32_96

private theorem p32_88 :
    Dense.pack ((data.drop 88).take 8) 1934 24 3 2 v32_96 = v32_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_88 : Dense.pack (data.drop 88) 1934 24 3 2 0 = v32_88 :=
  Dense.suffix (start := 88) (count := 8) q32_96 p32_88

private noncomputable def v32_80 : Nat :=
  sevenBlock! data 1934 24 3 2 80 8 v32_88

private theorem p32_80 :
    Dense.pack ((data.drop 80).take 8) 1934 24 3 2 v32_88 = v32_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_80 : Dense.pack (data.drop 80) 1934 24 3 2 0 = v32_80 :=
  Dense.suffix (start := 80) (count := 8) q32_88 p32_80

private noncomputable def v32_72 : Nat :=
  sevenBlock! data 1934 24 3 2 72 8 v32_80

private theorem p32_72 :
    Dense.pack ((data.drop 72).take 8) 1934 24 3 2 v32_80 = v32_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_72 : Dense.pack (data.drop 72) 1934 24 3 2 0 = v32_72 :=
  Dense.suffix (start := 72) (count := 8) q32_80 p32_72

private noncomputable def v32_64 : Nat :=
  sevenBlock! data 1934 24 3 2 64 8 v32_72

private theorem p32_64 :
    Dense.pack ((data.drop 64).take 8) 1934 24 3 2 v32_72 = v32_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_64 : Dense.pack (data.drop 64) 1934 24 3 2 0 = v32_64 :=
  Dense.suffix (start := 64) (count := 8) q32_72 p32_64

private noncomputable def v32_56 : Nat :=
  sevenBlock! data 1934 24 3 2 56 8 v32_64

private theorem p32_56 :
    Dense.pack ((data.drop 56).take 8) 1934 24 3 2 v32_64 = v32_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_56 : Dense.pack (data.drop 56) 1934 24 3 2 0 = v32_56 :=
  Dense.suffix (start := 56) (count := 8) q32_64 p32_56

private noncomputable def v32_48 : Nat :=
  sevenBlock! data 1934 24 3 2 48 8 v32_56

private theorem p32_48 :
    Dense.pack ((data.drop 48).take 8) 1934 24 3 2 v32_56 = v32_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_48 : Dense.pack (data.drop 48) 1934 24 3 2 0 = v32_48 :=
  Dense.suffix (start := 48) (count := 8) q32_56 p32_48

private noncomputable def v32_40 : Nat :=
  sevenBlock! data 1934 24 3 2 40 8 v32_48

private theorem p32_40 :
    Dense.pack ((data.drop 40).take 8) 1934 24 3 2 v32_48 = v32_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_40 : Dense.pack (data.drop 40) 1934 24 3 2 0 = v32_40 :=
  Dense.suffix (start := 40) (count := 8) q32_48 p32_40

private noncomputable def v32_32 : Nat :=
  sevenBlock! data 1934 24 3 2 32 8 v32_40

private theorem p32_32 :
    Dense.pack ((data.drop 32).take 8) 1934 24 3 2 v32_40 = v32_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_32 : Dense.pack (data.drop 32) 1934 24 3 2 0 = v32_32 :=
  Dense.suffix (start := 32) (count := 8) q32_40 p32_32

private noncomputable def v32_24 : Nat :=
  sevenBlock! data 1934 24 3 2 24 8 v32_32

private theorem p32_24 :
    Dense.pack ((data.drop 24).take 8) 1934 24 3 2 v32_32 = v32_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_24 : Dense.pack (data.drop 24) 1934 24 3 2 0 = v32_24 :=
  Dense.suffix (start := 24) (count := 8) q32_32 p32_24

private noncomputable def v32_16 : Nat :=
  sevenBlock! data 1934 24 3 2 16 8 v32_24

private theorem p32_16 :
    Dense.pack ((data.drop 16).take 8) 1934 24 3 2 v32_24 = v32_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_16 : Dense.pack (data.drop 16) 1934 24 3 2 0 = v32_16 :=
  Dense.suffix (start := 16) (count := 8) q32_24 p32_16

private noncomputable def v32_8 : Nat :=
  sevenBlock! data 1934 24 3 2 8 8 v32_16

private theorem p32_8 :
    Dense.pack ((data.drop 8).take 8) 1934 24 3 2 v32_16 = v32_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_8 : Dense.pack (data.drop 8) 1934 24 3 2 0 = v32_8 :=
  Dense.suffix (start := 8) (count := 8) q32_16 p32_8

private theorem p32_0 : Dense.pack (data.take 8) 1934 24 3 2 v32_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed32 : Dense.widePack data 1934 24 3 2 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q32_8 p32_0

private noncomputable def v33_104 : Nat :=
  sevenBlock! data 1934 31 3 3 104 5 0

private theorem q33_104 : Dense.pack (data.drop 104) 1934 31 3 3 0 = v33_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v33_96 : Nat :=
  sevenBlock! data 1934 31 3 3 96 8 v33_104

private theorem p33_96 :
    Dense.pack ((data.drop 96).take 8) 1934 31 3 3 v33_104 = v33_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_96 : Dense.pack (data.drop 96) 1934 31 3 3 0 = v33_96 :=
  Dense.suffix (start := 96) (count := 8) q33_104 p33_96

private noncomputable def v33_88 : Nat :=
  sevenBlock! data 1934 31 3 3 88 8 v33_96

private theorem p33_88 :
    Dense.pack ((data.drop 88).take 8) 1934 31 3 3 v33_96 = v33_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_88 : Dense.pack (data.drop 88) 1934 31 3 3 0 = v33_88 :=
  Dense.suffix (start := 88) (count := 8) q33_96 p33_88

private noncomputable def v33_80 : Nat :=
  sevenBlock! data 1934 31 3 3 80 8 v33_88

private theorem p33_80 :
    Dense.pack ((data.drop 80).take 8) 1934 31 3 3 v33_88 = v33_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_80 : Dense.pack (data.drop 80) 1934 31 3 3 0 = v33_80 :=
  Dense.suffix (start := 80) (count := 8) q33_88 p33_80

private noncomputable def v33_72 : Nat :=
  sevenBlock! data 1934 31 3 3 72 8 v33_80

private theorem p33_72 :
    Dense.pack ((data.drop 72).take 8) 1934 31 3 3 v33_80 = v33_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_72 : Dense.pack (data.drop 72) 1934 31 3 3 0 = v33_72 :=
  Dense.suffix (start := 72) (count := 8) q33_80 p33_72

private noncomputable def v33_64 : Nat :=
  sevenBlock! data 1934 31 3 3 64 8 v33_72

private theorem p33_64 :
    Dense.pack ((data.drop 64).take 8) 1934 31 3 3 v33_72 = v33_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_64 : Dense.pack (data.drop 64) 1934 31 3 3 0 = v33_64 :=
  Dense.suffix (start := 64) (count := 8) q33_72 p33_64

private noncomputable def v33_56 : Nat :=
  sevenBlock! data 1934 31 3 3 56 8 v33_64

private theorem p33_56 :
    Dense.pack ((data.drop 56).take 8) 1934 31 3 3 v33_64 = v33_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_56 : Dense.pack (data.drop 56) 1934 31 3 3 0 = v33_56 :=
  Dense.suffix (start := 56) (count := 8) q33_64 p33_56

private noncomputable def v33_48 : Nat :=
  sevenBlock! data 1934 31 3 3 48 8 v33_56

private theorem p33_48 :
    Dense.pack ((data.drop 48).take 8) 1934 31 3 3 v33_56 = v33_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_48 : Dense.pack (data.drop 48) 1934 31 3 3 0 = v33_48 :=
  Dense.suffix (start := 48) (count := 8) q33_56 p33_48

private noncomputable def v33_40 : Nat :=
  sevenBlock! data 1934 31 3 3 40 8 v33_48

private theorem p33_40 :
    Dense.pack ((data.drop 40).take 8) 1934 31 3 3 v33_48 = v33_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_40 : Dense.pack (data.drop 40) 1934 31 3 3 0 = v33_40 :=
  Dense.suffix (start := 40) (count := 8) q33_48 p33_40

private noncomputable def v33_32 : Nat :=
  sevenBlock! data 1934 31 3 3 32 8 v33_40

private theorem p33_32 :
    Dense.pack ((data.drop 32).take 8) 1934 31 3 3 v33_40 = v33_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_32 : Dense.pack (data.drop 32) 1934 31 3 3 0 = v33_32 :=
  Dense.suffix (start := 32) (count := 8) q33_40 p33_32

private noncomputable def v33_24 : Nat :=
  sevenBlock! data 1934 31 3 3 24 8 v33_32

private theorem p33_24 :
    Dense.pack ((data.drop 24).take 8) 1934 31 3 3 v33_32 = v33_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_24 : Dense.pack (data.drop 24) 1934 31 3 3 0 = v33_24 :=
  Dense.suffix (start := 24) (count := 8) q33_32 p33_24

private noncomputable def v33_16 : Nat :=
  sevenBlock! data 1934 31 3 3 16 8 v33_24

private theorem p33_16 :
    Dense.pack ((data.drop 16).take 8) 1934 31 3 3 v33_24 = v33_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_16 : Dense.pack (data.drop 16) 1934 31 3 3 0 = v33_16 :=
  Dense.suffix (start := 16) (count := 8) q33_24 p33_16

private noncomputable def v33_8 : Nat :=
  sevenBlock! data 1934 31 3 3 8 8 v33_16

private theorem p33_8 :
    Dense.pack ((data.drop 8).take 8) 1934 31 3 3 v33_16 = v33_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_8 : Dense.pack (data.drop 8) 1934 31 3 3 0 = v33_8 :=
  Dense.suffix (start := 8) (count := 8) q33_16 p33_8

private theorem p33_0 : Dense.pack (data.take 8) 1934 31 3 3 v33_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed33 : Dense.widePack data 1934 31 3 3 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q33_8 p33_0

private noncomputable def v34_104 : Nat :=
  sevenBlock! data 1934 27 3 4 104 5 0

private theorem q34_104 : Dense.pack (data.drop 104) 1934 27 3 4 0 = v34_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v34_96 : Nat :=
  sevenBlock! data 1934 27 3 4 96 8 v34_104

private theorem p34_96 :
    Dense.pack ((data.drop 96).take 8) 1934 27 3 4 v34_104 = v34_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_96 : Dense.pack (data.drop 96) 1934 27 3 4 0 = v34_96 :=
  Dense.suffix (start := 96) (count := 8) q34_104 p34_96

private noncomputable def v34_88 : Nat :=
  sevenBlock! data 1934 27 3 4 88 8 v34_96

private theorem p34_88 :
    Dense.pack ((data.drop 88).take 8) 1934 27 3 4 v34_96 = v34_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_88 : Dense.pack (data.drop 88) 1934 27 3 4 0 = v34_88 :=
  Dense.suffix (start := 88) (count := 8) q34_96 p34_88

private noncomputable def v34_80 : Nat :=
  sevenBlock! data 1934 27 3 4 80 8 v34_88

private theorem p34_80 :
    Dense.pack ((data.drop 80).take 8) 1934 27 3 4 v34_88 = v34_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_80 : Dense.pack (data.drop 80) 1934 27 3 4 0 = v34_80 :=
  Dense.suffix (start := 80) (count := 8) q34_88 p34_80

private noncomputable def v34_72 : Nat :=
  sevenBlock! data 1934 27 3 4 72 8 v34_80

private theorem p34_72 :
    Dense.pack ((data.drop 72).take 8) 1934 27 3 4 v34_80 = v34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_72 : Dense.pack (data.drop 72) 1934 27 3 4 0 = v34_72 :=
  Dense.suffix (start := 72) (count := 8) q34_80 p34_72

private noncomputable def v34_64 : Nat :=
  sevenBlock! data 1934 27 3 4 64 8 v34_72

private theorem p34_64 :
    Dense.pack ((data.drop 64).take 8) 1934 27 3 4 v34_72 = v34_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_64 : Dense.pack (data.drop 64) 1934 27 3 4 0 = v34_64 :=
  Dense.suffix (start := 64) (count := 8) q34_72 p34_64

private noncomputable def v34_56 : Nat :=
  sevenBlock! data 1934 27 3 4 56 8 v34_64

private theorem p34_56 :
    Dense.pack ((data.drop 56).take 8) 1934 27 3 4 v34_64 = v34_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_56 : Dense.pack (data.drop 56) 1934 27 3 4 0 = v34_56 :=
  Dense.suffix (start := 56) (count := 8) q34_64 p34_56

private noncomputable def v34_48 : Nat :=
  sevenBlock! data 1934 27 3 4 48 8 v34_56

private theorem p34_48 :
    Dense.pack ((data.drop 48).take 8) 1934 27 3 4 v34_56 = v34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_48 : Dense.pack (data.drop 48) 1934 27 3 4 0 = v34_48 :=
  Dense.suffix (start := 48) (count := 8) q34_56 p34_48

private noncomputable def v34_40 : Nat :=
  sevenBlock! data 1934 27 3 4 40 8 v34_48

private theorem p34_40 :
    Dense.pack ((data.drop 40).take 8) 1934 27 3 4 v34_48 = v34_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_40 : Dense.pack (data.drop 40) 1934 27 3 4 0 = v34_40 :=
  Dense.suffix (start := 40) (count := 8) q34_48 p34_40

private noncomputable def v34_32 : Nat :=
  sevenBlock! data 1934 27 3 4 32 8 v34_40

private theorem p34_32 :
    Dense.pack ((data.drop 32).take 8) 1934 27 3 4 v34_40 = v34_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_32 : Dense.pack (data.drop 32) 1934 27 3 4 0 = v34_32 :=
  Dense.suffix (start := 32) (count := 8) q34_40 p34_32

private noncomputable def v34_24 : Nat :=
  sevenBlock! data 1934 27 3 4 24 8 v34_32

private theorem p34_24 :
    Dense.pack ((data.drop 24).take 8) 1934 27 3 4 v34_32 = v34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_24 : Dense.pack (data.drop 24) 1934 27 3 4 0 = v34_24 :=
  Dense.suffix (start := 24) (count := 8) q34_32 p34_24

private noncomputable def v34_16 : Nat :=
  sevenBlock! data 1934 27 3 4 16 8 v34_24

private theorem p34_16 :
    Dense.pack ((data.drop 16).take 8) 1934 27 3 4 v34_24 = v34_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_16 : Dense.pack (data.drop 16) 1934 27 3 4 0 = v34_16 :=
  Dense.suffix (start := 16) (count := 8) q34_24 p34_16

private noncomputable def v34_8 : Nat :=
  sevenBlock! data 1934 27 3 4 8 8 v34_16

private theorem p34_8 :
    Dense.pack ((data.drop 8).take 8) 1934 27 3 4 v34_16 = v34_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_8 : Dense.pack (data.drop 8) 1934 27 3 4 0 = v34_8 :=
  Dense.suffix (start := 8) (count := 8) q34_16 p34_8

private theorem p34_0 : Dense.pack (data.take 8) 1934 27 3 4 v34_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed34 : Dense.widePack data 1934 27 3 4 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q34_8 p34_0

end Erdos699.Peaks.Eight.P1043Case108
