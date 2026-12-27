module

public import Erdos699.EightPoly1043Data
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Taylor conditions at first coordinates 4, 5, 6, 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.P1043Case108
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

private noncomputable def v40_104 : Nat :=
  sevenBlock! data 1934 7 4 0 104 5 0

private theorem q40_104 : Dense.pack (data.drop 104) 1934 7 4 0 0 = v40_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v40_96 : Nat :=
  sevenBlock! data 1934 7 4 0 96 8 v40_104

private theorem p40_96 :
    Dense.pack ((data.drop 96).take 8) 1934 7 4 0 v40_104 = v40_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_96 : Dense.pack (data.drop 96) 1934 7 4 0 0 = v40_96 :=
  Dense.suffix (start := 96) (count := 8) q40_104 p40_96

private noncomputable def v40_88 : Nat :=
  sevenBlock! data 1934 7 4 0 88 8 v40_96

private theorem p40_88 :
    Dense.pack ((data.drop 88).take 8) 1934 7 4 0 v40_96 = v40_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_88 : Dense.pack (data.drop 88) 1934 7 4 0 0 = v40_88 :=
  Dense.suffix (start := 88) (count := 8) q40_96 p40_88

private noncomputable def v40_80 : Nat :=
  sevenBlock! data 1934 7 4 0 80 8 v40_88

private theorem p40_80 :
    Dense.pack ((data.drop 80).take 8) 1934 7 4 0 v40_88 = v40_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_80 : Dense.pack (data.drop 80) 1934 7 4 0 0 = v40_80 :=
  Dense.suffix (start := 80) (count := 8) q40_88 p40_80

private noncomputable def v40_72 : Nat :=
  sevenBlock! data 1934 7 4 0 72 8 v40_80

private theorem p40_72 :
    Dense.pack ((data.drop 72).take 8) 1934 7 4 0 v40_80 = v40_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_72 : Dense.pack (data.drop 72) 1934 7 4 0 0 = v40_72 :=
  Dense.suffix (start := 72) (count := 8) q40_80 p40_72

private noncomputable def v40_64 : Nat :=
  sevenBlock! data 1934 7 4 0 64 8 v40_72

private theorem p40_64 :
    Dense.pack ((data.drop 64).take 8) 1934 7 4 0 v40_72 = v40_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_64 : Dense.pack (data.drop 64) 1934 7 4 0 0 = v40_64 :=
  Dense.suffix (start := 64) (count := 8) q40_72 p40_64

private noncomputable def v40_56 : Nat :=
  sevenBlock! data 1934 7 4 0 56 8 v40_64

private theorem p40_56 :
    Dense.pack ((data.drop 56).take 8) 1934 7 4 0 v40_64 = v40_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_56 : Dense.pack (data.drop 56) 1934 7 4 0 0 = v40_56 :=
  Dense.suffix (start := 56) (count := 8) q40_64 p40_56

private noncomputable def v40_48 : Nat :=
  sevenBlock! data 1934 7 4 0 48 8 v40_56

private theorem p40_48 :
    Dense.pack ((data.drop 48).take 8) 1934 7 4 0 v40_56 = v40_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_48 : Dense.pack (data.drop 48) 1934 7 4 0 0 = v40_48 :=
  Dense.suffix (start := 48) (count := 8) q40_56 p40_48

private noncomputable def v40_40 : Nat :=
  sevenBlock! data 1934 7 4 0 40 8 v40_48

private theorem p40_40 :
    Dense.pack ((data.drop 40).take 8) 1934 7 4 0 v40_48 = v40_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_40 : Dense.pack (data.drop 40) 1934 7 4 0 0 = v40_40 :=
  Dense.suffix (start := 40) (count := 8) q40_48 p40_40

private noncomputable def v40_32 : Nat :=
  sevenBlock! data 1934 7 4 0 32 8 v40_40

private theorem p40_32 :
    Dense.pack ((data.drop 32).take 8) 1934 7 4 0 v40_40 = v40_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_32 : Dense.pack (data.drop 32) 1934 7 4 0 0 = v40_32 :=
  Dense.suffix (start := 32) (count := 8) q40_40 p40_32

private noncomputable def v40_24 : Nat :=
  sevenBlock! data 1934 7 4 0 24 8 v40_32

private theorem p40_24 :
    Dense.pack ((data.drop 24).take 8) 1934 7 4 0 v40_32 = v40_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_24 : Dense.pack (data.drop 24) 1934 7 4 0 0 = v40_24 :=
  Dense.suffix (start := 24) (count := 8) q40_32 p40_24

private noncomputable def v40_16 : Nat :=
  sevenBlock! data 1934 7 4 0 16 8 v40_24

private theorem p40_16 :
    Dense.pack ((data.drop 16).take 8) 1934 7 4 0 v40_24 = v40_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_16 : Dense.pack (data.drop 16) 1934 7 4 0 0 = v40_16 :=
  Dense.suffix (start := 16) (count := 8) q40_24 p40_16

private noncomputable def v40_8 : Nat :=
  sevenBlock! data 1934 7 4 0 8 8 v40_16

private theorem p40_8 :
    Dense.pack ((data.drop 8).take 8) 1934 7 4 0 v40_16 = v40_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_8 : Dense.pack (data.drop 8) 1934 7 4 0 0 = v40_8 :=
  Dense.suffix (start := 8) (count := 8) q40_16 p40_8

private theorem p40_0 : Dense.pack (data.take 8) 1934 7 4 0 v40_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed40 : Dense.widePack data 1934 7 4 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q40_8 p40_0

private noncomputable def v41_104 : Nat :=
  sevenBlock! data 1934 17 4 1 104 5 0

private theorem q41_104 : Dense.pack (data.drop 104) 1934 17 4 1 0 = v41_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v41_96 : Nat :=
  sevenBlock! data 1934 17 4 1 96 8 v41_104

private theorem p41_96 :
    Dense.pack ((data.drop 96).take 8) 1934 17 4 1 v41_104 = v41_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_96 : Dense.pack (data.drop 96) 1934 17 4 1 0 = v41_96 :=
  Dense.suffix (start := 96) (count := 8) q41_104 p41_96

private noncomputable def v41_88 : Nat :=
  sevenBlock! data 1934 17 4 1 88 8 v41_96

private theorem p41_88 :
    Dense.pack ((data.drop 88).take 8) 1934 17 4 1 v41_96 = v41_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_88 : Dense.pack (data.drop 88) 1934 17 4 1 0 = v41_88 :=
  Dense.suffix (start := 88) (count := 8) q41_96 p41_88

private noncomputable def v41_80 : Nat :=
  sevenBlock! data 1934 17 4 1 80 8 v41_88

private theorem p41_80 :
    Dense.pack ((data.drop 80).take 8) 1934 17 4 1 v41_88 = v41_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_80 : Dense.pack (data.drop 80) 1934 17 4 1 0 = v41_80 :=
  Dense.suffix (start := 80) (count := 8) q41_88 p41_80

private noncomputable def v41_72 : Nat :=
  sevenBlock! data 1934 17 4 1 72 8 v41_80

private theorem p41_72 :
    Dense.pack ((data.drop 72).take 8) 1934 17 4 1 v41_80 = v41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_72 : Dense.pack (data.drop 72) 1934 17 4 1 0 = v41_72 :=
  Dense.suffix (start := 72) (count := 8) q41_80 p41_72

private noncomputable def v41_64 : Nat :=
  sevenBlock! data 1934 17 4 1 64 8 v41_72

private theorem p41_64 :
    Dense.pack ((data.drop 64).take 8) 1934 17 4 1 v41_72 = v41_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_64 : Dense.pack (data.drop 64) 1934 17 4 1 0 = v41_64 :=
  Dense.suffix (start := 64) (count := 8) q41_72 p41_64

private noncomputable def v41_56 : Nat :=
  sevenBlock! data 1934 17 4 1 56 8 v41_64

private theorem p41_56 :
    Dense.pack ((data.drop 56).take 8) 1934 17 4 1 v41_64 = v41_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_56 : Dense.pack (data.drop 56) 1934 17 4 1 0 = v41_56 :=
  Dense.suffix (start := 56) (count := 8) q41_64 p41_56

private noncomputable def v41_48 : Nat :=
  sevenBlock! data 1934 17 4 1 48 8 v41_56

private theorem p41_48 :
    Dense.pack ((data.drop 48).take 8) 1934 17 4 1 v41_56 = v41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_48 : Dense.pack (data.drop 48) 1934 17 4 1 0 = v41_48 :=
  Dense.suffix (start := 48) (count := 8) q41_56 p41_48

private noncomputable def v41_40 : Nat :=
  sevenBlock! data 1934 17 4 1 40 8 v41_48

private theorem p41_40 :
    Dense.pack ((data.drop 40).take 8) 1934 17 4 1 v41_48 = v41_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_40 : Dense.pack (data.drop 40) 1934 17 4 1 0 = v41_40 :=
  Dense.suffix (start := 40) (count := 8) q41_48 p41_40

private noncomputable def v41_32 : Nat :=
  sevenBlock! data 1934 17 4 1 32 8 v41_40

private theorem p41_32 :
    Dense.pack ((data.drop 32).take 8) 1934 17 4 1 v41_40 = v41_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_32 : Dense.pack (data.drop 32) 1934 17 4 1 0 = v41_32 :=
  Dense.suffix (start := 32) (count := 8) q41_40 p41_32

private noncomputable def v41_24 : Nat :=
  sevenBlock! data 1934 17 4 1 24 8 v41_32

private theorem p41_24 :
    Dense.pack ((data.drop 24).take 8) 1934 17 4 1 v41_32 = v41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_24 : Dense.pack (data.drop 24) 1934 17 4 1 0 = v41_24 :=
  Dense.suffix (start := 24) (count := 8) q41_32 p41_24

private noncomputable def v41_16 : Nat :=
  sevenBlock! data 1934 17 4 1 16 8 v41_24

private theorem p41_16 :
    Dense.pack ((data.drop 16).take 8) 1934 17 4 1 v41_24 = v41_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_16 : Dense.pack (data.drop 16) 1934 17 4 1 0 = v41_16 :=
  Dense.suffix (start := 16) (count := 8) q41_24 p41_16

private noncomputable def v41_8 : Nat :=
  sevenBlock! data 1934 17 4 1 8 8 v41_16

private theorem p41_8 :
    Dense.pack ((data.drop 8).take 8) 1934 17 4 1 v41_16 = v41_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_8 : Dense.pack (data.drop 8) 1934 17 4 1 0 = v41_8 :=
  Dense.suffix (start := 8) (count := 8) q41_16 p41_8

private theorem p41_0 : Dense.pack (data.take 8) 1934 17 4 1 v41_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed41 : Dense.widePack data 1934 17 4 1 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q41_8 p41_0

private noncomputable def v42_104 : Nat :=
  sevenBlock! data 1934 19 4 2 104 5 0

private theorem q42_104 : Dense.pack (data.drop 104) 1934 19 4 2 0 = v42_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v42_96 : Nat :=
  sevenBlock! data 1934 19 4 2 96 8 v42_104

private theorem p42_96 :
    Dense.pack ((data.drop 96).take 8) 1934 19 4 2 v42_104 = v42_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_96 : Dense.pack (data.drop 96) 1934 19 4 2 0 = v42_96 :=
  Dense.suffix (start := 96) (count := 8) q42_104 p42_96

private noncomputable def v42_88 : Nat :=
  sevenBlock! data 1934 19 4 2 88 8 v42_96

private theorem p42_88 :
    Dense.pack ((data.drop 88).take 8) 1934 19 4 2 v42_96 = v42_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_88 : Dense.pack (data.drop 88) 1934 19 4 2 0 = v42_88 :=
  Dense.suffix (start := 88) (count := 8) q42_96 p42_88

private noncomputable def v42_80 : Nat :=
  sevenBlock! data 1934 19 4 2 80 8 v42_88

private theorem p42_80 :
    Dense.pack ((data.drop 80).take 8) 1934 19 4 2 v42_88 = v42_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_80 : Dense.pack (data.drop 80) 1934 19 4 2 0 = v42_80 :=
  Dense.suffix (start := 80) (count := 8) q42_88 p42_80

private noncomputable def v42_72 : Nat :=
  sevenBlock! data 1934 19 4 2 72 8 v42_80

private theorem p42_72 :
    Dense.pack ((data.drop 72).take 8) 1934 19 4 2 v42_80 = v42_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_72 : Dense.pack (data.drop 72) 1934 19 4 2 0 = v42_72 :=
  Dense.suffix (start := 72) (count := 8) q42_80 p42_72

private noncomputable def v42_64 : Nat :=
  sevenBlock! data 1934 19 4 2 64 8 v42_72

private theorem p42_64 :
    Dense.pack ((data.drop 64).take 8) 1934 19 4 2 v42_72 = v42_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_64 : Dense.pack (data.drop 64) 1934 19 4 2 0 = v42_64 :=
  Dense.suffix (start := 64) (count := 8) q42_72 p42_64

private noncomputable def v42_56 : Nat :=
  sevenBlock! data 1934 19 4 2 56 8 v42_64

private theorem p42_56 :
    Dense.pack ((data.drop 56).take 8) 1934 19 4 2 v42_64 = v42_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_56 : Dense.pack (data.drop 56) 1934 19 4 2 0 = v42_56 :=
  Dense.suffix (start := 56) (count := 8) q42_64 p42_56

private noncomputable def v42_48 : Nat :=
  sevenBlock! data 1934 19 4 2 48 8 v42_56

private theorem p42_48 :
    Dense.pack ((data.drop 48).take 8) 1934 19 4 2 v42_56 = v42_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_48 : Dense.pack (data.drop 48) 1934 19 4 2 0 = v42_48 :=
  Dense.suffix (start := 48) (count := 8) q42_56 p42_48

private noncomputable def v42_40 : Nat :=
  sevenBlock! data 1934 19 4 2 40 8 v42_48

private theorem p42_40 :
    Dense.pack ((data.drop 40).take 8) 1934 19 4 2 v42_48 = v42_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_40 : Dense.pack (data.drop 40) 1934 19 4 2 0 = v42_40 :=
  Dense.suffix (start := 40) (count := 8) q42_48 p42_40

private noncomputable def v42_32 : Nat :=
  sevenBlock! data 1934 19 4 2 32 8 v42_40

private theorem p42_32 :
    Dense.pack ((data.drop 32).take 8) 1934 19 4 2 v42_40 = v42_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_32 : Dense.pack (data.drop 32) 1934 19 4 2 0 = v42_32 :=
  Dense.suffix (start := 32) (count := 8) q42_40 p42_32

private noncomputable def v42_24 : Nat :=
  sevenBlock! data 1934 19 4 2 24 8 v42_32

private theorem p42_24 :
    Dense.pack ((data.drop 24).take 8) 1934 19 4 2 v42_32 = v42_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_24 : Dense.pack (data.drop 24) 1934 19 4 2 0 = v42_24 :=
  Dense.suffix (start := 24) (count := 8) q42_32 p42_24

private noncomputable def v42_16 : Nat :=
  sevenBlock! data 1934 19 4 2 16 8 v42_24

private theorem p42_16 :
    Dense.pack ((data.drop 16).take 8) 1934 19 4 2 v42_24 = v42_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_16 : Dense.pack (data.drop 16) 1934 19 4 2 0 = v42_16 :=
  Dense.suffix (start := 16) (count := 8) q42_24 p42_16

private noncomputable def v42_8 : Nat :=
  sevenBlock! data 1934 19 4 2 8 8 v42_16

private theorem p42_8 :
    Dense.pack ((data.drop 8).take 8) 1934 19 4 2 v42_16 = v42_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_8 : Dense.pack (data.drop 8) 1934 19 4 2 0 = v42_8 :=
  Dense.suffix (start := 8) (count := 8) q42_16 p42_8

private theorem p42_0 : Dense.pack (data.take 8) 1934 19 4 2 v42_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed42 : Dense.widePack data 1934 19 4 2 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q42_8 p42_0

private noncomputable def v43_104 : Nat :=
  sevenBlock! data 1934 27 4 3 104 5 0

private theorem q43_104 : Dense.pack (data.drop 104) 1934 27 4 3 0 = v43_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v43_96 : Nat :=
  sevenBlock! data 1934 27 4 3 96 8 v43_104

private theorem p43_96 :
    Dense.pack ((data.drop 96).take 8) 1934 27 4 3 v43_104 = v43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_96 : Dense.pack (data.drop 96) 1934 27 4 3 0 = v43_96 :=
  Dense.suffix (start := 96) (count := 8) q43_104 p43_96

private noncomputable def v43_88 : Nat :=
  sevenBlock! data 1934 27 4 3 88 8 v43_96

private theorem p43_88 :
    Dense.pack ((data.drop 88).take 8) 1934 27 4 3 v43_96 = v43_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_88 : Dense.pack (data.drop 88) 1934 27 4 3 0 = v43_88 :=
  Dense.suffix (start := 88) (count := 8) q43_96 p43_88

private noncomputable def v43_80 : Nat :=
  sevenBlock! data 1934 27 4 3 80 8 v43_88

private theorem p43_80 :
    Dense.pack ((data.drop 80).take 8) 1934 27 4 3 v43_88 = v43_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_80 : Dense.pack (data.drop 80) 1934 27 4 3 0 = v43_80 :=
  Dense.suffix (start := 80) (count := 8) q43_88 p43_80

private noncomputable def v43_72 : Nat :=
  sevenBlock! data 1934 27 4 3 72 8 v43_80

private theorem p43_72 :
    Dense.pack ((data.drop 72).take 8) 1934 27 4 3 v43_80 = v43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_72 : Dense.pack (data.drop 72) 1934 27 4 3 0 = v43_72 :=
  Dense.suffix (start := 72) (count := 8) q43_80 p43_72

private noncomputable def v43_64 : Nat :=
  sevenBlock! data 1934 27 4 3 64 8 v43_72

private theorem p43_64 :
    Dense.pack ((data.drop 64).take 8) 1934 27 4 3 v43_72 = v43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_64 : Dense.pack (data.drop 64) 1934 27 4 3 0 = v43_64 :=
  Dense.suffix (start := 64) (count := 8) q43_72 p43_64

private noncomputable def v43_56 : Nat :=
  sevenBlock! data 1934 27 4 3 56 8 v43_64

private theorem p43_56 :
    Dense.pack ((data.drop 56).take 8) 1934 27 4 3 v43_64 = v43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_56 : Dense.pack (data.drop 56) 1934 27 4 3 0 = v43_56 :=
  Dense.suffix (start := 56) (count := 8) q43_64 p43_56

private noncomputable def v43_48 : Nat :=
  sevenBlock! data 1934 27 4 3 48 8 v43_56

private theorem p43_48 :
    Dense.pack ((data.drop 48).take 8) 1934 27 4 3 v43_56 = v43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_48 : Dense.pack (data.drop 48) 1934 27 4 3 0 = v43_48 :=
  Dense.suffix (start := 48) (count := 8) q43_56 p43_48

private noncomputable def v43_40 : Nat :=
  sevenBlock! data 1934 27 4 3 40 8 v43_48

private theorem p43_40 :
    Dense.pack ((data.drop 40).take 8) 1934 27 4 3 v43_48 = v43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_40 : Dense.pack (data.drop 40) 1934 27 4 3 0 = v43_40 :=
  Dense.suffix (start := 40) (count := 8) q43_48 p43_40

private noncomputable def v43_32 : Nat :=
  sevenBlock! data 1934 27 4 3 32 8 v43_40

private theorem p43_32 :
    Dense.pack ((data.drop 32).take 8) 1934 27 4 3 v43_40 = v43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_32 : Dense.pack (data.drop 32) 1934 27 4 3 0 = v43_32 :=
  Dense.suffix (start := 32) (count := 8) q43_40 p43_32

private noncomputable def v43_24 : Nat :=
  sevenBlock! data 1934 27 4 3 24 8 v43_32

private theorem p43_24 :
    Dense.pack ((data.drop 24).take 8) 1934 27 4 3 v43_32 = v43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_24 : Dense.pack (data.drop 24) 1934 27 4 3 0 = v43_24 :=
  Dense.suffix (start := 24) (count := 8) q43_32 p43_24

private noncomputable def v43_16 : Nat :=
  sevenBlock! data 1934 27 4 3 16 8 v43_24

private theorem p43_16 :
    Dense.pack ((data.drop 16).take 8) 1934 27 4 3 v43_24 = v43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_16 : Dense.pack (data.drop 16) 1934 27 4 3 0 = v43_16 :=
  Dense.suffix (start := 16) (count := 8) q43_24 p43_16

private noncomputable def v43_8 : Nat :=
  sevenBlock! data 1934 27 4 3 8 8 v43_16

private theorem p43_8 :
    Dense.pack ((data.drop 8).take 8) 1934 27 4 3 v43_16 = v43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_8 : Dense.pack (data.drop 8) 1934 27 4 3 0 = v43_8 :=
  Dense.suffix (start := 8) (count := 8) q43_16 p43_8

private theorem p43_0 : Dense.pack (data.take 8) 1934 27 4 3 v43_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed43 : Dense.widePack data 1934 27 4 3 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q43_8 p43_0

private noncomputable def v50_104 : Nat :=
  sevenBlock! data 1934 11 5 0 104 5 0

private theorem q50_104 : Dense.pack (data.drop 104) 1934 11 5 0 0 = v50_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v50_96 : Nat :=
  sevenBlock! data 1934 11 5 0 96 8 v50_104

private theorem p50_96 :
    Dense.pack ((data.drop 96).take 8) 1934 11 5 0 v50_104 = v50_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_96 : Dense.pack (data.drop 96) 1934 11 5 0 0 = v50_96 :=
  Dense.suffix (start := 96) (count := 8) q50_104 p50_96

private noncomputable def v50_88 : Nat :=
  sevenBlock! data 1934 11 5 0 88 8 v50_96

private theorem p50_88 :
    Dense.pack ((data.drop 88).take 8) 1934 11 5 0 v50_96 = v50_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_88 : Dense.pack (data.drop 88) 1934 11 5 0 0 = v50_88 :=
  Dense.suffix (start := 88) (count := 8) q50_96 p50_88

private noncomputable def v50_80 : Nat :=
  sevenBlock! data 1934 11 5 0 80 8 v50_88

private theorem p50_80 :
    Dense.pack ((data.drop 80).take 8) 1934 11 5 0 v50_88 = v50_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_80 : Dense.pack (data.drop 80) 1934 11 5 0 0 = v50_80 :=
  Dense.suffix (start := 80) (count := 8) q50_88 p50_80

private noncomputable def v50_72 : Nat :=
  sevenBlock! data 1934 11 5 0 72 8 v50_80

private theorem p50_72 :
    Dense.pack ((data.drop 72).take 8) 1934 11 5 0 v50_80 = v50_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_72 : Dense.pack (data.drop 72) 1934 11 5 0 0 = v50_72 :=
  Dense.suffix (start := 72) (count := 8) q50_80 p50_72

private noncomputable def v50_64 : Nat :=
  sevenBlock! data 1934 11 5 0 64 8 v50_72

private theorem p50_64 :
    Dense.pack ((data.drop 64).take 8) 1934 11 5 0 v50_72 = v50_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_64 : Dense.pack (data.drop 64) 1934 11 5 0 0 = v50_64 :=
  Dense.suffix (start := 64) (count := 8) q50_72 p50_64

private noncomputable def v50_56 : Nat :=
  sevenBlock! data 1934 11 5 0 56 8 v50_64

private theorem p50_56 :
    Dense.pack ((data.drop 56).take 8) 1934 11 5 0 v50_64 = v50_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_56 : Dense.pack (data.drop 56) 1934 11 5 0 0 = v50_56 :=
  Dense.suffix (start := 56) (count := 8) q50_64 p50_56

private noncomputable def v50_48 : Nat :=
  sevenBlock! data 1934 11 5 0 48 8 v50_56

private theorem p50_48 :
    Dense.pack ((data.drop 48).take 8) 1934 11 5 0 v50_56 = v50_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_48 : Dense.pack (data.drop 48) 1934 11 5 0 0 = v50_48 :=
  Dense.suffix (start := 48) (count := 8) q50_56 p50_48

private noncomputable def v50_40 : Nat :=
  sevenBlock! data 1934 11 5 0 40 8 v50_48

private theorem p50_40 :
    Dense.pack ((data.drop 40).take 8) 1934 11 5 0 v50_48 = v50_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_40 : Dense.pack (data.drop 40) 1934 11 5 0 0 = v50_40 :=
  Dense.suffix (start := 40) (count := 8) q50_48 p50_40

private noncomputable def v50_32 : Nat :=
  sevenBlock! data 1934 11 5 0 32 8 v50_40

private theorem p50_32 :
    Dense.pack ((data.drop 32).take 8) 1934 11 5 0 v50_40 = v50_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_32 : Dense.pack (data.drop 32) 1934 11 5 0 0 = v50_32 :=
  Dense.suffix (start := 32) (count := 8) q50_40 p50_32

private noncomputable def v50_24 : Nat :=
  sevenBlock! data 1934 11 5 0 24 8 v50_32

private theorem p50_24 :
    Dense.pack ((data.drop 24).take 8) 1934 11 5 0 v50_32 = v50_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_24 : Dense.pack (data.drop 24) 1934 11 5 0 0 = v50_24 :=
  Dense.suffix (start := 24) (count := 8) q50_32 p50_24

private noncomputable def v50_16 : Nat :=
  sevenBlock! data 1934 11 5 0 16 8 v50_24

private theorem p50_16 :
    Dense.pack ((data.drop 16).take 8) 1934 11 5 0 v50_24 = v50_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_16 : Dense.pack (data.drop 16) 1934 11 5 0 0 = v50_16 :=
  Dense.suffix (start := 16) (count := 8) q50_24 p50_16

private noncomputable def v50_8 : Nat :=
  sevenBlock! data 1934 11 5 0 8 8 v50_16

private theorem p50_8 :
    Dense.pack ((data.drop 8).take 8) 1934 11 5 0 v50_16 = v50_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_8 : Dense.pack (data.drop 8) 1934 11 5 0 0 = v50_8 :=
  Dense.suffix (start := 8) (count := 8) q50_16 p50_8

private theorem p50_0 : Dense.pack (data.take 8) 1934 11 5 0 v50_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed50 : Dense.widePack data 1934 11 5 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q50_8 p50_0

private noncomputable def v51_104 : Nat :=
  sevenBlock! data 1934 12 5 1 104 5 0

private theorem q51_104 : Dense.pack (data.drop 104) 1934 12 5 1 0 = v51_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v51_96 : Nat :=
  sevenBlock! data 1934 12 5 1 96 8 v51_104

private theorem p51_96 :
    Dense.pack ((data.drop 96).take 8) 1934 12 5 1 v51_104 = v51_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_96 : Dense.pack (data.drop 96) 1934 12 5 1 0 = v51_96 :=
  Dense.suffix (start := 96) (count := 8) q51_104 p51_96

private noncomputable def v51_88 : Nat :=
  sevenBlock! data 1934 12 5 1 88 8 v51_96

private theorem p51_88 :
    Dense.pack ((data.drop 88).take 8) 1934 12 5 1 v51_96 = v51_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_88 : Dense.pack (data.drop 88) 1934 12 5 1 0 = v51_88 :=
  Dense.suffix (start := 88) (count := 8) q51_96 p51_88

private noncomputable def v51_80 : Nat :=
  sevenBlock! data 1934 12 5 1 80 8 v51_88

private theorem p51_80 :
    Dense.pack ((data.drop 80).take 8) 1934 12 5 1 v51_88 = v51_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_80 : Dense.pack (data.drop 80) 1934 12 5 1 0 = v51_80 :=
  Dense.suffix (start := 80) (count := 8) q51_88 p51_80

private noncomputable def v51_72 : Nat :=
  sevenBlock! data 1934 12 5 1 72 8 v51_80

private theorem p51_72 :
    Dense.pack ((data.drop 72).take 8) 1934 12 5 1 v51_80 = v51_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_72 : Dense.pack (data.drop 72) 1934 12 5 1 0 = v51_72 :=
  Dense.suffix (start := 72) (count := 8) q51_80 p51_72

private noncomputable def v51_64 : Nat :=
  sevenBlock! data 1934 12 5 1 64 8 v51_72

private theorem p51_64 :
    Dense.pack ((data.drop 64).take 8) 1934 12 5 1 v51_72 = v51_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_64 : Dense.pack (data.drop 64) 1934 12 5 1 0 = v51_64 :=
  Dense.suffix (start := 64) (count := 8) q51_72 p51_64

private noncomputable def v51_56 : Nat :=
  sevenBlock! data 1934 12 5 1 56 8 v51_64

private theorem p51_56 :
    Dense.pack ((data.drop 56).take 8) 1934 12 5 1 v51_64 = v51_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_56 : Dense.pack (data.drop 56) 1934 12 5 1 0 = v51_56 :=
  Dense.suffix (start := 56) (count := 8) q51_64 p51_56

private noncomputable def v51_48 : Nat :=
  sevenBlock! data 1934 12 5 1 48 8 v51_56

private theorem p51_48 :
    Dense.pack ((data.drop 48).take 8) 1934 12 5 1 v51_56 = v51_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_48 : Dense.pack (data.drop 48) 1934 12 5 1 0 = v51_48 :=
  Dense.suffix (start := 48) (count := 8) q51_56 p51_48

private noncomputable def v51_40 : Nat :=
  sevenBlock! data 1934 12 5 1 40 8 v51_48

private theorem p51_40 :
    Dense.pack ((data.drop 40).take 8) 1934 12 5 1 v51_48 = v51_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_40 : Dense.pack (data.drop 40) 1934 12 5 1 0 = v51_40 :=
  Dense.suffix (start := 40) (count := 8) q51_48 p51_40

private noncomputable def v51_32 : Nat :=
  sevenBlock! data 1934 12 5 1 32 8 v51_40

private theorem p51_32 :
    Dense.pack ((data.drop 32).take 8) 1934 12 5 1 v51_40 = v51_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_32 : Dense.pack (data.drop 32) 1934 12 5 1 0 = v51_32 :=
  Dense.suffix (start := 32) (count := 8) q51_40 p51_32

private noncomputable def v51_24 : Nat :=
  sevenBlock! data 1934 12 5 1 24 8 v51_32

private theorem p51_24 :
    Dense.pack ((data.drop 24).take 8) 1934 12 5 1 v51_32 = v51_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_24 : Dense.pack (data.drop 24) 1934 12 5 1 0 = v51_24 :=
  Dense.suffix (start := 24) (count := 8) q51_32 p51_24

private noncomputable def v51_16 : Nat :=
  sevenBlock! data 1934 12 5 1 16 8 v51_24

private theorem p51_16 :
    Dense.pack ((data.drop 16).take 8) 1934 12 5 1 v51_24 = v51_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_16 : Dense.pack (data.drop 16) 1934 12 5 1 0 = v51_16 :=
  Dense.suffix (start := 16) (count := 8) q51_24 p51_16

private noncomputable def v51_8 : Nat :=
  sevenBlock! data 1934 12 5 1 8 8 v51_16

private theorem p51_8 :
    Dense.pack ((data.drop 8).take 8) 1934 12 5 1 v51_16 = v51_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_8 : Dense.pack (data.drop 8) 1934 12 5 1 0 = v51_8 :=
  Dense.suffix (start := 8) (count := 8) q51_16 p51_8

private theorem p51_0 : Dense.pack (data.take 8) 1934 12 5 1 v51_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed51 : Dense.widePack data 1934 12 5 1 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q51_8 p51_0

private noncomputable def v52_104 : Nat :=
  sevenBlock! data 1934 15 5 2 104 5 0

private theorem q52_104 : Dense.pack (data.drop 104) 1934 15 5 2 0 = v52_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v52_96 : Nat :=
  sevenBlock! data 1934 15 5 2 96 8 v52_104

private theorem p52_96 :
    Dense.pack ((data.drop 96).take 8) 1934 15 5 2 v52_104 = v52_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_96 : Dense.pack (data.drop 96) 1934 15 5 2 0 = v52_96 :=
  Dense.suffix (start := 96) (count := 8) q52_104 p52_96

private noncomputable def v52_88 : Nat :=
  sevenBlock! data 1934 15 5 2 88 8 v52_96

private theorem p52_88 :
    Dense.pack ((data.drop 88).take 8) 1934 15 5 2 v52_96 = v52_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_88 : Dense.pack (data.drop 88) 1934 15 5 2 0 = v52_88 :=
  Dense.suffix (start := 88) (count := 8) q52_96 p52_88

private noncomputable def v52_80 : Nat :=
  sevenBlock! data 1934 15 5 2 80 8 v52_88

private theorem p52_80 :
    Dense.pack ((data.drop 80).take 8) 1934 15 5 2 v52_88 = v52_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_80 : Dense.pack (data.drop 80) 1934 15 5 2 0 = v52_80 :=
  Dense.suffix (start := 80) (count := 8) q52_88 p52_80

private noncomputable def v52_72 : Nat :=
  sevenBlock! data 1934 15 5 2 72 8 v52_80

private theorem p52_72 :
    Dense.pack ((data.drop 72).take 8) 1934 15 5 2 v52_80 = v52_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_72 : Dense.pack (data.drop 72) 1934 15 5 2 0 = v52_72 :=
  Dense.suffix (start := 72) (count := 8) q52_80 p52_72

private noncomputable def v52_64 : Nat :=
  sevenBlock! data 1934 15 5 2 64 8 v52_72

private theorem p52_64 :
    Dense.pack ((data.drop 64).take 8) 1934 15 5 2 v52_72 = v52_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_64 : Dense.pack (data.drop 64) 1934 15 5 2 0 = v52_64 :=
  Dense.suffix (start := 64) (count := 8) q52_72 p52_64

private noncomputable def v52_56 : Nat :=
  sevenBlock! data 1934 15 5 2 56 8 v52_64

private theorem p52_56 :
    Dense.pack ((data.drop 56).take 8) 1934 15 5 2 v52_64 = v52_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_56 : Dense.pack (data.drop 56) 1934 15 5 2 0 = v52_56 :=
  Dense.suffix (start := 56) (count := 8) q52_64 p52_56

private noncomputable def v52_48 : Nat :=
  sevenBlock! data 1934 15 5 2 48 8 v52_56

private theorem p52_48 :
    Dense.pack ((data.drop 48).take 8) 1934 15 5 2 v52_56 = v52_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_48 : Dense.pack (data.drop 48) 1934 15 5 2 0 = v52_48 :=
  Dense.suffix (start := 48) (count := 8) q52_56 p52_48

private noncomputable def v52_40 : Nat :=
  sevenBlock! data 1934 15 5 2 40 8 v52_48

private theorem p52_40 :
    Dense.pack ((data.drop 40).take 8) 1934 15 5 2 v52_48 = v52_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_40 : Dense.pack (data.drop 40) 1934 15 5 2 0 = v52_40 :=
  Dense.suffix (start := 40) (count := 8) q52_48 p52_40

private noncomputable def v52_32 : Nat :=
  sevenBlock! data 1934 15 5 2 32 8 v52_40

private theorem p52_32 :
    Dense.pack ((data.drop 32).take 8) 1934 15 5 2 v52_40 = v52_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_32 : Dense.pack (data.drop 32) 1934 15 5 2 0 = v52_32 :=
  Dense.suffix (start := 32) (count := 8) q52_40 p52_32

private noncomputable def v52_24 : Nat :=
  sevenBlock! data 1934 15 5 2 24 8 v52_32

private theorem p52_24 :
    Dense.pack ((data.drop 24).take 8) 1934 15 5 2 v52_32 = v52_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_24 : Dense.pack (data.drop 24) 1934 15 5 2 0 = v52_24 :=
  Dense.suffix (start := 24) (count := 8) q52_32 p52_24

private noncomputable def v52_16 : Nat :=
  sevenBlock! data 1934 15 5 2 16 8 v52_24

private theorem p52_16 :
    Dense.pack ((data.drop 16).take 8) 1934 15 5 2 v52_24 = v52_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_16 : Dense.pack (data.drop 16) 1934 15 5 2 0 = v52_16 :=
  Dense.suffix (start := 16) (count := 8) q52_24 p52_16

private noncomputable def v52_8 : Nat :=
  sevenBlock! data 1934 15 5 2 8 8 v52_16

private theorem p52_8 :
    Dense.pack ((data.drop 8).take 8) 1934 15 5 2 v52_16 = v52_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_8 : Dense.pack (data.drop 8) 1934 15 5 2 0 = v52_8 :=
  Dense.suffix (start := 8) (count := 8) q52_16 p52_8

private theorem p52_0 : Dense.pack (data.take 8) 1934 15 5 2 v52_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed52 : Dense.widePack data 1934 15 5 2 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q52_8 p52_0

private noncomputable def v60_104 : Nat :=
  sevenBlock! data 1934 6 6 0 104 5 0

private theorem q60_104 : Dense.pack (data.drop 104) 1934 6 6 0 0 = v60_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v60_96 : Nat :=
  sevenBlock! data 1934 6 6 0 96 8 v60_104

private theorem p60_96 :
    Dense.pack ((data.drop 96).take 8) 1934 6 6 0 v60_104 = v60_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_96 : Dense.pack (data.drop 96) 1934 6 6 0 0 = v60_96 :=
  Dense.suffix (start := 96) (count := 8) q60_104 p60_96

private noncomputable def v60_88 : Nat :=
  sevenBlock! data 1934 6 6 0 88 8 v60_96

private theorem p60_88 :
    Dense.pack ((data.drop 88).take 8) 1934 6 6 0 v60_96 = v60_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_88 : Dense.pack (data.drop 88) 1934 6 6 0 0 = v60_88 :=
  Dense.suffix (start := 88) (count := 8) q60_96 p60_88

private noncomputable def v60_80 : Nat :=
  sevenBlock! data 1934 6 6 0 80 8 v60_88

private theorem p60_80 :
    Dense.pack ((data.drop 80).take 8) 1934 6 6 0 v60_88 = v60_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_80 : Dense.pack (data.drop 80) 1934 6 6 0 0 = v60_80 :=
  Dense.suffix (start := 80) (count := 8) q60_88 p60_80

private noncomputable def v60_72 : Nat :=
  sevenBlock! data 1934 6 6 0 72 8 v60_80

private theorem p60_72 :
    Dense.pack ((data.drop 72).take 8) 1934 6 6 0 v60_80 = v60_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_72 : Dense.pack (data.drop 72) 1934 6 6 0 0 = v60_72 :=
  Dense.suffix (start := 72) (count := 8) q60_80 p60_72

private noncomputable def v60_64 : Nat :=
  sevenBlock! data 1934 6 6 0 64 8 v60_72

private theorem p60_64 :
    Dense.pack ((data.drop 64).take 8) 1934 6 6 0 v60_72 = v60_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_64 : Dense.pack (data.drop 64) 1934 6 6 0 0 = v60_64 :=
  Dense.suffix (start := 64) (count := 8) q60_72 p60_64

private noncomputable def v60_56 : Nat :=
  sevenBlock! data 1934 6 6 0 56 8 v60_64

private theorem p60_56 :
    Dense.pack ((data.drop 56).take 8) 1934 6 6 0 v60_64 = v60_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_56 : Dense.pack (data.drop 56) 1934 6 6 0 0 = v60_56 :=
  Dense.suffix (start := 56) (count := 8) q60_64 p60_56

private noncomputable def v60_48 : Nat :=
  sevenBlock! data 1934 6 6 0 48 8 v60_56

private theorem p60_48 :
    Dense.pack ((data.drop 48).take 8) 1934 6 6 0 v60_56 = v60_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_48 : Dense.pack (data.drop 48) 1934 6 6 0 0 = v60_48 :=
  Dense.suffix (start := 48) (count := 8) q60_56 p60_48

private noncomputable def v60_40 : Nat :=
  sevenBlock! data 1934 6 6 0 40 8 v60_48

private theorem p60_40 :
    Dense.pack ((data.drop 40).take 8) 1934 6 6 0 v60_48 = v60_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_40 : Dense.pack (data.drop 40) 1934 6 6 0 0 = v60_40 :=
  Dense.suffix (start := 40) (count := 8) q60_48 p60_40

private noncomputable def v60_32 : Nat :=
  sevenBlock! data 1934 6 6 0 32 8 v60_40

private theorem p60_32 :
    Dense.pack ((data.drop 32).take 8) 1934 6 6 0 v60_40 = v60_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_32 : Dense.pack (data.drop 32) 1934 6 6 0 0 = v60_32 :=
  Dense.suffix (start := 32) (count := 8) q60_40 p60_32

private noncomputable def v60_24 : Nat :=
  sevenBlock! data 1934 6 6 0 24 8 v60_32

private theorem p60_24 :
    Dense.pack ((data.drop 24).take 8) 1934 6 6 0 v60_32 = v60_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_24 : Dense.pack (data.drop 24) 1934 6 6 0 0 = v60_24 :=
  Dense.suffix (start := 24) (count := 8) q60_32 p60_24

private noncomputable def v60_16 : Nat :=
  sevenBlock! data 1934 6 6 0 16 8 v60_24

private theorem p60_16 :
    Dense.pack ((data.drop 16).take 8) 1934 6 6 0 v60_24 = v60_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_16 : Dense.pack (data.drop 16) 1934 6 6 0 0 = v60_16 :=
  Dense.suffix (start := 16) (count := 8) q60_24 p60_16

private noncomputable def v60_8 : Nat :=
  sevenBlock! data 1934 6 6 0 8 8 v60_16

private theorem p60_8 :
    Dense.pack ((data.drop 8).take 8) 1934 6 6 0 v60_16 = v60_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q60_8 : Dense.pack (data.drop 8) 1934 6 6 0 0 = v60_8 :=
  Dense.suffix (start := 8) (count := 8) q60_16 p60_8

private theorem p60_0 : Dense.pack (data.take 8) 1934 6 6 0 v60_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed60 : Dense.widePack data 1934 6 6 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q60_8 p60_0

private noncomputable def v61_104 : Nat :=
  sevenBlock! data 1934 8 6 1 104 5 0

private theorem q61_104 : Dense.pack (data.drop 104) 1934 8 6 1 0 = v61_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v61_96 : Nat :=
  sevenBlock! data 1934 8 6 1 96 8 v61_104

private theorem p61_96 :
    Dense.pack ((data.drop 96).take 8) 1934 8 6 1 v61_104 = v61_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_96 : Dense.pack (data.drop 96) 1934 8 6 1 0 = v61_96 :=
  Dense.suffix (start := 96) (count := 8) q61_104 p61_96

private noncomputable def v61_88 : Nat :=
  sevenBlock! data 1934 8 6 1 88 8 v61_96

private theorem p61_88 :
    Dense.pack ((data.drop 88).take 8) 1934 8 6 1 v61_96 = v61_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_88 : Dense.pack (data.drop 88) 1934 8 6 1 0 = v61_88 :=
  Dense.suffix (start := 88) (count := 8) q61_96 p61_88

private noncomputable def v61_80 : Nat :=
  sevenBlock! data 1934 8 6 1 80 8 v61_88

private theorem p61_80 :
    Dense.pack ((data.drop 80).take 8) 1934 8 6 1 v61_88 = v61_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_80 : Dense.pack (data.drop 80) 1934 8 6 1 0 = v61_80 :=
  Dense.suffix (start := 80) (count := 8) q61_88 p61_80

private noncomputable def v61_72 : Nat :=
  sevenBlock! data 1934 8 6 1 72 8 v61_80

private theorem p61_72 :
    Dense.pack ((data.drop 72).take 8) 1934 8 6 1 v61_80 = v61_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_72 : Dense.pack (data.drop 72) 1934 8 6 1 0 = v61_72 :=
  Dense.suffix (start := 72) (count := 8) q61_80 p61_72

private noncomputable def v61_64 : Nat :=
  sevenBlock! data 1934 8 6 1 64 8 v61_72

private theorem p61_64 :
    Dense.pack ((data.drop 64).take 8) 1934 8 6 1 v61_72 = v61_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_64 : Dense.pack (data.drop 64) 1934 8 6 1 0 = v61_64 :=
  Dense.suffix (start := 64) (count := 8) q61_72 p61_64

private noncomputable def v61_56 : Nat :=
  sevenBlock! data 1934 8 6 1 56 8 v61_64

private theorem p61_56 :
    Dense.pack ((data.drop 56).take 8) 1934 8 6 1 v61_64 = v61_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_56 : Dense.pack (data.drop 56) 1934 8 6 1 0 = v61_56 :=
  Dense.suffix (start := 56) (count := 8) q61_64 p61_56

private noncomputable def v61_48 : Nat :=
  sevenBlock! data 1934 8 6 1 48 8 v61_56

private theorem p61_48 :
    Dense.pack ((data.drop 48).take 8) 1934 8 6 1 v61_56 = v61_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_48 : Dense.pack (data.drop 48) 1934 8 6 1 0 = v61_48 :=
  Dense.suffix (start := 48) (count := 8) q61_56 p61_48

private noncomputable def v61_40 : Nat :=
  sevenBlock! data 1934 8 6 1 40 8 v61_48

private theorem p61_40 :
    Dense.pack ((data.drop 40).take 8) 1934 8 6 1 v61_48 = v61_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_40 : Dense.pack (data.drop 40) 1934 8 6 1 0 = v61_40 :=
  Dense.suffix (start := 40) (count := 8) q61_48 p61_40

private noncomputable def v61_32 : Nat :=
  sevenBlock! data 1934 8 6 1 32 8 v61_40

private theorem p61_32 :
    Dense.pack ((data.drop 32).take 8) 1934 8 6 1 v61_40 = v61_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_32 : Dense.pack (data.drop 32) 1934 8 6 1 0 = v61_32 :=
  Dense.suffix (start := 32) (count := 8) q61_40 p61_32

private noncomputable def v61_24 : Nat :=
  sevenBlock! data 1934 8 6 1 24 8 v61_32

private theorem p61_24 :
    Dense.pack ((data.drop 24).take 8) 1934 8 6 1 v61_32 = v61_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_24 : Dense.pack (data.drop 24) 1934 8 6 1 0 = v61_24 :=
  Dense.suffix (start := 24) (count := 8) q61_32 p61_24

private noncomputable def v61_16 : Nat :=
  sevenBlock! data 1934 8 6 1 16 8 v61_24

private theorem p61_16 :
    Dense.pack ((data.drop 16).take 8) 1934 8 6 1 v61_24 = v61_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_16 : Dense.pack (data.drop 16) 1934 8 6 1 0 = v61_16 :=
  Dense.suffix (start := 16) (count := 8) q61_24 p61_16

private noncomputable def v61_8 : Nat :=
  sevenBlock! data 1934 8 6 1 8 8 v61_16

private theorem p61_8 :
    Dense.pack ((data.drop 8).take 8) 1934 8 6 1 v61_16 = v61_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q61_8 : Dense.pack (data.drop 8) 1934 8 6 1 0 = v61_8 :=
  Dense.suffix (start := 8) (count := 8) q61_16 p61_8

private theorem p61_0 : Dense.pack (data.take 8) 1934 8 6 1 v61_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed61 : Dense.widePack data 1934 8 6 1 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q61_8 p61_0

private noncomputable def v70_104 : Nat :=
  sevenBlock! data 1934 2 7 0 104 5 0

private theorem q70_104 : Dense.pack (data.drop 104) 1934 2 7 0 0 = v70_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v70_96 : Nat :=
  sevenBlock! data 1934 2 7 0 96 8 v70_104

private theorem p70_96 :
    Dense.pack ((data.drop 96).take 8) 1934 2 7 0 v70_104 = v70_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_96 : Dense.pack (data.drop 96) 1934 2 7 0 0 = v70_96 :=
  Dense.suffix (start := 96) (count := 8) q70_104 p70_96

private noncomputable def v70_88 : Nat :=
  sevenBlock! data 1934 2 7 0 88 8 v70_96

private theorem p70_88 :
    Dense.pack ((data.drop 88).take 8) 1934 2 7 0 v70_96 = v70_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_88 : Dense.pack (data.drop 88) 1934 2 7 0 0 = v70_88 :=
  Dense.suffix (start := 88) (count := 8) q70_96 p70_88

private noncomputable def v70_80 : Nat :=
  sevenBlock! data 1934 2 7 0 80 8 v70_88

private theorem p70_80 :
    Dense.pack ((data.drop 80).take 8) 1934 2 7 0 v70_88 = v70_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_80 : Dense.pack (data.drop 80) 1934 2 7 0 0 = v70_80 :=
  Dense.suffix (start := 80) (count := 8) q70_88 p70_80

private noncomputable def v70_72 : Nat :=
  sevenBlock! data 1934 2 7 0 72 8 v70_80

private theorem p70_72 :
    Dense.pack ((data.drop 72).take 8) 1934 2 7 0 v70_80 = v70_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_72 : Dense.pack (data.drop 72) 1934 2 7 0 0 = v70_72 :=
  Dense.suffix (start := 72) (count := 8) q70_80 p70_72

private noncomputable def v70_64 : Nat :=
  sevenBlock! data 1934 2 7 0 64 8 v70_72

private theorem p70_64 :
    Dense.pack ((data.drop 64).take 8) 1934 2 7 0 v70_72 = v70_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_64 : Dense.pack (data.drop 64) 1934 2 7 0 0 = v70_64 :=
  Dense.suffix (start := 64) (count := 8) q70_72 p70_64

private noncomputable def v70_56 : Nat :=
  sevenBlock! data 1934 2 7 0 56 8 v70_64

private theorem p70_56 :
    Dense.pack ((data.drop 56).take 8) 1934 2 7 0 v70_64 = v70_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_56 : Dense.pack (data.drop 56) 1934 2 7 0 0 = v70_56 :=
  Dense.suffix (start := 56) (count := 8) q70_64 p70_56

private noncomputable def v70_48 : Nat :=
  sevenBlock! data 1934 2 7 0 48 8 v70_56

private theorem p70_48 :
    Dense.pack ((data.drop 48).take 8) 1934 2 7 0 v70_56 = v70_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_48 : Dense.pack (data.drop 48) 1934 2 7 0 0 = v70_48 :=
  Dense.suffix (start := 48) (count := 8) q70_56 p70_48

private noncomputable def v70_40 : Nat :=
  sevenBlock! data 1934 2 7 0 40 8 v70_48

private theorem p70_40 :
    Dense.pack ((data.drop 40).take 8) 1934 2 7 0 v70_48 = v70_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_40 : Dense.pack (data.drop 40) 1934 2 7 0 0 = v70_40 :=
  Dense.suffix (start := 40) (count := 8) q70_48 p70_40

private noncomputable def v70_32 : Nat :=
  sevenBlock! data 1934 2 7 0 32 8 v70_40

private theorem p70_32 :
    Dense.pack ((data.drop 32).take 8) 1934 2 7 0 v70_40 = v70_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_32 : Dense.pack (data.drop 32) 1934 2 7 0 0 = v70_32 :=
  Dense.suffix (start := 32) (count := 8) q70_40 p70_32

private noncomputable def v70_24 : Nat :=
  sevenBlock! data 1934 2 7 0 24 8 v70_32

private theorem p70_24 :
    Dense.pack ((data.drop 24).take 8) 1934 2 7 0 v70_32 = v70_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_24 : Dense.pack (data.drop 24) 1934 2 7 0 0 = v70_24 :=
  Dense.suffix (start := 24) (count := 8) q70_32 p70_24

private noncomputable def v70_16 : Nat :=
  sevenBlock! data 1934 2 7 0 16 8 v70_24

private theorem p70_16 :
    Dense.pack ((data.drop 16).take 8) 1934 2 7 0 v70_24 = v70_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_16 : Dense.pack (data.drop 16) 1934 2 7 0 0 = v70_16 :=
  Dense.suffix (start := 16) (count := 8) q70_24 p70_16

private noncomputable def v70_8 : Nat :=
  sevenBlock! data 1934 2 7 0 8 8 v70_16

private theorem p70_8 :
    Dense.pack ((data.drop 8).take 8) 1934 2 7 0 v70_16 = v70_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q70_8 : Dense.pack (data.drop 8) 1934 2 7 0 0 = v70_8 :=
  Dense.suffix (start := 8) (count := 8) q70_16 p70_8

private theorem p70_0 : Dense.pack (data.take 8) 1934 2 7 0 v70_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed70 : Dense.widePack data 1934 2 7 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q70_8 p70_0

end Erdos699.Peaks.Eight.P1043Case108
