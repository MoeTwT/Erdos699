module

public import Erdos699.EightPoly1043Data
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Taylor conditions at first coordinates 0, 1
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.P1043Case108
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

private noncomputable def v00_104 : Nat :=
  sevenBlock! data 1934 18 0 0 104 5 0

private theorem q00_104 : Dense.pack (data.drop 104) 1934 18 0 0 0 = v00_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v00_96 : Nat :=
  sevenBlock! data 1934 18 0 0 96 8 v00_104

private theorem p00_96 :
    Dense.pack ((data.drop 96).take 8) 1934 18 0 0 v00_104 = v00_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_96 : Dense.pack (data.drop 96) 1934 18 0 0 0 = v00_96 :=
  Dense.suffix (start := 96) (count := 8) q00_104 p00_96

private noncomputable def v00_88 : Nat :=
  sevenBlock! data 1934 18 0 0 88 8 v00_96

private theorem p00_88 :
    Dense.pack ((data.drop 88).take 8) 1934 18 0 0 v00_96 = v00_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_88 : Dense.pack (data.drop 88) 1934 18 0 0 0 = v00_88 :=
  Dense.suffix (start := 88) (count := 8) q00_96 p00_88

private noncomputable def v00_80 : Nat :=
  sevenBlock! data 1934 18 0 0 80 8 v00_88

private theorem p00_80 :
    Dense.pack ((data.drop 80).take 8) 1934 18 0 0 v00_88 = v00_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_80 : Dense.pack (data.drop 80) 1934 18 0 0 0 = v00_80 :=
  Dense.suffix (start := 80) (count := 8) q00_88 p00_80

private noncomputable def v00_72 : Nat :=
  sevenBlock! data 1934 18 0 0 72 8 v00_80

private theorem p00_72 :
    Dense.pack ((data.drop 72).take 8) 1934 18 0 0 v00_80 = v00_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_72 : Dense.pack (data.drop 72) 1934 18 0 0 0 = v00_72 :=
  Dense.suffix (start := 72) (count := 8) q00_80 p00_72

private noncomputable def v00_64 : Nat :=
  sevenBlock! data 1934 18 0 0 64 8 v00_72

private theorem p00_64 :
    Dense.pack ((data.drop 64).take 8) 1934 18 0 0 v00_72 = v00_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_64 : Dense.pack (data.drop 64) 1934 18 0 0 0 = v00_64 :=
  Dense.suffix (start := 64) (count := 8) q00_72 p00_64

private noncomputable def v00_56 : Nat :=
  sevenBlock! data 1934 18 0 0 56 8 v00_64

private theorem p00_56 :
    Dense.pack ((data.drop 56).take 8) 1934 18 0 0 v00_64 = v00_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_56 : Dense.pack (data.drop 56) 1934 18 0 0 0 = v00_56 :=
  Dense.suffix (start := 56) (count := 8) q00_64 p00_56

private noncomputable def v00_48 : Nat :=
  sevenBlock! data 1934 18 0 0 48 8 v00_56

private theorem p00_48 :
    Dense.pack ((data.drop 48).take 8) 1934 18 0 0 v00_56 = v00_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_48 : Dense.pack (data.drop 48) 1934 18 0 0 0 = v00_48 :=
  Dense.suffix (start := 48) (count := 8) q00_56 p00_48

private noncomputable def v00_40 : Nat :=
  sevenBlock! data 1934 18 0 0 40 8 v00_48

private theorem p00_40 :
    Dense.pack ((data.drop 40).take 8) 1934 18 0 0 v00_48 = v00_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_40 : Dense.pack (data.drop 40) 1934 18 0 0 0 = v00_40 :=
  Dense.suffix (start := 40) (count := 8) q00_48 p00_40

private noncomputable def v00_32 : Nat :=
  sevenBlock! data 1934 18 0 0 32 8 v00_40

private theorem p00_32 :
    Dense.pack ((data.drop 32).take 8) 1934 18 0 0 v00_40 = v00_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_32 : Dense.pack (data.drop 32) 1934 18 0 0 0 = v00_32 :=
  Dense.suffix (start := 32) (count := 8) q00_40 p00_32

private noncomputable def v00_24 : Nat :=
  sevenBlock! data 1934 18 0 0 24 8 v00_32

private theorem p00_24 :
    Dense.pack ((data.drop 24).take 8) 1934 18 0 0 v00_32 = v00_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_24 : Dense.pack (data.drop 24) 1934 18 0 0 0 = v00_24 :=
  Dense.suffix (start := 24) (count := 8) q00_32 p00_24

private noncomputable def v00_16 : Nat :=
  sevenBlock! data 1934 18 0 0 16 8 v00_24

private theorem p00_16 :
    Dense.pack ((data.drop 16).take 8) 1934 18 0 0 v00_24 = v00_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_16 : Dense.pack (data.drop 16) 1934 18 0 0 0 = v00_16 :=
  Dense.suffix (start := 16) (count := 8) q00_24 p00_16

private noncomputable def v00_8 : Nat :=
  sevenBlock! data 1934 18 0 0 8 8 v00_16

private theorem p00_8 :
    Dense.pack ((data.drop 8).take 8) 1934 18 0 0 v00_16 = v00_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_8 : Dense.pack (data.drop 8) 1934 18 0 0 0 = v00_8 :=
  Dense.suffix (start := 8) (count := 8) q00_16 p00_8

private theorem p00_0 : Dense.pack (data.take 8) 1934 18 0 0 v00_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed00 : Dense.widePack data 1934 18 0 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q00_8 p00_0

private noncomputable def v01_104 : Nat :=
  sevenBlock! data 1934 18 0 1 104 5 0

private theorem q01_104 : Dense.pack (data.drop 104) 1934 18 0 1 0 = v01_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v01_96 : Nat :=
  sevenBlock! data 1934 18 0 1 96 8 v01_104

private theorem p01_96 :
    Dense.pack ((data.drop 96).take 8) 1934 18 0 1 v01_104 = v01_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_96 : Dense.pack (data.drop 96) 1934 18 0 1 0 = v01_96 :=
  Dense.suffix (start := 96) (count := 8) q01_104 p01_96

private noncomputable def v01_88 : Nat :=
  sevenBlock! data 1934 18 0 1 88 8 v01_96

private theorem p01_88 :
    Dense.pack ((data.drop 88).take 8) 1934 18 0 1 v01_96 = v01_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_88 : Dense.pack (data.drop 88) 1934 18 0 1 0 = v01_88 :=
  Dense.suffix (start := 88) (count := 8) q01_96 p01_88

private noncomputable def v01_80 : Nat :=
  sevenBlock! data 1934 18 0 1 80 8 v01_88

private theorem p01_80 :
    Dense.pack ((data.drop 80).take 8) 1934 18 0 1 v01_88 = v01_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_80 : Dense.pack (data.drop 80) 1934 18 0 1 0 = v01_80 :=
  Dense.suffix (start := 80) (count := 8) q01_88 p01_80

private noncomputable def v01_72 : Nat :=
  sevenBlock! data 1934 18 0 1 72 8 v01_80

private theorem p01_72 :
    Dense.pack ((data.drop 72).take 8) 1934 18 0 1 v01_80 = v01_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_72 : Dense.pack (data.drop 72) 1934 18 0 1 0 = v01_72 :=
  Dense.suffix (start := 72) (count := 8) q01_80 p01_72

private noncomputable def v01_64 : Nat :=
  sevenBlock! data 1934 18 0 1 64 8 v01_72

private theorem p01_64 :
    Dense.pack ((data.drop 64).take 8) 1934 18 0 1 v01_72 = v01_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_64 : Dense.pack (data.drop 64) 1934 18 0 1 0 = v01_64 :=
  Dense.suffix (start := 64) (count := 8) q01_72 p01_64

private noncomputable def v01_56 : Nat :=
  sevenBlock! data 1934 18 0 1 56 8 v01_64

private theorem p01_56 :
    Dense.pack ((data.drop 56).take 8) 1934 18 0 1 v01_64 = v01_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_56 : Dense.pack (data.drop 56) 1934 18 0 1 0 = v01_56 :=
  Dense.suffix (start := 56) (count := 8) q01_64 p01_56

private noncomputable def v01_48 : Nat :=
  sevenBlock! data 1934 18 0 1 48 8 v01_56

private theorem p01_48 :
    Dense.pack ((data.drop 48).take 8) 1934 18 0 1 v01_56 = v01_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_48 : Dense.pack (data.drop 48) 1934 18 0 1 0 = v01_48 :=
  Dense.suffix (start := 48) (count := 8) q01_56 p01_48

private noncomputable def v01_40 : Nat :=
  sevenBlock! data 1934 18 0 1 40 8 v01_48

private theorem p01_40 :
    Dense.pack ((data.drop 40).take 8) 1934 18 0 1 v01_48 = v01_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_40 : Dense.pack (data.drop 40) 1934 18 0 1 0 = v01_40 :=
  Dense.suffix (start := 40) (count := 8) q01_48 p01_40

private noncomputable def v01_32 : Nat :=
  sevenBlock! data 1934 18 0 1 32 8 v01_40

private theorem p01_32 :
    Dense.pack ((data.drop 32).take 8) 1934 18 0 1 v01_40 = v01_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_32 : Dense.pack (data.drop 32) 1934 18 0 1 0 = v01_32 :=
  Dense.suffix (start := 32) (count := 8) q01_40 p01_32

private noncomputable def v01_24 : Nat :=
  sevenBlock! data 1934 18 0 1 24 8 v01_32

private theorem p01_24 :
    Dense.pack ((data.drop 24).take 8) 1934 18 0 1 v01_32 = v01_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_24 : Dense.pack (data.drop 24) 1934 18 0 1 0 = v01_24 :=
  Dense.suffix (start := 24) (count := 8) q01_32 p01_24

private noncomputable def v01_16 : Nat :=
  sevenBlock! data 1934 18 0 1 16 8 v01_24

private theorem p01_16 :
    Dense.pack ((data.drop 16).take 8) 1934 18 0 1 v01_24 = v01_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_16 : Dense.pack (data.drop 16) 1934 18 0 1 0 = v01_16 :=
  Dense.suffix (start := 16) (count := 8) q01_24 p01_16

private noncomputable def v01_8 : Nat :=
  sevenBlock! data 1934 18 0 1 8 8 v01_16

private theorem p01_8 :
    Dense.pack ((data.drop 8).take 8) 1934 18 0 1 v01_16 = v01_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_8 : Dense.pack (data.drop 8) 1934 18 0 1 0 = v01_8 :=
  Dense.suffix (start := 8) (count := 8) q01_16 p01_8

private theorem p01_0 : Dense.pack (data.take 8) 1934 18 0 1 v01_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed01 : Dense.widePack data 1934 18 0 1 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q01_8 p01_0

private noncomputable def v02_104 : Nat :=
  sevenBlock! data 1934 36 0 2 104 5 0

private theorem q02_104 : Dense.pack (data.drop 104) 1934 36 0 2 0 = v02_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v02_96 : Nat :=
  sevenBlock! data 1934 36 0 2 96 8 v02_104

private theorem p02_96 :
    Dense.pack ((data.drop 96).take 8) 1934 36 0 2 v02_104 = v02_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_96 : Dense.pack (data.drop 96) 1934 36 0 2 0 = v02_96 :=
  Dense.suffix (start := 96) (count := 8) q02_104 p02_96

private noncomputable def v02_88 : Nat :=
  sevenBlock! data 1934 36 0 2 88 8 v02_96

private theorem p02_88 :
    Dense.pack ((data.drop 88).take 8) 1934 36 0 2 v02_96 = v02_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_88 : Dense.pack (data.drop 88) 1934 36 0 2 0 = v02_88 :=
  Dense.suffix (start := 88) (count := 8) q02_96 p02_88

private noncomputable def v02_80 : Nat :=
  sevenBlock! data 1934 36 0 2 80 8 v02_88

private theorem p02_80 :
    Dense.pack ((data.drop 80).take 8) 1934 36 0 2 v02_88 = v02_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_80 : Dense.pack (data.drop 80) 1934 36 0 2 0 = v02_80 :=
  Dense.suffix (start := 80) (count := 8) q02_88 p02_80

private noncomputable def v02_72 : Nat :=
  sevenBlock! data 1934 36 0 2 72 8 v02_80

private theorem p02_72 :
    Dense.pack ((data.drop 72).take 8) 1934 36 0 2 v02_80 = v02_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_72 : Dense.pack (data.drop 72) 1934 36 0 2 0 = v02_72 :=
  Dense.suffix (start := 72) (count := 8) q02_80 p02_72

private noncomputable def v02_64 : Nat :=
  sevenBlock! data 1934 36 0 2 64 8 v02_72

private theorem p02_64 :
    Dense.pack ((data.drop 64).take 8) 1934 36 0 2 v02_72 = v02_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_64 : Dense.pack (data.drop 64) 1934 36 0 2 0 = v02_64 :=
  Dense.suffix (start := 64) (count := 8) q02_72 p02_64

private noncomputable def v02_56 : Nat :=
  sevenBlock! data 1934 36 0 2 56 8 v02_64

private theorem p02_56 :
    Dense.pack ((data.drop 56).take 8) 1934 36 0 2 v02_64 = v02_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_56 : Dense.pack (data.drop 56) 1934 36 0 2 0 = v02_56 :=
  Dense.suffix (start := 56) (count := 8) q02_64 p02_56

private noncomputable def v02_48 : Nat :=
  sevenBlock! data 1934 36 0 2 48 8 v02_56

private theorem p02_48 :
    Dense.pack ((data.drop 48).take 8) 1934 36 0 2 v02_56 = v02_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_48 : Dense.pack (data.drop 48) 1934 36 0 2 0 = v02_48 :=
  Dense.suffix (start := 48) (count := 8) q02_56 p02_48

private noncomputable def v02_40 : Nat :=
  sevenBlock! data 1934 36 0 2 40 8 v02_48

private theorem p02_40 :
    Dense.pack ((data.drop 40).take 8) 1934 36 0 2 v02_48 = v02_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_40 : Dense.pack (data.drop 40) 1934 36 0 2 0 = v02_40 :=
  Dense.suffix (start := 40) (count := 8) q02_48 p02_40

private noncomputable def v02_32 : Nat :=
  sevenBlock! data 1934 36 0 2 32 8 v02_40

private theorem p02_32 :
    Dense.pack ((data.drop 32).take 8) 1934 36 0 2 v02_40 = v02_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_32 : Dense.pack (data.drop 32) 1934 36 0 2 0 = v02_32 :=
  Dense.suffix (start := 32) (count := 8) q02_40 p02_32

private noncomputable def v02_24 : Nat :=
  sevenBlock! data 1934 36 0 2 24 8 v02_32

private theorem p02_24 :
    Dense.pack ((data.drop 24).take 8) 1934 36 0 2 v02_32 = v02_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_24 : Dense.pack (data.drop 24) 1934 36 0 2 0 = v02_24 :=
  Dense.suffix (start := 24) (count := 8) q02_32 p02_24

private noncomputable def v02_16 : Nat :=
  sevenBlock! data 1934 36 0 2 16 8 v02_24

private theorem p02_16 :
    Dense.pack ((data.drop 16).take 8) 1934 36 0 2 v02_24 = v02_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_16 : Dense.pack (data.drop 16) 1934 36 0 2 0 = v02_16 :=
  Dense.suffix (start := 16) (count := 8) q02_24 p02_16

private noncomputable def v02_8 : Nat :=
  sevenBlock! data 1934 36 0 2 8 8 v02_16

private theorem p02_8 :
    Dense.pack ((data.drop 8).take 8) 1934 36 0 2 v02_16 = v02_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q02_8 : Dense.pack (data.drop 8) 1934 36 0 2 0 = v02_8 :=
  Dense.suffix (start := 8) (count := 8) q02_16 p02_8

private theorem p02_0 : Dense.pack (data.take 8) 1934 36 0 2 v02_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed02 : Dense.widePack data 1934 36 0 2 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q02_8 p02_0

private noncomputable def v03_104 : Nat :=
  sevenBlock! data 1934 7 0 3 104 5 0

private theorem q03_104 : Dense.pack (data.drop 104) 1934 7 0 3 0 = v03_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v03_96 : Nat :=
  sevenBlock! data 1934 7 0 3 96 8 v03_104

private theorem p03_96 :
    Dense.pack ((data.drop 96).take 8) 1934 7 0 3 v03_104 = v03_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_96 : Dense.pack (data.drop 96) 1934 7 0 3 0 = v03_96 :=
  Dense.suffix (start := 96) (count := 8) q03_104 p03_96

private noncomputable def v03_88 : Nat :=
  sevenBlock! data 1934 7 0 3 88 8 v03_96

private theorem p03_88 :
    Dense.pack ((data.drop 88).take 8) 1934 7 0 3 v03_96 = v03_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_88 : Dense.pack (data.drop 88) 1934 7 0 3 0 = v03_88 :=
  Dense.suffix (start := 88) (count := 8) q03_96 p03_88

private noncomputable def v03_80 : Nat :=
  sevenBlock! data 1934 7 0 3 80 8 v03_88

private theorem p03_80 :
    Dense.pack ((data.drop 80).take 8) 1934 7 0 3 v03_88 = v03_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_80 : Dense.pack (data.drop 80) 1934 7 0 3 0 = v03_80 :=
  Dense.suffix (start := 80) (count := 8) q03_88 p03_80

private noncomputable def v03_72 : Nat :=
  sevenBlock! data 1934 7 0 3 72 8 v03_80

private theorem p03_72 :
    Dense.pack ((data.drop 72).take 8) 1934 7 0 3 v03_80 = v03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_72 : Dense.pack (data.drop 72) 1934 7 0 3 0 = v03_72 :=
  Dense.suffix (start := 72) (count := 8) q03_80 p03_72

private noncomputable def v03_64 : Nat :=
  sevenBlock! data 1934 7 0 3 64 8 v03_72

private theorem p03_64 :
    Dense.pack ((data.drop 64).take 8) 1934 7 0 3 v03_72 = v03_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_64 : Dense.pack (data.drop 64) 1934 7 0 3 0 = v03_64 :=
  Dense.suffix (start := 64) (count := 8) q03_72 p03_64

private noncomputable def v03_56 : Nat :=
  sevenBlock! data 1934 7 0 3 56 8 v03_64

private theorem p03_56 :
    Dense.pack ((data.drop 56).take 8) 1934 7 0 3 v03_64 = v03_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_56 : Dense.pack (data.drop 56) 1934 7 0 3 0 = v03_56 :=
  Dense.suffix (start := 56) (count := 8) q03_64 p03_56

private noncomputable def v03_48 : Nat :=
  sevenBlock! data 1934 7 0 3 48 8 v03_56

private theorem p03_48 :
    Dense.pack ((data.drop 48).take 8) 1934 7 0 3 v03_56 = v03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_48 : Dense.pack (data.drop 48) 1934 7 0 3 0 = v03_48 :=
  Dense.suffix (start := 48) (count := 8) q03_56 p03_48

private noncomputable def v03_40 : Nat :=
  sevenBlock! data 1934 7 0 3 40 8 v03_48

private theorem p03_40 :
    Dense.pack ((data.drop 40).take 8) 1934 7 0 3 v03_48 = v03_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_40 : Dense.pack (data.drop 40) 1934 7 0 3 0 = v03_40 :=
  Dense.suffix (start := 40) (count := 8) q03_48 p03_40

private noncomputable def v03_32 : Nat :=
  sevenBlock! data 1934 7 0 3 32 8 v03_40

private theorem p03_32 :
    Dense.pack ((data.drop 32).take 8) 1934 7 0 3 v03_40 = v03_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_32 : Dense.pack (data.drop 32) 1934 7 0 3 0 = v03_32 :=
  Dense.suffix (start := 32) (count := 8) q03_40 p03_32

private noncomputable def v03_24 : Nat :=
  sevenBlock! data 1934 7 0 3 24 8 v03_32

private theorem p03_24 :
    Dense.pack ((data.drop 24).take 8) 1934 7 0 3 v03_32 = v03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_24 : Dense.pack (data.drop 24) 1934 7 0 3 0 = v03_24 :=
  Dense.suffix (start := 24) (count := 8) q03_32 p03_24

private noncomputable def v03_16 : Nat :=
  sevenBlock! data 1934 7 0 3 16 8 v03_24

private theorem p03_16 :
    Dense.pack ((data.drop 16).take 8) 1934 7 0 3 v03_24 = v03_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_16 : Dense.pack (data.drop 16) 1934 7 0 3 0 = v03_16 :=
  Dense.suffix (start := 16) (count := 8) q03_24 p03_16

private noncomputable def v03_8 : Nat :=
  sevenBlock! data 1934 7 0 3 8 8 v03_16

private theorem p03_8 :
    Dense.pack ((data.drop 8).take 8) 1934 7 0 3 v03_16 = v03_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_8 : Dense.pack (data.drop 8) 1934 7 0 3 0 = v03_8 :=
  Dense.suffix (start := 8) (count := 8) q03_16 p03_8

private theorem p03_0 : Dense.pack (data.take 8) 1934 7 0 3 v03_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed03 : Dense.widePack data 1934 7 0 3 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q03_8 p03_0

private noncomputable def v04_104 : Nat :=
  sevenBlock! data 1934 7 0 4 104 5 0

private theorem q04_104 : Dense.pack (data.drop 104) 1934 7 0 4 0 = v04_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v04_96 : Nat :=
  sevenBlock! data 1934 7 0 4 96 8 v04_104

private theorem p04_96 :
    Dense.pack ((data.drop 96).take 8) 1934 7 0 4 v04_104 = v04_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_96 : Dense.pack (data.drop 96) 1934 7 0 4 0 = v04_96 :=
  Dense.suffix (start := 96) (count := 8) q04_104 p04_96

private noncomputable def v04_88 : Nat :=
  sevenBlock! data 1934 7 0 4 88 8 v04_96

private theorem p04_88 :
    Dense.pack ((data.drop 88).take 8) 1934 7 0 4 v04_96 = v04_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_88 : Dense.pack (data.drop 88) 1934 7 0 4 0 = v04_88 :=
  Dense.suffix (start := 88) (count := 8) q04_96 p04_88

private noncomputable def v04_80 : Nat :=
  sevenBlock! data 1934 7 0 4 80 8 v04_88

private theorem p04_80 :
    Dense.pack ((data.drop 80).take 8) 1934 7 0 4 v04_88 = v04_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_80 : Dense.pack (data.drop 80) 1934 7 0 4 0 = v04_80 :=
  Dense.suffix (start := 80) (count := 8) q04_88 p04_80

private noncomputable def v04_72 : Nat :=
  sevenBlock! data 1934 7 0 4 72 8 v04_80

private theorem p04_72 :
    Dense.pack ((data.drop 72).take 8) 1934 7 0 4 v04_80 = v04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_72 : Dense.pack (data.drop 72) 1934 7 0 4 0 = v04_72 :=
  Dense.suffix (start := 72) (count := 8) q04_80 p04_72

private noncomputable def v04_64 : Nat :=
  sevenBlock! data 1934 7 0 4 64 8 v04_72

private theorem p04_64 :
    Dense.pack ((data.drop 64).take 8) 1934 7 0 4 v04_72 = v04_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_64 : Dense.pack (data.drop 64) 1934 7 0 4 0 = v04_64 :=
  Dense.suffix (start := 64) (count := 8) q04_72 p04_64

private noncomputable def v04_56 : Nat :=
  sevenBlock! data 1934 7 0 4 56 8 v04_64

private theorem p04_56 :
    Dense.pack ((data.drop 56).take 8) 1934 7 0 4 v04_64 = v04_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_56 : Dense.pack (data.drop 56) 1934 7 0 4 0 = v04_56 :=
  Dense.suffix (start := 56) (count := 8) q04_64 p04_56

private noncomputable def v04_48 : Nat :=
  sevenBlock! data 1934 7 0 4 48 8 v04_56

private theorem p04_48 :
    Dense.pack ((data.drop 48).take 8) 1934 7 0 4 v04_56 = v04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_48 : Dense.pack (data.drop 48) 1934 7 0 4 0 = v04_48 :=
  Dense.suffix (start := 48) (count := 8) q04_56 p04_48

private noncomputable def v04_40 : Nat :=
  sevenBlock! data 1934 7 0 4 40 8 v04_48

private theorem p04_40 :
    Dense.pack ((data.drop 40).take 8) 1934 7 0 4 v04_48 = v04_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_40 : Dense.pack (data.drop 40) 1934 7 0 4 0 = v04_40 :=
  Dense.suffix (start := 40) (count := 8) q04_48 p04_40

private noncomputable def v04_32 : Nat :=
  sevenBlock! data 1934 7 0 4 32 8 v04_40

private theorem p04_32 :
    Dense.pack ((data.drop 32).take 8) 1934 7 0 4 v04_40 = v04_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_32 : Dense.pack (data.drop 32) 1934 7 0 4 0 = v04_32 :=
  Dense.suffix (start := 32) (count := 8) q04_40 p04_32

private noncomputable def v04_24 : Nat :=
  sevenBlock! data 1934 7 0 4 24 8 v04_32

private theorem p04_24 :
    Dense.pack ((data.drop 24).take 8) 1934 7 0 4 v04_32 = v04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_24 : Dense.pack (data.drop 24) 1934 7 0 4 0 = v04_24 :=
  Dense.suffix (start := 24) (count := 8) q04_32 p04_24

private noncomputable def v04_16 : Nat :=
  sevenBlock! data 1934 7 0 4 16 8 v04_24

private theorem p04_16 :
    Dense.pack ((data.drop 16).take 8) 1934 7 0 4 v04_24 = v04_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_16 : Dense.pack (data.drop 16) 1934 7 0 4 0 = v04_16 :=
  Dense.suffix (start := 16) (count := 8) q04_24 p04_16

private noncomputable def v04_8 : Nat :=
  sevenBlock! data 1934 7 0 4 8 8 v04_16

private theorem p04_8 :
    Dense.pack ((data.drop 8).take 8) 1934 7 0 4 v04_16 = v04_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_8 : Dense.pack (data.drop 8) 1934 7 0 4 0 = v04_8 :=
  Dense.suffix (start := 8) (count := 8) q04_16 p04_8

private theorem p04_0 : Dense.pack (data.take 8) 1934 7 0 4 v04_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed04 : Dense.widePack data 1934 7 0 4 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q04_8 p04_0

private noncomputable def v05_104 : Nat :=
  sevenBlock! data 1934 11 0 5 104 5 0

private theorem q05_104 : Dense.pack (data.drop 104) 1934 11 0 5 0 = v05_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v05_96 : Nat :=
  sevenBlock! data 1934 11 0 5 96 8 v05_104

private theorem p05_96 :
    Dense.pack ((data.drop 96).take 8) 1934 11 0 5 v05_104 = v05_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_96 : Dense.pack (data.drop 96) 1934 11 0 5 0 = v05_96 :=
  Dense.suffix (start := 96) (count := 8) q05_104 p05_96

private noncomputable def v05_88 : Nat :=
  sevenBlock! data 1934 11 0 5 88 8 v05_96

private theorem p05_88 :
    Dense.pack ((data.drop 88).take 8) 1934 11 0 5 v05_96 = v05_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_88 : Dense.pack (data.drop 88) 1934 11 0 5 0 = v05_88 :=
  Dense.suffix (start := 88) (count := 8) q05_96 p05_88

private noncomputable def v05_80 : Nat :=
  sevenBlock! data 1934 11 0 5 80 8 v05_88

private theorem p05_80 :
    Dense.pack ((data.drop 80).take 8) 1934 11 0 5 v05_88 = v05_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_80 : Dense.pack (data.drop 80) 1934 11 0 5 0 = v05_80 :=
  Dense.suffix (start := 80) (count := 8) q05_88 p05_80

private noncomputable def v05_72 : Nat :=
  sevenBlock! data 1934 11 0 5 72 8 v05_80

private theorem p05_72 :
    Dense.pack ((data.drop 72).take 8) 1934 11 0 5 v05_80 = v05_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_72 : Dense.pack (data.drop 72) 1934 11 0 5 0 = v05_72 :=
  Dense.suffix (start := 72) (count := 8) q05_80 p05_72

private noncomputable def v05_64 : Nat :=
  sevenBlock! data 1934 11 0 5 64 8 v05_72

private theorem p05_64 :
    Dense.pack ((data.drop 64).take 8) 1934 11 0 5 v05_72 = v05_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_64 : Dense.pack (data.drop 64) 1934 11 0 5 0 = v05_64 :=
  Dense.suffix (start := 64) (count := 8) q05_72 p05_64

private noncomputable def v05_56 : Nat :=
  sevenBlock! data 1934 11 0 5 56 8 v05_64

private theorem p05_56 :
    Dense.pack ((data.drop 56).take 8) 1934 11 0 5 v05_64 = v05_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_56 : Dense.pack (data.drop 56) 1934 11 0 5 0 = v05_56 :=
  Dense.suffix (start := 56) (count := 8) q05_64 p05_56

private noncomputable def v05_48 : Nat :=
  sevenBlock! data 1934 11 0 5 48 8 v05_56

private theorem p05_48 :
    Dense.pack ((data.drop 48).take 8) 1934 11 0 5 v05_56 = v05_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_48 : Dense.pack (data.drop 48) 1934 11 0 5 0 = v05_48 :=
  Dense.suffix (start := 48) (count := 8) q05_56 p05_48

private noncomputable def v05_40 : Nat :=
  sevenBlock! data 1934 11 0 5 40 8 v05_48

private theorem p05_40 :
    Dense.pack ((data.drop 40).take 8) 1934 11 0 5 v05_48 = v05_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_40 : Dense.pack (data.drop 40) 1934 11 0 5 0 = v05_40 :=
  Dense.suffix (start := 40) (count := 8) q05_48 p05_40

private noncomputable def v05_32 : Nat :=
  sevenBlock! data 1934 11 0 5 32 8 v05_40

private theorem p05_32 :
    Dense.pack ((data.drop 32).take 8) 1934 11 0 5 v05_40 = v05_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_32 : Dense.pack (data.drop 32) 1934 11 0 5 0 = v05_32 :=
  Dense.suffix (start := 32) (count := 8) q05_40 p05_32

private noncomputable def v05_24 : Nat :=
  sevenBlock! data 1934 11 0 5 24 8 v05_32

private theorem p05_24 :
    Dense.pack ((data.drop 24).take 8) 1934 11 0 5 v05_32 = v05_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_24 : Dense.pack (data.drop 24) 1934 11 0 5 0 = v05_24 :=
  Dense.suffix (start := 24) (count := 8) q05_32 p05_24

private noncomputable def v05_16 : Nat :=
  sevenBlock! data 1934 11 0 5 16 8 v05_24

private theorem p05_16 :
    Dense.pack ((data.drop 16).take 8) 1934 11 0 5 v05_24 = v05_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_16 : Dense.pack (data.drop 16) 1934 11 0 5 0 = v05_16 :=
  Dense.suffix (start := 16) (count := 8) q05_24 p05_16

private noncomputable def v05_8 : Nat :=
  sevenBlock! data 1934 11 0 5 8 8 v05_16

private theorem p05_8 :
    Dense.pack ((data.drop 8).take 8) 1934 11 0 5 v05_16 = v05_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_8 : Dense.pack (data.drop 8) 1934 11 0 5 0 = v05_8 :=
  Dense.suffix (start := 8) (count := 8) q05_16 p05_8

private theorem p05_0 : Dense.pack (data.take 8) 1934 11 0 5 v05_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed05 : Dense.widePack data 1934 11 0 5 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q05_8 p05_0

private noncomputable def v06_104 : Nat :=
  sevenBlock! data 1934 6 0 6 104 5 0

private theorem q06_104 : Dense.pack (data.drop 104) 1934 6 0 6 0 = v06_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v06_96 : Nat :=
  sevenBlock! data 1934 6 0 6 96 8 v06_104

private theorem p06_96 :
    Dense.pack ((data.drop 96).take 8) 1934 6 0 6 v06_104 = v06_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_96 : Dense.pack (data.drop 96) 1934 6 0 6 0 = v06_96 :=
  Dense.suffix (start := 96) (count := 8) q06_104 p06_96

private noncomputable def v06_88 : Nat :=
  sevenBlock! data 1934 6 0 6 88 8 v06_96

private theorem p06_88 :
    Dense.pack ((data.drop 88).take 8) 1934 6 0 6 v06_96 = v06_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_88 : Dense.pack (data.drop 88) 1934 6 0 6 0 = v06_88 :=
  Dense.suffix (start := 88) (count := 8) q06_96 p06_88

private noncomputable def v06_80 : Nat :=
  sevenBlock! data 1934 6 0 6 80 8 v06_88

private theorem p06_80 :
    Dense.pack ((data.drop 80).take 8) 1934 6 0 6 v06_88 = v06_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_80 : Dense.pack (data.drop 80) 1934 6 0 6 0 = v06_80 :=
  Dense.suffix (start := 80) (count := 8) q06_88 p06_80

private noncomputable def v06_72 : Nat :=
  sevenBlock! data 1934 6 0 6 72 8 v06_80

private theorem p06_72 :
    Dense.pack ((data.drop 72).take 8) 1934 6 0 6 v06_80 = v06_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_72 : Dense.pack (data.drop 72) 1934 6 0 6 0 = v06_72 :=
  Dense.suffix (start := 72) (count := 8) q06_80 p06_72

private noncomputable def v06_64 : Nat :=
  sevenBlock! data 1934 6 0 6 64 8 v06_72

private theorem p06_64 :
    Dense.pack ((data.drop 64).take 8) 1934 6 0 6 v06_72 = v06_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_64 : Dense.pack (data.drop 64) 1934 6 0 6 0 = v06_64 :=
  Dense.suffix (start := 64) (count := 8) q06_72 p06_64

private noncomputable def v06_56 : Nat :=
  sevenBlock! data 1934 6 0 6 56 8 v06_64

private theorem p06_56 :
    Dense.pack ((data.drop 56).take 8) 1934 6 0 6 v06_64 = v06_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_56 : Dense.pack (data.drop 56) 1934 6 0 6 0 = v06_56 :=
  Dense.suffix (start := 56) (count := 8) q06_64 p06_56

private noncomputable def v06_48 : Nat :=
  sevenBlock! data 1934 6 0 6 48 8 v06_56

private theorem p06_48 :
    Dense.pack ((data.drop 48).take 8) 1934 6 0 6 v06_56 = v06_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_48 : Dense.pack (data.drop 48) 1934 6 0 6 0 = v06_48 :=
  Dense.suffix (start := 48) (count := 8) q06_56 p06_48

private noncomputable def v06_40 : Nat :=
  sevenBlock! data 1934 6 0 6 40 8 v06_48

private theorem p06_40 :
    Dense.pack ((data.drop 40).take 8) 1934 6 0 6 v06_48 = v06_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_40 : Dense.pack (data.drop 40) 1934 6 0 6 0 = v06_40 :=
  Dense.suffix (start := 40) (count := 8) q06_48 p06_40

private noncomputable def v06_32 : Nat :=
  sevenBlock! data 1934 6 0 6 32 8 v06_40

private theorem p06_32 :
    Dense.pack ((data.drop 32).take 8) 1934 6 0 6 v06_40 = v06_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_32 : Dense.pack (data.drop 32) 1934 6 0 6 0 = v06_32 :=
  Dense.suffix (start := 32) (count := 8) q06_40 p06_32

private noncomputable def v06_24 : Nat :=
  sevenBlock! data 1934 6 0 6 24 8 v06_32

private theorem p06_24 :
    Dense.pack ((data.drop 24).take 8) 1934 6 0 6 v06_32 = v06_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_24 : Dense.pack (data.drop 24) 1934 6 0 6 0 = v06_24 :=
  Dense.suffix (start := 24) (count := 8) q06_32 p06_24

private noncomputable def v06_16 : Nat :=
  sevenBlock! data 1934 6 0 6 16 8 v06_24

private theorem p06_16 :
    Dense.pack ((data.drop 16).take 8) 1934 6 0 6 v06_24 = v06_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_16 : Dense.pack (data.drop 16) 1934 6 0 6 0 = v06_16 :=
  Dense.suffix (start := 16) (count := 8) q06_24 p06_16

private noncomputable def v06_8 : Nat :=
  sevenBlock! data 1934 6 0 6 8 8 v06_16

private theorem p06_8 :
    Dense.pack ((data.drop 8).take 8) 1934 6 0 6 v06_16 = v06_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_8 : Dense.pack (data.drop 8) 1934 6 0 6 0 = v06_8 :=
  Dense.suffix (start := 8) (count := 8) q06_16 p06_8

private theorem p06_0 : Dense.pack (data.take 8) 1934 6 0 6 v06_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed06 : Dense.widePack data 1934 6 0 6 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q06_8 p06_0

private noncomputable def v07_104 : Nat :=
  sevenBlock! data 1934 2 0 7 104 5 0

private theorem q07_104 : Dense.pack (data.drop 104) 1934 2 0 7 0 = v07_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v07_96 : Nat :=
  sevenBlock! data 1934 2 0 7 96 8 v07_104

private theorem p07_96 :
    Dense.pack ((data.drop 96).take 8) 1934 2 0 7 v07_104 = v07_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_96 : Dense.pack (data.drop 96) 1934 2 0 7 0 = v07_96 :=
  Dense.suffix (start := 96) (count := 8) q07_104 p07_96

private noncomputable def v07_88 : Nat :=
  sevenBlock! data 1934 2 0 7 88 8 v07_96

private theorem p07_88 :
    Dense.pack ((data.drop 88).take 8) 1934 2 0 7 v07_96 = v07_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_88 : Dense.pack (data.drop 88) 1934 2 0 7 0 = v07_88 :=
  Dense.suffix (start := 88) (count := 8) q07_96 p07_88

private noncomputable def v07_80 : Nat :=
  sevenBlock! data 1934 2 0 7 80 8 v07_88

private theorem p07_80 :
    Dense.pack ((data.drop 80).take 8) 1934 2 0 7 v07_88 = v07_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_80 : Dense.pack (data.drop 80) 1934 2 0 7 0 = v07_80 :=
  Dense.suffix (start := 80) (count := 8) q07_88 p07_80

private noncomputable def v07_72 : Nat :=
  sevenBlock! data 1934 2 0 7 72 8 v07_80

private theorem p07_72 :
    Dense.pack ((data.drop 72).take 8) 1934 2 0 7 v07_80 = v07_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_72 : Dense.pack (data.drop 72) 1934 2 0 7 0 = v07_72 :=
  Dense.suffix (start := 72) (count := 8) q07_80 p07_72

private noncomputable def v07_64 : Nat :=
  sevenBlock! data 1934 2 0 7 64 8 v07_72

private theorem p07_64 :
    Dense.pack ((data.drop 64).take 8) 1934 2 0 7 v07_72 = v07_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_64 : Dense.pack (data.drop 64) 1934 2 0 7 0 = v07_64 :=
  Dense.suffix (start := 64) (count := 8) q07_72 p07_64

private noncomputable def v07_56 : Nat :=
  sevenBlock! data 1934 2 0 7 56 8 v07_64

private theorem p07_56 :
    Dense.pack ((data.drop 56).take 8) 1934 2 0 7 v07_64 = v07_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_56 : Dense.pack (data.drop 56) 1934 2 0 7 0 = v07_56 :=
  Dense.suffix (start := 56) (count := 8) q07_64 p07_56

private noncomputable def v07_48 : Nat :=
  sevenBlock! data 1934 2 0 7 48 8 v07_56

private theorem p07_48 :
    Dense.pack ((data.drop 48).take 8) 1934 2 0 7 v07_56 = v07_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_48 : Dense.pack (data.drop 48) 1934 2 0 7 0 = v07_48 :=
  Dense.suffix (start := 48) (count := 8) q07_56 p07_48

private noncomputable def v07_40 : Nat :=
  sevenBlock! data 1934 2 0 7 40 8 v07_48

private theorem p07_40 :
    Dense.pack ((data.drop 40).take 8) 1934 2 0 7 v07_48 = v07_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_40 : Dense.pack (data.drop 40) 1934 2 0 7 0 = v07_40 :=
  Dense.suffix (start := 40) (count := 8) q07_48 p07_40

private noncomputable def v07_32 : Nat :=
  sevenBlock! data 1934 2 0 7 32 8 v07_40

private theorem p07_32 :
    Dense.pack ((data.drop 32).take 8) 1934 2 0 7 v07_40 = v07_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_32 : Dense.pack (data.drop 32) 1934 2 0 7 0 = v07_32 :=
  Dense.suffix (start := 32) (count := 8) q07_40 p07_32

private noncomputable def v07_24 : Nat :=
  sevenBlock! data 1934 2 0 7 24 8 v07_32

private theorem p07_24 :
    Dense.pack ((data.drop 24).take 8) 1934 2 0 7 v07_32 = v07_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_24 : Dense.pack (data.drop 24) 1934 2 0 7 0 = v07_24 :=
  Dense.suffix (start := 24) (count := 8) q07_32 p07_24

private noncomputable def v07_16 : Nat :=
  sevenBlock! data 1934 2 0 7 16 8 v07_24

private theorem p07_16 :
    Dense.pack ((data.drop 16).take 8) 1934 2 0 7 v07_24 = v07_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_16 : Dense.pack (data.drop 16) 1934 2 0 7 0 = v07_16 :=
  Dense.suffix (start := 16) (count := 8) q07_24 p07_16

private noncomputable def v07_8 : Nat :=
  sevenBlock! data 1934 2 0 7 8 8 v07_16

private theorem p07_8 :
    Dense.pack ((data.drop 8).take 8) 1934 2 0 7 v07_16 = v07_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_8 : Dense.pack (data.drop 8) 1934 2 0 7 0 = v07_8 :=
  Dense.suffix (start := 8) (count := 8) q07_16 p07_8

private theorem p07_0 : Dense.pack (data.take 8) 1934 2 0 7 v07_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed07 : Dense.widePack data 1934 2 0 7 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q07_8 p07_0

private noncomputable def v10_104 : Nat :=
  sevenBlock! data 1934 18 1 0 104 5 0

private theorem q10_104 : Dense.pack (data.drop 104) 1934 18 1 0 0 = v10_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v10_96 : Nat :=
  sevenBlock! data 1934 18 1 0 96 8 v10_104

private theorem p10_96 :
    Dense.pack ((data.drop 96).take 8) 1934 18 1 0 v10_104 = v10_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_96 : Dense.pack (data.drop 96) 1934 18 1 0 0 = v10_96 :=
  Dense.suffix (start := 96) (count := 8) q10_104 p10_96

private noncomputable def v10_88 : Nat :=
  sevenBlock! data 1934 18 1 0 88 8 v10_96

private theorem p10_88 :
    Dense.pack ((data.drop 88).take 8) 1934 18 1 0 v10_96 = v10_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_88 : Dense.pack (data.drop 88) 1934 18 1 0 0 = v10_88 :=
  Dense.suffix (start := 88) (count := 8) q10_96 p10_88

private noncomputable def v10_80 : Nat :=
  sevenBlock! data 1934 18 1 0 80 8 v10_88

private theorem p10_80 :
    Dense.pack ((data.drop 80).take 8) 1934 18 1 0 v10_88 = v10_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_80 : Dense.pack (data.drop 80) 1934 18 1 0 0 = v10_80 :=
  Dense.suffix (start := 80) (count := 8) q10_88 p10_80

private noncomputable def v10_72 : Nat :=
  sevenBlock! data 1934 18 1 0 72 8 v10_80

private theorem p10_72 :
    Dense.pack ((data.drop 72).take 8) 1934 18 1 0 v10_80 = v10_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_72 : Dense.pack (data.drop 72) 1934 18 1 0 0 = v10_72 :=
  Dense.suffix (start := 72) (count := 8) q10_80 p10_72

private noncomputable def v10_64 : Nat :=
  sevenBlock! data 1934 18 1 0 64 8 v10_72

private theorem p10_64 :
    Dense.pack ((data.drop 64).take 8) 1934 18 1 0 v10_72 = v10_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_64 : Dense.pack (data.drop 64) 1934 18 1 0 0 = v10_64 :=
  Dense.suffix (start := 64) (count := 8) q10_72 p10_64

private noncomputable def v10_56 : Nat :=
  sevenBlock! data 1934 18 1 0 56 8 v10_64

private theorem p10_56 :
    Dense.pack ((data.drop 56).take 8) 1934 18 1 0 v10_64 = v10_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_56 : Dense.pack (data.drop 56) 1934 18 1 0 0 = v10_56 :=
  Dense.suffix (start := 56) (count := 8) q10_64 p10_56

private noncomputable def v10_48 : Nat :=
  sevenBlock! data 1934 18 1 0 48 8 v10_56

private theorem p10_48 :
    Dense.pack ((data.drop 48).take 8) 1934 18 1 0 v10_56 = v10_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_48 : Dense.pack (data.drop 48) 1934 18 1 0 0 = v10_48 :=
  Dense.suffix (start := 48) (count := 8) q10_56 p10_48

private noncomputable def v10_40 : Nat :=
  sevenBlock! data 1934 18 1 0 40 8 v10_48

private theorem p10_40 :
    Dense.pack ((data.drop 40).take 8) 1934 18 1 0 v10_48 = v10_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_40 : Dense.pack (data.drop 40) 1934 18 1 0 0 = v10_40 :=
  Dense.suffix (start := 40) (count := 8) q10_48 p10_40

private noncomputable def v10_32 : Nat :=
  sevenBlock! data 1934 18 1 0 32 8 v10_40

private theorem p10_32 :
    Dense.pack ((data.drop 32).take 8) 1934 18 1 0 v10_40 = v10_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_32 : Dense.pack (data.drop 32) 1934 18 1 0 0 = v10_32 :=
  Dense.suffix (start := 32) (count := 8) q10_40 p10_32

private noncomputable def v10_24 : Nat :=
  sevenBlock! data 1934 18 1 0 24 8 v10_32

private theorem p10_24 :
    Dense.pack ((data.drop 24).take 8) 1934 18 1 0 v10_32 = v10_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_24 : Dense.pack (data.drop 24) 1934 18 1 0 0 = v10_24 :=
  Dense.suffix (start := 24) (count := 8) q10_32 p10_24

private noncomputable def v10_16 : Nat :=
  sevenBlock! data 1934 18 1 0 16 8 v10_24

private theorem p10_16 :
    Dense.pack ((data.drop 16).take 8) 1934 18 1 0 v10_24 = v10_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_16 : Dense.pack (data.drop 16) 1934 18 1 0 0 = v10_16 :=
  Dense.suffix (start := 16) (count := 8) q10_24 p10_16

private noncomputable def v10_8 : Nat :=
  sevenBlock! data 1934 18 1 0 8 8 v10_16

private theorem p10_8 :
    Dense.pack ((data.drop 8).take 8) 1934 18 1 0 v10_16 = v10_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_8 : Dense.pack (data.drop 8) 1934 18 1 0 0 = v10_8 :=
  Dense.suffix (start := 8) (count := 8) q10_16 p10_8

private theorem p10_0 : Dense.pack (data.take 8) 1934 18 1 0 v10_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed10 : Dense.widePack data 1934 18 1 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q10_8 p10_0

private noncomputable def v11_104 : Nat :=
  sevenBlock! data 1934 35 1 1 104 5 0

private theorem q11_104 : Dense.pack (data.drop 104) 1934 35 1 1 0 = v11_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v11_96 : Nat :=
  sevenBlock! data 1934 35 1 1 96 8 v11_104

private theorem p11_96 :
    Dense.pack ((data.drop 96).take 8) 1934 35 1 1 v11_104 = v11_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_96 : Dense.pack (data.drop 96) 1934 35 1 1 0 = v11_96 :=
  Dense.suffix (start := 96) (count := 8) q11_104 p11_96

private noncomputable def v11_88 : Nat :=
  sevenBlock! data 1934 35 1 1 88 8 v11_96

private theorem p11_88 :
    Dense.pack ((data.drop 88).take 8) 1934 35 1 1 v11_96 = v11_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_88 : Dense.pack (data.drop 88) 1934 35 1 1 0 = v11_88 :=
  Dense.suffix (start := 88) (count := 8) q11_96 p11_88

private noncomputable def v11_80 : Nat :=
  sevenBlock! data 1934 35 1 1 80 8 v11_88

private theorem p11_80 :
    Dense.pack ((data.drop 80).take 8) 1934 35 1 1 v11_88 = v11_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_80 : Dense.pack (data.drop 80) 1934 35 1 1 0 = v11_80 :=
  Dense.suffix (start := 80) (count := 8) q11_88 p11_80

private noncomputable def v11_72 : Nat :=
  sevenBlock! data 1934 35 1 1 72 8 v11_80

private theorem p11_72 :
    Dense.pack ((data.drop 72).take 8) 1934 35 1 1 v11_80 = v11_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_72 : Dense.pack (data.drop 72) 1934 35 1 1 0 = v11_72 :=
  Dense.suffix (start := 72) (count := 8) q11_80 p11_72

private noncomputable def v11_64 : Nat :=
  sevenBlock! data 1934 35 1 1 64 8 v11_72

private theorem p11_64 :
    Dense.pack ((data.drop 64).take 8) 1934 35 1 1 v11_72 = v11_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_64 : Dense.pack (data.drop 64) 1934 35 1 1 0 = v11_64 :=
  Dense.suffix (start := 64) (count := 8) q11_72 p11_64

private noncomputable def v11_56 : Nat :=
  sevenBlock! data 1934 35 1 1 56 8 v11_64

private theorem p11_56 :
    Dense.pack ((data.drop 56).take 8) 1934 35 1 1 v11_64 = v11_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_56 : Dense.pack (data.drop 56) 1934 35 1 1 0 = v11_56 :=
  Dense.suffix (start := 56) (count := 8) q11_64 p11_56

private noncomputable def v11_48 : Nat :=
  sevenBlock! data 1934 35 1 1 48 8 v11_56

private theorem p11_48 :
    Dense.pack ((data.drop 48).take 8) 1934 35 1 1 v11_56 = v11_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_48 : Dense.pack (data.drop 48) 1934 35 1 1 0 = v11_48 :=
  Dense.suffix (start := 48) (count := 8) q11_56 p11_48

private noncomputable def v11_40 : Nat :=
  sevenBlock! data 1934 35 1 1 40 8 v11_48

private theorem p11_40 :
    Dense.pack ((data.drop 40).take 8) 1934 35 1 1 v11_48 = v11_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_40 : Dense.pack (data.drop 40) 1934 35 1 1 0 = v11_40 :=
  Dense.suffix (start := 40) (count := 8) q11_48 p11_40

private noncomputable def v11_32 : Nat :=
  sevenBlock! data 1934 35 1 1 32 8 v11_40

private theorem p11_32 :
    Dense.pack ((data.drop 32).take 8) 1934 35 1 1 v11_40 = v11_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_32 : Dense.pack (data.drop 32) 1934 35 1 1 0 = v11_32 :=
  Dense.suffix (start := 32) (count := 8) q11_40 p11_32

private noncomputable def v11_24 : Nat :=
  sevenBlock! data 1934 35 1 1 24 8 v11_32

private theorem p11_24 :
    Dense.pack ((data.drop 24).take 8) 1934 35 1 1 v11_32 = v11_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_24 : Dense.pack (data.drop 24) 1934 35 1 1 0 = v11_24 :=
  Dense.suffix (start := 24) (count := 8) q11_32 p11_24

private noncomputable def v11_16 : Nat :=
  sevenBlock! data 1934 35 1 1 16 8 v11_24

private theorem p11_16 :
    Dense.pack ((data.drop 16).take 8) 1934 35 1 1 v11_24 = v11_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_16 : Dense.pack (data.drop 16) 1934 35 1 1 0 = v11_16 :=
  Dense.suffix (start := 16) (count := 8) q11_24 p11_16

private noncomputable def v11_8 : Nat :=
  sevenBlock! data 1934 35 1 1 8 8 v11_16

private theorem p11_8 :
    Dense.pack ((data.drop 8).take 8) 1934 35 1 1 v11_16 = v11_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_8 : Dense.pack (data.drop 8) 1934 35 1 1 0 = v11_8 :=
  Dense.suffix (start := 8) (count := 8) q11_16 p11_8

private theorem p11_0 : Dense.pack (data.take 8) 1934 35 1 1 v11_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed11 : Dense.widePack data 1934 35 1 1 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q11_8 p11_0

private noncomputable def v12_104 : Nat :=
  sevenBlock! data 1934 1 1 2 104 5 0

private theorem q12_104 : Dense.pack (data.drop 104) 1934 1 1 2 0 = v12_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v12_96 : Nat :=
  sevenBlock! data 1934 1 1 2 96 8 v12_104

private theorem p12_96 :
    Dense.pack ((data.drop 96).take 8) 1934 1 1 2 v12_104 = v12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_96 : Dense.pack (data.drop 96) 1934 1 1 2 0 = v12_96 :=
  Dense.suffix (start := 96) (count := 8) q12_104 p12_96

private noncomputable def v12_88 : Nat :=
  sevenBlock! data 1934 1 1 2 88 8 v12_96

private theorem p12_88 :
    Dense.pack ((data.drop 88).take 8) 1934 1 1 2 v12_96 = v12_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_88 : Dense.pack (data.drop 88) 1934 1 1 2 0 = v12_88 :=
  Dense.suffix (start := 88) (count := 8) q12_96 p12_88

private noncomputable def v12_80 : Nat :=
  sevenBlock! data 1934 1 1 2 80 8 v12_88

private theorem p12_80 :
    Dense.pack ((data.drop 80).take 8) 1934 1 1 2 v12_88 = v12_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_80 : Dense.pack (data.drop 80) 1934 1 1 2 0 = v12_80 :=
  Dense.suffix (start := 80) (count := 8) q12_88 p12_80

private noncomputable def v12_72 : Nat :=
  sevenBlock! data 1934 1 1 2 72 8 v12_80

private theorem p12_72 :
    Dense.pack ((data.drop 72).take 8) 1934 1 1 2 v12_80 = v12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_72 : Dense.pack (data.drop 72) 1934 1 1 2 0 = v12_72 :=
  Dense.suffix (start := 72) (count := 8) q12_80 p12_72

private noncomputable def v12_64 : Nat :=
  sevenBlock! data 1934 1 1 2 64 8 v12_72

private theorem p12_64 :
    Dense.pack ((data.drop 64).take 8) 1934 1 1 2 v12_72 = v12_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_64 : Dense.pack (data.drop 64) 1934 1 1 2 0 = v12_64 :=
  Dense.suffix (start := 64) (count := 8) q12_72 p12_64

private noncomputable def v12_56 : Nat :=
  sevenBlock! data 1934 1 1 2 56 8 v12_64

private theorem p12_56 :
    Dense.pack ((data.drop 56).take 8) 1934 1 1 2 v12_64 = v12_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_56 : Dense.pack (data.drop 56) 1934 1 1 2 0 = v12_56 :=
  Dense.suffix (start := 56) (count := 8) q12_64 p12_56

private noncomputable def v12_48 : Nat :=
  sevenBlock! data 1934 1 1 2 48 8 v12_56

private theorem p12_48 :
    Dense.pack ((data.drop 48).take 8) 1934 1 1 2 v12_56 = v12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_48 : Dense.pack (data.drop 48) 1934 1 1 2 0 = v12_48 :=
  Dense.suffix (start := 48) (count := 8) q12_56 p12_48

private noncomputable def v12_40 : Nat :=
  sevenBlock! data 1934 1 1 2 40 8 v12_48

private theorem p12_40 :
    Dense.pack ((data.drop 40).take 8) 1934 1 1 2 v12_48 = v12_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_40 : Dense.pack (data.drop 40) 1934 1 1 2 0 = v12_40 :=
  Dense.suffix (start := 40) (count := 8) q12_48 p12_40

private noncomputable def v12_32 : Nat :=
  sevenBlock! data 1934 1 1 2 32 8 v12_40

private theorem p12_32 :
    Dense.pack ((data.drop 32).take 8) 1934 1 1 2 v12_40 = v12_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_32 : Dense.pack (data.drop 32) 1934 1 1 2 0 = v12_32 :=
  Dense.suffix (start := 32) (count := 8) q12_40 p12_32

private noncomputable def v12_24 : Nat :=
  sevenBlock! data 1934 1 1 2 24 8 v12_32

private theorem p12_24 :
    Dense.pack ((data.drop 24).take 8) 1934 1 1 2 v12_32 = v12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_24 : Dense.pack (data.drop 24) 1934 1 1 2 0 = v12_24 :=
  Dense.suffix (start := 24) (count := 8) q12_32 p12_24

private noncomputable def v12_16 : Nat :=
  sevenBlock! data 1934 1 1 2 16 8 v12_24

private theorem p12_16 :
    Dense.pack ((data.drop 16).take 8) 1934 1 1 2 v12_24 = v12_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_16 : Dense.pack (data.drop 16) 1934 1 1 2 0 = v12_16 :=
  Dense.suffix (start := 16) (count := 8) q12_24 p12_16

private noncomputable def v12_8 : Nat :=
  sevenBlock! data 1934 1 1 2 8 8 v12_16

private theorem p12_8 :
    Dense.pack ((data.drop 8).take 8) 1934 1 1 2 v12_16 = v12_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_8 : Dense.pack (data.drop 8) 1934 1 1 2 0 = v12_8 :=
  Dense.suffix (start := 8) (count := 8) q12_16 p12_8

private theorem p12_0 : Dense.pack (data.take 8) 1934 1 1 2 v12_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed12 : Dense.widePack data 1934 1 1 2 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q12_8 p12_0

private noncomputable def v13_104 : Nat :=
  sevenBlock! data 1934 13 1 3 104 5 0

private theorem q13_104 : Dense.pack (data.drop 104) 1934 13 1 3 0 = v13_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v13_96 : Nat :=
  sevenBlock! data 1934 13 1 3 96 8 v13_104

private theorem p13_96 :
    Dense.pack ((data.drop 96).take 8) 1934 13 1 3 v13_104 = v13_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_96 : Dense.pack (data.drop 96) 1934 13 1 3 0 = v13_96 :=
  Dense.suffix (start := 96) (count := 8) q13_104 p13_96

private noncomputable def v13_88 : Nat :=
  sevenBlock! data 1934 13 1 3 88 8 v13_96

private theorem p13_88 :
    Dense.pack ((data.drop 88).take 8) 1934 13 1 3 v13_96 = v13_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_88 : Dense.pack (data.drop 88) 1934 13 1 3 0 = v13_88 :=
  Dense.suffix (start := 88) (count := 8) q13_96 p13_88

private noncomputable def v13_80 : Nat :=
  sevenBlock! data 1934 13 1 3 80 8 v13_88

private theorem p13_80 :
    Dense.pack ((data.drop 80).take 8) 1934 13 1 3 v13_88 = v13_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_80 : Dense.pack (data.drop 80) 1934 13 1 3 0 = v13_80 :=
  Dense.suffix (start := 80) (count := 8) q13_88 p13_80

private noncomputable def v13_72 : Nat :=
  sevenBlock! data 1934 13 1 3 72 8 v13_80

private theorem p13_72 :
    Dense.pack ((data.drop 72).take 8) 1934 13 1 3 v13_80 = v13_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_72 : Dense.pack (data.drop 72) 1934 13 1 3 0 = v13_72 :=
  Dense.suffix (start := 72) (count := 8) q13_80 p13_72

private noncomputable def v13_64 : Nat :=
  sevenBlock! data 1934 13 1 3 64 8 v13_72

private theorem p13_64 :
    Dense.pack ((data.drop 64).take 8) 1934 13 1 3 v13_72 = v13_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_64 : Dense.pack (data.drop 64) 1934 13 1 3 0 = v13_64 :=
  Dense.suffix (start := 64) (count := 8) q13_72 p13_64

private noncomputable def v13_56 : Nat :=
  sevenBlock! data 1934 13 1 3 56 8 v13_64

private theorem p13_56 :
    Dense.pack ((data.drop 56).take 8) 1934 13 1 3 v13_64 = v13_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_56 : Dense.pack (data.drop 56) 1934 13 1 3 0 = v13_56 :=
  Dense.suffix (start := 56) (count := 8) q13_64 p13_56

private noncomputable def v13_48 : Nat :=
  sevenBlock! data 1934 13 1 3 48 8 v13_56

private theorem p13_48 :
    Dense.pack ((data.drop 48).take 8) 1934 13 1 3 v13_56 = v13_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_48 : Dense.pack (data.drop 48) 1934 13 1 3 0 = v13_48 :=
  Dense.suffix (start := 48) (count := 8) q13_56 p13_48

private noncomputable def v13_40 : Nat :=
  sevenBlock! data 1934 13 1 3 40 8 v13_48

private theorem p13_40 :
    Dense.pack ((data.drop 40).take 8) 1934 13 1 3 v13_48 = v13_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_40 : Dense.pack (data.drop 40) 1934 13 1 3 0 = v13_40 :=
  Dense.suffix (start := 40) (count := 8) q13_48 p13_40

private noncomputable def v13_32 : Nat :=
  sevenBlock! data 1934 13 1 3 32 8 v13_40

private theorem p13_32 :
    Dense.pack ((data.drop 32).take 8) 1934 13 1 3 v13_40 = v13_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_32 : Dense.pack (data.drop 32) 1934 13 1 3 0 = v13_32 :=
  Dense.suffix (start := 32) (count := 8) q13_40 p13_32

private noncomputable def v13_24 : Nat :=
  sevenBlock! data 1934 13 1 3 24 8 v13_32

private theorem p13_24 :
    Dense.pack ((data.drop 24).take 8) 1934 13 1 3 v13_32 = v13_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_24 : Dense.pack (data.drop 24) 1934 13 1 3 0 = v13_24 :=
  Dense.suffix (start := 24) (count := 8) q13_32 p13_24

private noncomputable def v13_16 : Nat :=
  sevenBlock! data 1934 13 1 3 16 8 v13_24

private theorem p13_16 :
    Dense.pack ((data.drop 16).take 8) 1934 13 1 3 v13_24 = v13_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_16 : Dense.pack (data.drop 16) 1934 13 1 3 0 = v13_16 :=
  Dense.suffix (start := 16) (count := 8) q13_24 p13_16

private noncomputable def v13_8 : Nat :=
  sevenBlock! data 1934 13 1 3 8 8 v13_16

private theorem p13_8 :
    Dense.pack ((data.drop 8).take 8) 1934 13 1 3 v13_16 = v13_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_8 : Dense.pack (data.drop 8) 1934 13 1 3 0 = v13_8 :=
  Dense.suffix (start := 8) (count := 8) q13_16 p13_8

private theorem p13_0 : Dense.pack (data.take 8) 1934 13 1 3 v13_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed13 : Dense.widePack data 1934 13 1 3 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q13_8 p13_0

private noncomputable def v14_104 : Nat :=
  sevenBlock! data 1934 17 1 4 104 5 0

private theorem q14_104 : Dense.pack (data.drop 104) 1934 17 1 4 0 = v14_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v14_96 : Nat :=
  sevenBlock! data 1934 17 1 4 96 8 v14_104

private theorem p14_96 :
    Dense.pack ((data.drop 96).take 8) 1934 17 1 4 v14_104 = v14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_96 : Dense.pack (data.drop 96) 1934 17 1 4 0 = v14_96 :=
  Dense.suffix (start := 96) (count := 8) q14_104 p14_96

private noncomputable def v14_88 : Nat :=
  sevenBlock! data 1934 17 1 4 88 8 v14_96

private theorem p14_88 :
    Dense.pack ((data.drop 88).take 8) 1934 17 1 4 v14_96 = v14_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_88 : Dense.pack (data.drop 88) 1934 17 1 4 0 = v14_88 :=
  Dense.suffix (start := 88) (count := 8) q14_96 p14_88

private noncomputable def v14_80 : Nat :=
  sevenBlock! data 1934 17 1 4 80 8 v14_88

private theorem p14_80 :
    Dense.pack ((data.drop 80).take 8) 1934 17 1 4 v14_88 = v14_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_80 : Dense.pack (data.drop 80) 1934 17 1 4 0 = v14_80 :=
  Dense.suffix (start := 80) (count := 8) q14_88 p14_80

private noncomputable def v14_72 : Nat :=
  sevenBlock! data 1934 17 1 4 72 8 v14_80

private theorem p14_72 :
    Dense.pack ((data.drop 72).take 8) 1934 17 1 4 v14_80 = v14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_72 : Dense.pack (data.drop 72) 1934 17 1 4 0 = v14_72 :=
  Dense.suffix (start := 72) (count := 8) q14_80 p14_72

private noncomputable def v14_64 : Nat :=
  sevenBlock! data 1934 17 1 4 64 8 v14_72

private theorem p14_64 :
    Dense.pack ((data.drop 64).take 8) 1934 17 1 4 v14_72 = v14_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_64 : Dense.pack (data.drop 64) 1934 17 1 4 0 = v14_64 :=
  Dense.suffix (start := 64) (count := 8) q14_72 p14_64

private noncomputable def v14_56 : Nat :=
  sevenBlock! data 1934 17 1 4 56 8 v14_64

private theorem p14_56 :
    Dense.pack ((data.drop 56).take 8) 1934 17 1 4 v14_64 = v14_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_56 : Dense.pack (data.drop 56) 1934 17 1 4 0 = v14_56 :=
  Dense.suffix (start := 56) (count := 8) q14_64 p14_56

private noncomputable def v14_48 : Nat :=
  sevenBlock! data 1934 17 1 4 48 8 v14_56

private theorem p14_48 :
    Dense.pack ((data.drop 48).take 8) 1934 17 1 4 v14_56 = v14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_48 : Dense.pack (data.drop 48) 1934 17 1 4 0 = v14_48 :=
  Dense.suffix (start := 48) (count := 8) q14_56 p14_48

private noncomputable def v14_40 : Nat :=
  sevenBlock! data 1934 17 1 4 40 8 v14_48

private theorem p14_40 :
    Dense.pack ((data.drop 40).take 8) 1934 17 1 4 v14_48 = v14_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_40 : Dense.pack (data.drop 40) 1934 17 1 4 0 = v14_40 :=
  Dense.suffix (start := 40) (count := 8) q14_48 p14_40

private noncomputable def v14_32 : Nat :=
  sevenBlock! data 1934 17 1 4 32 8 v14_40

private theorem p14_32 :
    Dense.pack ((data.drop 32).take 8) 1934 17 1 4 v14_40 = v14_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_32 : Dense.pack (data.drop 32) 1934 17 1 4 0 = v14_32 :=
  Dense.suffix (start := 32) (count := 8) q14_40 p14_32

private noncomputable def v14_24 : Nat :=
  sevenBlock! data 1934 17 1 4 24 8 v14_32

private theorem p14_24 :
    Dense.pack ((data.drop 24).take 8) 1934 17 1 4 v14_32 = v14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_24 : Dense.pack (data.drop 24) 1934 17 1 4 0 = v14_24 :=
  Dense.suffix (start := 24) (count := 8) q14_32 p14_24

private noncomputable def v14_16 : Nat :=
  sevenBlock! data 1934 17 1 4 16 8 v14_24

private theorem p14_16 :
    Dense.pack ((data.drop 16).take 8) 1934 17 1 4 v14_24 = v14_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_16 : Dense.pack (data.drop 16) 1934 17 1 4 0 = v14_16 :=
  Dense.suffix (start := 16) (count := 8) q14_24 p14_16

private noncomputable def v14_8 : Nat :=
  sevenBlock! data 1934 17 1 4 8 8 v14_16

private theorem p14_8 :
    Dense.pack ((data.drop 8).take 8) 1934 17 1 4 v14_16 = v14_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_8 : Dense.pack (data.drop 8) 1934 17 1 4 0 = v14_8 :=
  Dense.suffix (start := 8) (count := 8) q14_16 p14_8

private theorem p14_0 : Dense.pack (data.take 8) 1934 17 1 4 v14_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed14 : Dense.widePack data 1934 17 1 4 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q14_8 p14_0

private noncomputable def v15_104 : Nat :=
  sevenBlock! data 1934 12 1 5 104 5 0

private theorem q15_104 : Dense.pack (data.drop 104) 1934 12 1 5 0 = v15_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v15_96 : Nat :=
  sevenBlock! data 1934 12 1 5 96 8 v15_104

private theorem p15_96 :
    Dense.pack ((data.drop 96).take 8) 1934 12 1 5 v15_104 = v15_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_96 : Dense.pack (data.drop 96) 1934 12 1 5 0 = v15_96 :=
  Dense.suffix (start := 96) (count := 8) q15_104 p15_96

private noncomputable def v15_88 : Nat :=
  sevenBlock! data 1934 12 1 5 88 8 v15_96

private theorem p15_88 :
    Dense.pack ((data.drop 88).take 8) 1934 12 1 5 v15_96 = v15_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_88 : Dense.pack (data.drop 88) 1934 12 1 5 0 = v15_88 :=
  Dense.suffix (start := 88) (count := 8) q15_96 p15_88

private noncomputable def v15_80 : Nat :=
  sevenBlock! data 1934 12 1 5 80 8 v15_88

private theorem p15_80 :
    Dense.pack ((data.drop 80).take 8) 1934 12 1 5 v15_88 = v15_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_80 : Dense.pack (data.drop 80) 1934 12 1 5 0 = v15_80 :=
  Dense.suffix (start := 80) (count := 8) q15_88 p15_80

private noncomputable def v15_72 : Nat :=
  sevenBlock! data 1934 12 1 5 72 8 v15_80

private theorem p15_72 :
    Dense.pack ((data.drop 72).take 8) 1934 12 1 5 v15_80 = v15_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_72 : Dense.pack (data.drop 72) 1934 12 1 5 0 = v15_72 :=
  Dense.suffix (start := 72) (count := 8) q15_80 p15_72

private noncomputable def v15_64 : Nat :=
  sevenBlock! data 1934 12 1 5 64 8 v15_72

private theorem p15_64 :
    Dense.pack ((data.drop 64).take 8) 1934 12 1 5 v15_72 = v15_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_64 : Dense.pack (data.drop 64) 1934 12 1 5 0 = v15_64 :=
  Dense.suffix (start := 64) (count := 8) q15_72 p15_64

private noncomputable def v15_56 : Nat :=
  sevenBlock! data 1934 12 1 5 56 8 v15_64

private theorem p15_56 :
    Dense.pack ((data.drop 56).take 8) 1934 12 1 5 v15_64 = v15_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_56 : Dense.pack (data.drop 56) 1934 12 1 5 0 = v15_56 :=
  Dense.suffix (start := 56) (count := 8) q15_64 p15_56

private noncomputable def v15_48 : Nat :=
  sevenBlock! data 1934 12 1 5 48 8 v15_56

private theorem p15_48 :
    Dense.pack ((data.drop 48).take 8) 1934 12 1 5 v15_56 = v15_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_48 : Dense.pack (data.drop 48) 1934 12 1 5 0 = v15_48 :=
  Dense.suffix (start := 48) (count := 8) q15_56 p15_48

private noncomputable def v15_40 : Nat :=
  sevenBlock! data 1934 12 1 5 40 8 v15_48

private theorem p15_40 :
    Dense.pack ((data.drop 40).take 8) 1934 12 1 5 v15_48 = v15_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_40 : Dense.pack (data.drop 40) 1934 12 1 5 0 = v15_40 :=
  Dense.suffix (start := 40) (count := 8) q15_48 p15_40

private noncomputable def v15_32 : Nat :=
  sevenBlock! data 1934 12 1 5 32 8 v15_40

private theorem p15_32 :
    Dense.pack ((data.drop 32).take 8) 1934 12 1 5 v15_40 = v15_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_32 : Dense.pack (data.drop 32) 1934 12 1 5 0 = v15_32 :=
  Dense.suffix (start := 32) (count := 8) q15_40 p15_32

private noncomputable def v15_24 : Nat :=
  sevenBlock! data 1934 12 1 5 24 8 v15_32

private theorem p15_24 :
    Dense.pack ((data.drop 24).take 8) 1934 12 1 5 v15_32 = v15_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_24 : Dense.pack (data.drop 24) 1934 12 1 5 0 = v15_24 :=
  Dense.suffix (start := 24) (count := 8) q15_32 p15_24

private noncomputable def v15_16 : Nat :=
  sevenBlock! data 1934 12 1 5 16 8 v15_24

private theorem p15_16 :
    Dense.pack ((data.drop 16).take 8) 1934 12 1 5 v15_24 = v15_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_16 : Dense.pack (data.drop 16) 1934 12 1 5 0 = v15_16 :=
  Dense.suffix (start := 16) (count := 8) q15_24 p15_16

private noncomputable def v15_8 : Nat :=
  sevenBlock! data 1934 12 1 5 8 8 v15_16

private theorem p15_8 :
    Dense.pack ((data.drop 8).take 8) 1934 12 1 5 v15_16 = v15_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_8 : Dense.pack (data.drop 8) 1934 12 1 5 0 = v15_8 :=
  Dense.suffix (start := 8) (count := 8) q15_16 p15_8

private theorem p15_0 : Dense.pack (data.take 8) 1934 12 1 5 v15_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed15 : Dense.widePack data 1934 12 1 5 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q15_8 p15_0

private noncomputable def v16_104 : Nat :=
  sevenBlock! data 1934 8 1 6 104 5 0

private theorem q16_104 : Dense.pack (data.drop 104) 1934 8 1 6 0 = v16_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v16_96 : Nat :=
  sevenBlock! data 1934 8 1 6 96 8 v16_104

private theorem p16_96 :
    Dense.pack ((data.drop 96).take 8) 1934 8 1 6 v16_104 = v16_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_96 : Dense.pack (data.drop 96) 1934 8 1 6 0 = v16_96 :=
  Dense.suffix (start := 96) (count := 8) q16_104 p16_96

private noncomputable def v16_88 : Nat :=
  sevenBlock! data 1934 8 1 6 88 8 v16_96

private theorem p16_88 :
    Dense.pack ((data.drop 88).take 8) 1934 8 1 6 v16_96 = v16_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_88 : Dense.pack (data.drop 88) 1934 8 1 6 0 = v16_88 :=
  Dense.suffix (start := 88) (count := 8) q16_96 p16_88

private noncomputable def v16_80 : Nat :=
  sevenBlock! data 1934 8 1 6 80 8 v16_88

private theorem p16_80 :
    Dense.pack ((data.drop 80).take 8) 1934 8 1 6 v16_88 = v16_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_80 : Dense.pack (data.drop 80) 1934 8 1 6 0 = v16_80 :=
  Dense.suffix (start := 80) (count := 8) q16_88 p16_80

private noncomputable def v16_72 : Nat :=
  sevenBlock! data 1934 8 1 6 72 8 v16_80

private theorem p16_72 :
    Dense.pack ((data.drop 72).take 8) 1934 8 1 6 v16_80 = v16_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_72 : Dense.pack (data.drop 72) 1934 8 1 6 0 = v16_72 :=
  Dense.suffix (start := 72) (count := 8) q16_80 p16_72

private noncomputable def v16_64 : Nat :=
  sevenBlock! data 1934 8 1 6 64 8 v16_72

private theorem p16_64 :
    Dense.pack ((data.drop 64).take 8) 1934 8 1 6 v16_72 = v16_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_64 : Dense.pack (data.drop 64) 1934 8 1 6 0 = v16_64 :=
  Dense.suffix (start := 64) (count := 8) q16_72 p16_64

private noncomputable def v16_56 : Nat :=
  sevenBlock! data 1934 8 1 6 56 8 v16_64

private theorem p16_56 :
    Dense.pack ((data.drop 56).take 8) 1934 8 1 6 v16_64 = v16_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_56 : Dense.pack (data.drop 56) 1934 8 1 6 0 = v16_56 :=
  Dense.suffix (start := 56) (count := 8) q16_64 p16_56

private noncomputable def v16_48 : Nat :=
  sevenBlock! data 1934 8 1 6 48 8 v16_56

private theorem p16_48 :
    Dense.pack ((data.drop 48).take 8) 1934 8 1 6 v16_56 = v16_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_48 : Dense.pack (data.drop 48) 1934 8 1 6 0 = v16_48 :=
  Dense.suffix (start := 48) (count := 8) q16_56 p16_48

private noncomputable def v16_40 : Nat :=
  sevenBlock! data 1934 8 1 6 40 8 v16_48

private theorem p16_40 :
    Dense.pack ((data.drop 40).take 8) 1934 8 1 6 v16_48 = v16_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_40 : Dense.pack (data.drop 40) 1934 8 1 6 0 = v16_40 :=
  Dense.suffix (start := 40) (count := 8) q16_48 p16_40

private noncomputable def v16_32 : Nat :=
  sevenBlock! data 1934 8 1 6 32 8 v16_40

private theorem p16_32 :
    Dense.pack ((data.drop 32).take 8) 1934 8 1 6 v16_40 = v16_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_32 : Dense.pack (data.drop 32) 1934 8 1 6 0 = v16_32 :=
  Dense.suffix (start := 32) (count := 8) q16_40 p16_32

private noncomputable def v16_24 : Nat :=
  sevenBlock! data 1934 8 1 6 24 8 v16_32

private theorem p16_24 :
    Dense.pack ((data.drop 24).take 8) 1934 8 1 6 v16_32 = v16_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_24 : Dense.pack (data.drop 24) 1934 8 1 6 0 = v16_24 :=
  Dense.suffix (start := 24) (count := 8) q16_32 p16_24

private noncomputable def v16_16 : Nat :=
  sevenBlock! data 1934 8 1 6 16 8 v16_24

private theorem p16_16 :
    Dense.pack ((data.drop 16).take 8) 1934 8 1 6 v16_24 = v16_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_16 : Dense.pack (data.drop 16) 1934 8 1 6 0 = v16_16 :=
  Dense.suffix (start := 16) (count := 8) q16_24 p16_16

private noncomputable def v16_8 : Nat :=
  sevenBlock! data 1934 8 1 6 8 8 v16_16

private theorem p16_8 :
    Dense.pack ((data.drop 8).take 8) 1934 8 1 6 v16_16 = v16_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_8 : Dense.pack (data.drop 8) 1934 8 1 6 0 = v16_8 :=
  Dense.suffix (start := 8) (count := 8) q16_16 p16_8

private theorem p16_0 : Dense.pack (data.take 8) 1934 8 1 6 v16_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed16 : Dense.widePack data 1934 8 1 6 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q16_8 p16_0

end Erdos699.Peaks.Eight.P1043Case108
