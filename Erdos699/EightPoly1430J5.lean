module

public import Erdos699.EightPoly1430Data
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Taylor conditions at first coordinate 5
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.P1430Case142
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

private noncomputable def v50_136 : Nat :=
  sevenBlock! data 3018 15 5 0 136 7 0

private theorem q50_136 : Dense.pack (data.drop 136) 3018 15 5 0 0 = v50_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v50_128 : Nat :=
  sevenBlock! data 3018 15 5 0 128 8 v50_136

private theorem p50_128 :
    Dense.pack ((data.drop 128).take 8) 3018 15 5 0 v50_136 = v50_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_128 : Dense.pack (data.drop 128) 3018 15 5 0 0 = v50_128 :=
  Dense.suffix (start := 128) (count := 8) q50_136 p50_128

private noncomputable def v50_120 : Nat :=
  sevenBlock! data 3018 15 5 0 120 8 v50_128

private theorem p50_120 :
    Dense.pack ((data.drop 120).take 8) 3018 15 5 0 v50_128 = v50_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_120 : Dense.pack (data.drop 120) 3018 15 5 0 0 = v50_120 :=
  Dense.suffix (start := 120) (count := 8) q50_128 p50_120

private noncomputable def v50_112 : Nat :=
  sevenBlock! data 3018 15 5 0 112 8 v50_120

private theorem p50_112 :
    Dense.pack ((data.drop 112).take 8) 3018 15 5 0 v50_120 = v50_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_112 : Dense.pack (data.drop 112) 3018 15 5 0 0 = v50_112 :=
  Dense.suffix (start := 112) (count := 8) q50_120 p50_112

private noncomputable def v50_104 : Nat :=
  sevenBlock! data 3018 15 5 0 104 8 v50_112

private theorem p50_104 :
    Dense.pack ((data.drop 104).take 8) 3018 15 5 0 v50_112 = v50_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_104 : Dense.pack (data.drop 104) 3018 15 5 0 0 = v50_104 :=
  Dense.suffix (start := 104) (count := 8) q50_112 p50_104

private noncomputable def v50_96 : Nat :=
  sevenBlock! data 3018 15 5 0 96 8 v50_104

private theorem p50_96 :
    Dense.pack ((data.drop 96).take 8) 3018 15 5 0 v50_104 = v50_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_96 : Dense.pack (data.drop 96) 3018 15 5 0 0 = v50_96 :=
  Dense.suffix (start := 96) (count := 8) q50_104 p50_96

private noncomputable def v50_88 : Nat :=
  sevenBlock! data 3018 15 5 0 88 8 v50_96

private theorem p50_88 :
    Dense.pack ((data.drop 88).take 8) 3018 15 5 0 v50_96 = v50_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_88 : Dense.pack (data.drop 88) 3018 15 5 0 0 = v50_88 :=
  Dense.suffix (start := 88) (count := 8) q50_96 p50_88

private noncomputable def v50_80 : Nat :=
  sevenBlock! data 3018 15 5 0 80 8 v50_88

private theorem p50_80 :
    Dense.pack ((data.drop 80).take 8) 3018 15 5 0 v50_88 = v50_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_80 : Dense.pack (data.drop 80) 3018 15 5 0 0 = v50_80 :=
  Dense.suffix (start := 80) (count := 8) q50_88 p50_80

private noncomputable def v50_72 : Nat :=
  sevenBlock! data 3018 15 5 0 72 8 v50_80

private theorem p50_72 :
    Dense.pack ((data.drop 72).take 8) 3018 15 5 0 v50_80 = v50_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_72 : Dense.pack (data.drop 72) 3018 15 5 0 0 = v50_72 :=
  Dense.suffix (start := 72) (count := 8) q50_80 p50_72

private noncomputable def v50_64 : Nat :=
  sevenBlock! data 3018 15 5 0 64 8 v50_72

private theorem p50_64 :
    Dense.pack ((data.drop 64).take 8) 3018 15 5 0 v50_72 = v50_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_64 : Dense.pack (data.drop 64) 3018 15 5 0 0 = v50_64 :=
  Dense.suffix (start := 64) (count := 8) q50_72 p50_64

private noncomputable def v50_56 : Nat :=
  sevenBlock! data 3018 15 5 0 56 8 v50_64

private theorem p50_56 :
    Dense.pack ((data.drop 56).take 8) 3018 15 5 0 v50_64 = v50_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_56 : Dense.pack (data.drop 56) 3018 15 5 0 0 = v50_56 :=
  Dense.suffix (start := 56) (count := 8) q50_64 p50_56

private noncomputable def v50_48 : Nat :=
  sevenBlock! data 3018 15 5 0 48 8 v50_56

private theorem p50_48 :
    Dense.pack ((data.drop 48).take 8) 3018 15 5 0 v50_56 = v50_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_48 : Dense.pack (data.drop 48) 3018 15 5 0 0 = v50_48 :=
  Dense.suffix (start := 48) (count := 8) q50_56 p50_48

private noncomputable def v50_40 : Nat :=
  sevenBlock! data 3018 15 5 0 40 8 v50_48

private theorem p50_40 :
    Dense.pack ((data.drop 40).take 8) 3018 15 5 0 v50_48 = v50_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_40 : Dense.pack (data.drop 40) 3018 15 5 0 0 = v50_40 :=
  Dense.suffix (start := 40) (count := 8) q50_48 p50_40

private noncomputable def v50_32 : Nat :=
  sevenBlock! data 3018 15 5 0 32 8 v50_40

private theorem p50_32 :
    Dense.pack ((data.drop 32).take 8) 3018 15 5 0 v50_40 = v50_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_32 : Dense.pack (data.drop 32) 3018 15 5 0 0 = v50_32 :=
  Dense.suffix (start := 32) (count := 8) q50_40 p50_32

private noncomputable def v50_24 : Nat :=
  sevenBlock! data 3018 15 5 0 24 8 v50_32

private theorem p50_24 :
    Dense.pack ((data.drop 24).take 8) 3018 15 5 0 v50_32 = v50_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_24 : Dense.pack (data.drop 24) 3018 15 5 0 0 = v50_24 :=
  Dense.suffix (start := 24) (count := 8) q50_32 p50_24

private noncomputable def v50_16 : Nat :=
  sevenBlock! data 3018 15 5 0 16 8 v50_24

private theorem p50_16 :
    Dense.pack ((data.drop 16).take 8) 3018 15 5 0 v50_24 = v50_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_16 : Dense.pack (data.drop 16) 3018 15 5 0 0 = v50_16 :=
  Dense.suffix (start := 16) (count := 8) q50_24 p50_16

private noncomputable def v50_8 : Nat :=
  sevenBlock! data 3018 15 5 0 8 8 v50_16

private theorem p50_8 :
    Dense.pack ((data.drop 8).take 8) 3018 15 5 0 v50_16 = v50_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_8 : Dense.pack (data.drop 8) 3018 15 5 0 0 = v50_8 :=
  Dense.suffix (start := 8) (count := 8) q50_16 p50_8

private theorem p50_0 : Dense.pack (data.take 8) 3018 15 5 0 v50_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed50 : Dense.widePack data 3018 15 5 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q50_8 p50_0

private noncomputable def v51_136 : Nat :=
  sevenBlock! data 3018 16 5 1 136 7 0

private theorem q51_136 : Dense.pack (data.drop 136) 3018 16 5 1 0 = v51_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v51_128 : Nat :=
  sevenBlock! data 3018 16 5 1 128 8 v51_136

private theorem p51_128 :
    Dense.pack ((data.drop 128).take 8) 3018 16 5 1 v51_136 = v51_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_128 : Dense.pack (data.drop 128) 3018 16 5 1 0 = v51_128 :=
  Dense.suffix (start := 128) (count := 8) q51_136 p51_128

private noncomputable def v51_120 : Nat :=
  sevenBlock! data 3018 16 5 1 120 8 v51_128

private theorem p51_120 :
    Dense.pack ((data.drop 120).take 8) 3018 16 5 1 v51_128 = v51_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_120 : Dense.pack (data.drop 120) 3018 16 5 1 0 = v51_120 :=
  Dense.suffix (start := 120) (count := 8) q51_128 p51_120

private noncomputable def v51_112 : Nat :=
  sevenBlock! data 3018 16 5 1 112 8 v51_120

private theorem p51_112 :
    Dense.pack ((data.drop 112).take 8) 3018 16 5 1 v51_120 = v51_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_112 : Dense.pack (data.drop 112) 3018 16 5 1 0 = v51_112 :=
  Dense.suffix (start := 112) (count := 8) q51_120 p51_112

private noncomputable def v51_104 : Nat :=
  sevenBlock! data 3018 16 5 1 104 8 v51_112

private theorem p51_104 :
    Dense.pack ((data.drop 104).take 8) 3018 16 5 1 v51_112 = v51_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_104 : Dense.pack (data.drop 104) 3018 16 5 1 0 = v51_104 :=
  Dense.suffix (start := 104) (count := 8) q51_112 p51_104

private noncomputable def v51_96 : Nat :=
  sevenBlock! data 3018 16 5 1 96 8 v51_104

private theorem p51_96 :
    Dense.pack ((data.drop 96).take 8) 3018 16 5 1 v51_104 = v51_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_96 : Dense.pack (data.drop 96) 3018 16 5 1 0 = v51_96 :=
  Dense.suffix (start := 96) (count := 8) q51_104 p51_96

private noncomputable def v51_88 : Nat :=
  sevenBlock! data 3018 16 5 1 88 8 v51_96

private theorem p51_88 :
    Dense.pack ((data.drop 88).take 8) 3018 16 5 1 v51_96 = v51_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_88 : Dense.pack (data.drop 88) 3018 16 5 1 0 = v51_88 :=
  Dense.suffix (start := 88) (count := 8) q51_96 p51_88

private noncomputable def v51_80 : Nat :=
  sevenBlock! data 3018 16 5 1 80 8 v51_88

private theorem p51_80 :
    Dense.pack ((data.drop 80).take 8) 3018 16 5 1 v51_88 = v51_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_80 : Dense.pack (data.drop 80) 3018 16 5 1 0 = v51_80 :=
  Dense.suffix (start := 80) (count := 8) q51_88 p51_80

private noncomputable def v51_72 : Nat :=
  sevenBlock! data 3018 16 5 1 72 8 v51_80

private theorem p51_72 :
    Dense.pack ((data.drop 72).take 8) 3018 16 5 1 v51_80 = v51_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_72 : Dense.pack (data.drop 72) 3018 16 5 1 0 = v51_72 :=
  Dense.suffix (start := 72) (count := 8) q51_80 p51_72

private noncomputable def v51_64 : Nat :=
  sevenBlock! data 3018 16 5 1 64 8 v51_72

private theorem p51_64 :
    Dense.pack ((data.drop 64).take 8) 3018 16 5 1 v51_72 = v51_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_64 : Dense.pack (data.drop 64) 3018 16 5 1 0 = v51_64 :=
  Dense.suffix (start := 64) (count := 8) q51_72 p51_64

private noncomputable def v51_56 : Nat :=
  sevenBlock! data 3018 16 5 1 56 8 v51_64

private theorem p51_56 :
    Dense.pack ((data.drop 56).take 8) 3018 16 5 1 v51_64 = v51_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_56 : Dense.pack (data.drop 56) 3018 16 5 1 0 = v51_56 :=
  Dense.suffix (start := 56) (count := 8) q51_64 p51_56

private noncomputable def v51_48 : Nat :=
  sevenBlock! data 3018 16 5 1 48 8 v51_56

private theorem p51_48 :
    Dense.pack ((data.drop 48).take 8) 3018 16 5 1 v51_56 = v51_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_48 : Dense.pack (data.drop 48) 3018 16 5 1 0 = v51_48 :=
  Dense.suffix (start := 48) (count := 8) q51_56 p51_48

private noncomputable def v51_40 : Nat :=
  sevenBlock! data 3018 16 5 1 40 8 v51_48

private theorem p51_40 :
    Dense.pack ((data.drop 40).take 8) 3018 16 5 1 v51_48 = v51_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_40 : Dense.pack (data.drop 40) 3018 16 5 1 0 = v51_40 :=
  Dense.suffix (start := 40) (count := 8) q51_48 p51_40

private noncomputable def v51_32 : Nat :=
  sevenBlock! data 3018 16 5 1 32 8 v51_40

private theorem p51_32 :
    Dense.pack ((data.drop 32).take 8) 3018 16 5 1 v51_40 = v51_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_32 : Dense.pack (data.drop 32) 3018 16 5 1 0 = v51_32 :=
  Dense.suffix (start := 32) (count := 8) q51_40 p51_32

private noncomputable def v51_24 : Nat :=
  sevenBlock! data 3018 16 5 1 24 8 v51_32

private theorem p51_24 :
    Dense.pack ((data.drop 24).take 8) 3018 16 5 1 v51_32 = v51_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_24 : Dense.pack (data.drop 24) 3018 16 5 1 0 = v51_24 :=
  Dense.suffix (start := 24) (count := 8) q51_32 p51_24

private noncomputable def v51_16 : Nat :=
  sevenBlock! data 3018 16 5 1 16 8 v51_24

private theorem p51_16 :
    Dense.pack ((data.drop 16).take 8) 3018 16 5 1 v51_24 = v51_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_16 : Dense.pack (data.drop 16) 3018 16 5 1 0 = v51_16 :=
  Dense.suffix (start := 16) (count := 8) q51_24 p51_16

private noncomputable def v51_8 : Nat :=
  sevenBlock! data 3018 16 5 1 8 8 v51_16

private theorem p51_8 :
    Dense.pack ((data.drop 8).take 8) 3018 16 5 1 v51_16 = v51_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_8 : Dense.pack (data.drop 8) 3018 16 5 1 0 = v51_8 :=
  Dense.suffix (start := 8) (count := 8) q51_16 p51_8

private theorem p51_0 : Dense.pack (data.take 8) 3018 16 5 1 v51_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed51 : Dense.widePack data 3018 16 5 1 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q51_8 p51_0

private noncomputable def v52_136 : Nat :=
  sevenBlock! data 3018 20 5 2 136 7 0

private theorem q52_136 : Dense.pack (data.drop 136) 3018 20 5 2 0 = v52_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v52_128 : Nat :=
  sevenBlock! data 3018 20 5 2 128 8 v52_136

private theorem p52_128 :
    Dense.pack ((data.drop 128).take 8) 3018 20 5 2 v52_136 = v52_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_128 : Dense.pack (data.drop 128) 3018 20 5 2 0 = v52_128 :=
  Dense.suffix (start := 128) (count := 8) q52_136 p52_128

private noncomputable def v52_120 : Nat :=
  sevenBlock! data 3018 20 5 2 120 8 v52_128

private theorem p52_120 :
    Dense.pack ((data.drop 120).take 8) 3018 20 5 2 v52_128 = v52_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_120 : Dense.pack (data.drop 120) 3018 20 5 2 0 = v52_120 :=
  Dense.suffix (start := 120) (count := 8) q52_128 p52_120

private noncomputable def v52_112 : Nat :=
  sevenBlock! data 3018 20 5 2 112 8 v52_120

private theorem p52_112 :
    Dense.pack ((data.drop 112).take 8) 3018 20 5 2 v52_120 = v52_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_112 : Dense.pack (data.drop 112) 3018 20 5 2 0 = v52_112 :=
  Dense.suffix (start := 112) (count := 8) q52_120 p52_112

private noncomputable def v52_104 : Nat :=
  sevenBlock! data 3018 20 5 2 104 8 v52_112

private theorem p52_104 :
    Dense.pack ((data.drop 104).take 8) 3018 20 5 2 v52_112 = v52_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_104 : Dense.pack (data.drop 104) 3018 20 5 2 0 = v52_104 :=
  Dense.suffix (start := 104) (count := 8) q52_112 p52_104

private noncomputable def v52_96 : Nat :=
  sevenBlock! data 3018 20 5 2 96 8 v52_104

private theorem p52_96 :
    Dense.pack ((data.drop 96).take 8) 3018 20 5 2 v52_104 = v52_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_96 : Dense.pack (data.drop 96) 3018 20 5 2 0 = v52_96 :=
  Dense.suffix (start := 96) (count := 8) q52_104 p52_96

private noncomputable def v52_88 : Nat :=
  sevenBlock! data 3018 20 5 2 88 8 v52_96

private theorem p52_88 :
    Dense.pack ((data.drop 88).take 8) 3018 20 5 2 v52_96 = v52_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_88 : Dense.pack (data.drop 88) 3018 20 5 2 0 = v52_88 :=
  Dense.suffix (start := 88) (count := 8) q52_96 p52_88

private noncomputable def v52_80 : Nat :=
  sevenBlock! data 3018 20 5 2 80 8 v52_88

private theorem p52_80 :
    Dense.pack ((data.drop 80).take 8) 3018 20 5 2 v52_88 = v52_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_80 : Dense.pack (data.drop 80) 3018 20 5 2 0 = v52_80 :=
  Dense.suffix (start := 80) (count := 8) q52_88 p52_80

private noncomputable def v52_72 : Nat :=
  sevenBlock! data 3018 20 5 2 72 8 v52_80

private theorem p52_72 :
    Dense.pack ((data.drop 72).take 8) 3018 20 5 2 v52_80 = v52_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_72 : Dense.pack (data.drop 72) 3018 20 5 2 0 = v52_72 :=
  Dense.suffix (start := 72) (count := 8) q52_80 p52_72

private noncomputable def v52_64 : Nat :=
  sevenBlock! data 3018 20 5 2 64 8 v52_72

private theorem p52_64 :
    Dense.pack ((data.drop 64).take 8) 3018 20 5 2 v52_72 = v52_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_64 : Dense.pack (data.drop 64) 3018 20 5 2 0 = v52_64 :=
  Dense.suffix (start := 64) (count := 8) q52_72 p52_64

private noncomputable def v52_56 : Nat :=
  sevenBlock! data 3018 20 5 2 56 8 v52_64

private theorem p52_56 :
    Dense.pack ((data.drop 56).take 8) 3018 20 5 2 v52_64 = v52_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_56 : Dense.pack (data.drop 56) 3018 20 5 2 0 = v52_56 :=
  Dense.suffix (start := 56) (count := 8) q52_64 p52_56

private noncomputable def v52_48 : Nat :=
  sevenBlock! data 3018 20 5 2 48 8 v52_56

private theorem p52_48 :
    Dense.pack ((data.drop 48).take 8) 3018 20 5 2 v52_56 = v52_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_48 : Dense.pack (data.drop 48) 3018 20 5 2 0 = v52_48 :=
  Dense.suffix (start := 48) (count := 8) q52_56 p52_48

private noncomputable def v52_40 : Nat :=
  sevenBlock! data 3018 20 5 2 40 8 v52_48

private theorem p52_40 :
    Dense.pack ((data.drop 40).take 8) 3018 20 5 2 v52_48 = v52_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_40 : Dense.pack (data.drop 40) 3018 20 5 2 0 = v52_40 :=
  Dense.suffix (start := 40) (count := 8) q52_48 p52_40

private noncomputable def v52_32 : Nat :=
  sevenBlock! data 3018 20 5 2 32 8 v52_40

private theorem p52_32 :
    Dense.pack ((data.drop 32).take 8) 3018 20 5 2 v52_40 = v52_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_32 : Dense.pack (data.drop 32) 3018 20 5 2 0 = v52_32 :=
  Dense.suffix (start := 32) (count := 8) q52_40 p52_32

private noncomputable def v52_24 : Nat :=
  sevenBlock! data 3018 20 5 2 24 8 v52_32

private theorem p52_24 :
    Dense.pack ((data.drop 24).take 8) 3018 20 5 2 v52_32 = v52_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_24 : Dense.pack (data.drop 24) 3018 20 5 2 0 = v52_24 :=
  Dense.suffix (start := 24) (count := 8) q52_32 p52_24

private noncomputable def v52_16 : Nat :=
  sevenBlock! data 3018 20 5 2 16 8 v52_24

private theorem p52_16 :
    Dense.pack ((data.drop 16).take 8) 3018 20 5 2 v52_24 = v52_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_16 : Dense.pack (data.drop 16) 3018 20 5 2 0 = v52_16 :=
  Dense.suffix (start := 16) (count := 8) q52_24 p52_16

private noncomputable def v52_8 : Nat :=
  sevenBlock! data 3018 20 5 2 8 8 v52_16

private theorem p52_8 :
    Dense.pack ((data.drop 8).take 8) 3018 20 5 2 v52_16 = v52_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_8 : Dense.pack (data.drop 8) 3018 20 5 2 0 = v52_8 :=
  Dense.suffix (start := 8) (count := 8) q52_16 p52_8

private theorem p52_0 : Dense.pack (data.take 8) 3018 20 5 2 v52_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed52 : Dense.widePack data 3018 20 5 2 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q52_8 p52_0

end Erdos699.Peaks.Eight.P1430Case142
