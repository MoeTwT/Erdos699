module

public import Erdos699.EightProduct1020PolyData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Taylor conditions at first coordinate 5
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product1020.Poly
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

private noncomputable def v50_64 : Nat :=
  sevenBlock! data 683 9 5 0 64 4 0

private theorem q50_64 : Dense.pack (data.drop 64) 683 9 5 0 0 = v50_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v50_56 : Nat :=
  sevenBlock! data 683 9 5 0 56 8 v50_64

private theorem p50_56 :
    Dense.pack ((data.drop 56).take 8) 683 9 5 0 v50_64 = v50_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_56 : Dense.pack (data.drop 56) 683 9 5 0 0 = v50_56 :=
  Dense.suffix (start := 56) (count := 8) q50_64 p50_56

private noncomputable def v50_48 : Nat :=
  sevenBlock! data 683 9 5 0 48 8 v50_56

private theorem p50_48 :
    Dense.pack ((data.drop 48).take 8) 683 9 5 0 v50_56 = v50_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_48 : Dense.pack (data.drop 48) 683 9 5 0 0 = v50_48 :=
  Dense.suffix (start := 48) (count := 8) q50_56 p50_48

private noncomputable def v50_40 : Nat :=
  sevenBlock! data 683 9 5 0 40 8 v50_48

private theorem p50_40 :
    Dense.pack ((data.drop 40).take 8) 683 9 5 0 v50_48 = v50_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_40 : Dense.pack (data.drop 40) 683 9 5 0 0 = v50_40 :=
  Dense.suffix (start := 40) (count := 8) q50_48 p50_40

private noncomputable def v50_32 : Nat :=
  sevenBlock! data 683 9 5 0 32 8 v50_40

private theorem p50_32 :
    Dense.pack ((data.drop 32).take 8) 683 9 5 0 v50_40 = v50_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_32 : Dense.pack (data.drop 32) 683 9 5 0 0 = v50_32 :=
  Dense.suffix (start := 32) (count := 8) q50_40 p50_32

private noncomputable def v50_24 : Nat :=
  sevenBlock! data 683 9 5 0 24 8 v50_32

private theorem p50_24 :
    Dense.pack ((data.drop 24).take 8) 683 9 5 0 v50_32 = v50_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_24 : Dense.pack (data.drop 24) 683 9 5 0 0 = v50_24 :=
  Dense.suffix (start := 24) (count := 8) q50_32 p50_24

private noncomputable def v50_16 : Nat :=
  sevenBlock! data 683 9 5 0 16 8 v50_24

private theorem p50_16 :
    Dense.pack ((data.drop 16).take 8) 683 9 5 0 v50_24 = v50_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_16 : Dense.pack (data.drop 16) 683 9 5 0 0 = v50_16 :=
  Dense.suffix (start := 16) (count := 8) q50_24 p50_16

private noncomputable def v50_8 : Nat :=
  sevenBlock! data 683 9 5 0 8 8 v50_16

private theorem p50_8 :
    Dense.pack ((data.drop 8).take 8) 683 9 5 0 v50_16 = v50_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q50_8 : Dense.pack (data.drop 8) 683 9 5 0 0 = v50_8 :=
  Dense.suffix (start := 8) (count := 8) q50_16 p50_8

private theorem p50_0 : Dense.pack (data.take 8) 683 9 5 0 v50_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed50 : Dense.widePack data 683 9 5 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q50_8 p50_0

private noncomputable def v51_64 : Nat :=
  sevenBlock! data 683 8 5 1 64 4 0

private theorem q51_64 : Dense.pack (data.drop 64) 683 8 5 1 0 = v51_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v51_56 : Nat :=
  sevenBlock! data 683 8 5 1 56 8 v51_64

private theorem p51_56 :
    Dense.pack ((data.drop 56).take 8) 683 8 5 1 v51_64 = v51_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_56 : Dense.pack (data.drop 56) 683 8 5 1 0 = v51_56 :=
  Dense.suffix (start := 56) (count := 8) q51_64 p51_56

private noncomputable def v51_48 : Nat :=
  sevenBlock! data 683 8 5 1 48 8 v51_56

private theorem p51_48 :
    Dense.pack ((data.drop 48).take 8) 683 8 5 1 v51_56 = v51_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_48 : Dense.pack (data.drop 48) 683 8 5 1 0 = v51_48 :=
  Dense.suffix (start := 48) (count := 8) q51_56 p51_48

private noncomputable def v51_40 : Nat :=
  sevenBlock! data 683 8 5 1 40 8 v51_48

private theorem p51_40 :
    Dense.pack ((data.drop 40).take 8) 683 8 5 1 v51_48 = v51_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_40 : Dense.pack (data.drop 40) 683 8 5 1 0 = v51_40 :=
  Dense.suffix (start := 40) (count := 8) q51_48 p51_40

private noncomputable def v51_32 : Nat :=
  sevenBlock! data 683 8 5 1 32 8 v51_40

private theorem p51_32 :
    Dense.pack ((data.drop 32).take 8) 683 8 5 1 v51_40 = v51_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_32 : Dense.pack (data.drop 32) 683 8 5 1 0 = v51_32 :=
  Dense.suffix (start := 32) (count := 8) q51_40 p51_32

private noncomputable def v51_24 : Nat :=
  sevenBlock! data 683 8 5 1 24 8 v51_32

private theorem p51_24 :
    Dense.pack ((data.drop 24).take 8) 683 8 5 1 v51_32 = v51_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_24 : Dense.pack (data.drop 24) 683 8 5 1 0 = v51_24 :=
  Dense.suffix (start := 24) (count := 8) q51_32 p51_24

private noncomputable def v51_16 : Nat :=
  sevenBlock! data 683 8 5 1 16 8 v51_24

private theorem p51_16 :
    Dense.pack ((data.drop 16).take 8) 683 8 5 1 v51_24 = v51_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_16 : Dense.pack (data.drop 16) 683 8 5 1 0 = v51_16 :=
  Dense.suffix (start := 16) (count := 8) q51_24 p51_16

private noncomputable def v51_8 : Nat :=
  sevenBlock! data 683 8 5 1 8 8 v51_16

private theorem p51_8 :
    Dense.pack ((data.drop 8).take 8) 683 8 5 1 v51_16 = v51_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q51_8 : Dense.pack (data.drop 8) 683 8 5 1 0 = v51_8 :=
  Dense.suffix (start := 8) (count := 8) q51_16 p51_8

private theorem p51_0 : Dense.pack (data.take 8) 683 8 5 1 v51_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed51 : Dense.widePack data 683 8 5 1 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q51_8 p51_0

private noncomputable def v52_64 : Nat :=
  sevenBlock! data 683 10 5 2 64 4 0

private theorem q52_64 : Dense.pack (data.drop 64) 683 10 5 2 0 = v52_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v52_56 : Nat :=
  sevenBlock! data 683 10 5 2 56 8 v52_64

private theorem p52_56 :
    Dense.pack ((data.drop 56).take 8) 683 10 5 2 v52_64 = v52_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_56 : Dense.pack (data.drop 56) 683 10 5 2 0 = v52_56 :=
  Dense.suffix (start := 56) (count := 8) q52_64 p52_56

private noncomputable def v52_48 : Nat :=
  sevenBlock! data 683 10 5 2 48 8 v52_56

private theorem p52_48 :
    Dense.pack ((data.drop 48).take 8) 683 10 5 2 v52_56 = v52_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_48 : Dense.pack (data.drop 48) 683 10 5 2 0 = v52_48 :=
  Dense.suffix (start := 48) (count := 8) q52_56 p52_48

private noncomputable def v52_40 : Nat :=
  sevenBlock! data 683 10 5 2 40 8 v52_48

private theorem p52_40 :
    Dense.pack ((data.drop 40).take 8) 683 10 5 2 v52_48 = v52_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_40 : Dense.pack (data.drop 40) 683 10 5 2 0 = v52_40 :=
  Dense.suffix (start := 40) (count := 8) q52_48 p52_40

private noncomputable def v52_32 : Nat :=
  sevenBlock! data 683 10 5 2 32 8 v52_40

private theorem p52_32 :
    Dense.pack ((data.drop 32).take 8) 683 10 5 2 v52_40 = v52_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_32 : Dense.pack (data.drop 32) 683 10 5 2 0 = v52_32 :=
  Dense.suffix (start := 32) (count := 8) q52_40 p52_32

private noncomputable def v52_24 : Nat :=
  sevenBlock! data 683 10 5 2 24 8 v52_32

private theorem p52_24 :
    Dense.pack ((data.drop 24).take 8) 683 10 5 2 v52_32 = v52_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_24 : Dense.pack (data.drop 24) 683 10 5 2 0 = v52_24 :=
  Dense.suffix (start := 24) (count := 8) q52_32 p52_24

private noncomputable def v52_16 : Nat :=
  sevenBlock! data 683 10 5 2 16 8 v52_24

private theorem p52_16 :
    Dense.pack ((data.drop 16).take 8) 683 10 5 2 v52_24 = v52_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_16 : Dense.pack (data.drop 16) 683 10 5 2 0 = v52_16 :=
  Dense.suffix (start := 16) (count := 8) q52_24 p52_16

private noncomputable def v52_8 : Nat :=
  sevenBlock! data 683 10 5 2 8 8 v52_16

private theorem p52_8 :
    Dense.pack ((data.drop 8).take 8) 683 10 5 2 v52_16 = v52_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q52_8 : Dense.pack (data.drop 8) 683 10 5 2 0 = v52_8 :=
  Dense.suffix (start := 8) (count := 8) q52_16 p52_8

private theorem p52_0 : Dense.pack (data.take 8) 683 10 5 2 v52_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed52 : Dense.widePack data 683 10 5 2 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q52_8 p52_0

end Erdos699.Peaks.Eight.Product1020.Poly
