module

public import Erdos699.EightProduct1020PolyData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Taylor conditions at first coordinate 4
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product1020.Poly
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

private noncomputable def v40_64 : Nat :=
  sevenBlock! data 683 17 4 0 64 4 0

private theorem q40_64 : Dense.pack (data.drop 64) 683 17 4 0 0 = v40_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v40_56 : Nat :=
  sevenBlock! data 683 17 4 0 56 8 v40_64

private theorem p40_56 :
    Dense.pack ((data.drop 56).take 8) 683 17 4 0 v40_64 = v40_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_56 : Dense.pack (data.drop 56) 683 17 4 0 0 = v40_56 :=
  Dense.suffix (start := 56) (count := 8) q40_64 p40_56

private noncomputable def v40_48 : Nat :=
  sevenBlock! data 683 17 4 0 48 8 v40_56

private theorem p40_48 :
    Dense.pack ((data.drop 48).take 8) 683 17 4 0 v40_56 = v40_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_48 : Dense.pack (data.drop 48) 683 17 4 0 0 = v40_48 :=
  Dense.suffix (start := 48) (count := 8) q40_56 p40_48

private noncomputable def v40_40 : Nat :=
  sevenBlock! data 683 17 4 0 40 8 v40_48

private theorem p40_40 :
    Dense.pack ((data.drop 40).take 8) 683 17 4 0 v40_48 = v40_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_40 : Dense.pack (data.drop 40) 683 17 4 0 0 = v40_40 :=
  Dense.suffix (start := 40) (count := 8) q40_48 p40_40

private noncomputable def v40_32 : Nat :=
  sevenBlock! data 683 17 4 0 32 8 v40_40

private theorem p40_32 :
    Dense.pack ((data.drop 32).take 8) 683 17 4 0 v40_40 = v40_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_32 : Dense.pack (data.drop 32) 683 17 4 0 0 = v40_32 :=
  Dense.suffix (start := 32) (count := 8) q40_40 p40_32

private noncomputable def v40_24 : Nat :=
  sevenBlock! data 683 17 4 0 24 8 v40_32

private theorem p40_24 :
    Dense.pack ((data.drop 24).take 8) 683 17 4 0 v40_32 = v40_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_24 : Dense.pack (data.drop 24) 683 17 4 0 0 = v40_24 :=
  Dense.suffix (start := 24) (count := 8) q40_32 p40_24

private noncomputable def v40_16 : Nat :=
  sevenBlock! data 683 17 4 0 16 8 v40_24

private theorem p40_16 :
    Dense.pack ((data.drop 16).take 8) 683 17 4 0 v40_24 = v40_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_16 : Dense.pack (data.drop 16) 683 17 4 0 0 = v40_16 :=
  Dense.suffix (start := 16) (count := 8) q40_24 p40_16

private noncomputable def v40_8 : Nat :=
  sevenBlock! data 683 17 4 0 8 8 v40_16

private theorem p40_8 :
    Dense.pack ((data.drop 8).take 8) 683 17 4 0 v40_16 = v40_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q40_8 : Dense.pack (data.drop 8) 683 17 4 0 0 = v40_8 :=
  Dense.suffix (start := 8) (count := 8) q40_16 p40_8

private theorem p40_0 : Dense.pack (data.take 8) 683 17 4 0 v40_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed40 : Dense.widePack data 683 17 4 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q40_8 p40_0

private noncomputable def v41_64 : Nat :=
  sevenBlock! data 683 14 4 1 64 4 0

private theorem q41_64 : Dense.pack (data.drop 64) 683 14 4 1 0 = v41_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v41_56 : Nat :=
  sevenBlock! data 683 14 4 1 56 8 v41_64

private theorem p41_56 :
    Dense.pack ((data.drop 56).take 8) 683 14 4 1 v41_64 = v41_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_56 : Dense.pack (data.drop 56) 683 14 4 1 0 = v41_56 :=
  Dense.suffix (start := 56) (count := 8) q41_64 p41_56

private noncomputable def v41_48 : Nat :=
  sevenBlock! data 683 14 4 1 48 8 v41_56

private theorem p41_48 :
    Dense.pack ((data.drop 48).take 8) 683 14 4 1 v41_56 = v41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_48 : Dense.pack (data.drop 48) 683 14 4 1 0 = v41_48 :=
  Dense.suffix (start := 48) (count := 8) q41_56 p41_48

private noncomputable def v41_40 : Nat :=
  sevenBlock! data 683 14 4 1 40 8 v41_48

private theorem p41_40 :
    Dense.pack ((data.drop 40).take 8) 683 14 4 1 v41_48 = v41_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_40 : Dense.pack (data.drop 40) 683 14 4 1 0 = v41_40 :=
  Dense.suffix (start := 40) (count := 8) q41_48 p41_40

private noncomputable def v41_32 : Nat :=
  sevenBlock! data 683 14 4 1 32 8 v41_40

private theorem p41_32 :
    Dense.pack ((data.drop 32).take 8) 683 14 4 1 v41_40 = v41_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_32 : Dense.pack (data.drop 32) 683 14 4 1 0 = v41_32 :=
  Dense.suffix (start := 32) (count := 8) q41_40 p41_32

private noncomputable def v41_24 : Nat :=
  sevenBlock! data 683 14 4 1 24 8 v41_32

private theorem p41_24 :
    Dense.pack ((data.drop 24).take 8) 683 14 4 1 v41_32 = v41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_24 : Dense.pack (data.drop 24) 683 14 4 1 0 = v41_24 :=
  Dense.suffix (start := 24) (count := 8) q41_32 p41_24

private noncomputable def v41_16 : Nat :=
  sevenBlock! data 683 14 4 1 16 8 v41_24

private theorem p41_16 :
    Dense.pack ((data.drop 16).take 8) 683 14 4 1 v41_24 = v41_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_16 : Dense.pack (data.drop 16) 683 14 4 1 0 = v41_16 :=
  Dense.suffix (start := 16) (count := 8) q41_24 p41_16

private noncomputable def v41_8 : Nat :=
  sevenBlock! data 683 14 4 1 8 8 v41_16

private theorem p41_8 :
    Dense.pack ((data.drop 8).take 8) 683 14 4 1 v41_16 = v41_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q41_8 : Dense.pack (data.drop 8) 683 14 4 1 0 = v41_8 :=
  Dense.suffix (start := 8) (count := 8) q41_16 p41_8

private theorem p41_0 : Dense.pack (data.take 8) 683 14 4 1 v41_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed41 : Dense.widePack data 683 14 4 1 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q41_8 p41_0

private noncomputable def v42_64 : Nat :=
  sevenBlock! data 683 14 4 2 64 4 0

private theorem q42_64 : Dense.pack (data.drop 64) 683 14 4 2 0 = v42_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v42_56 : Nat :=
  sevenBlock! data 683 14 4 2 56 8 v42_64

private theorem p42_56 :
    Dense.pack ((data.drop 56).take 8) 683 14 4 2 v42_64 = v42_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_56 : Dense.pack (data.drop 56) 683 14 4 2 0 = v42_56 :=
  Dense.suffix (start := 56) (count := 8) q42_64 p42_56

private noncomputable def v42_48 : Nat :=
  sevenBlock! data 683 14 4 2 48 8 v42_56

private theorem p42_48 :
    Dense.pack ((data.drop 48).take 8) 683 14 4 2 v42_56 = v42_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_48 : Dense.pack (data.drop 48) 683 14 4 2 0 = v42_48 :=
  Dense.suffix (start := 48) (count := 8) q42_56 p42_48

private noncomputable def v42_40 : Nat :=
  sevenBlock! data 683 14 4 2 40 8 v42_48

private theorem p42_40 :
    Dense.pack ((data.drop 40).take 8) 683 14 4 2 v42_48 = v42_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_40 : Dense.pack (data.drop 40) 683 14 4 2 0 = v42_40 :=
  Dense.suffix (start := 40) (count := 8) q42_48 p42_40

private noncomputable def v42_32 : Nat :=
  sevenBlock! data 683 14 4 2 32 8 v42_40

private theorem p42_32 :
    Dense.pack ((data.drop 32).take 8) 683 14 4 2 v42_40 = v42_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_32 : Dense.pack (data.drop 32) 683 14 4 2 0 = v42_32 :=
  Dense.suffix (start := 32) (count := 8) q42_40 p42_32

private noncomputable def v42_24 : Nat :=
  sevenBlock! data 683 14 4 2 24 8 v42_32

private theorem p42_24 :
    Dense.pack ((data.drop 24).take 8) 683 14 4 2 v42_32 = v42_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_24 : Dense.pack (data.drop 24) 683 14 4 2 0 = v42_24 :=
  Dense.suffix (start := 24) (count := 8) q42_32 p42_24

private noncomputable def v42_16 : Nat :=
  sevenBlock! data 683 14 4 2 16 8 v42_24

private theorem p42_16 :
    Dense.pack ((data.drop 16).take 8) 683 14 4 2 v42_24 = v42_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_16 : Dense.pack (data.drop 16) 683 14 4 2 0 = v42_16 :=
  Dense.suffix (start := 16) (count := 8) q42_24 p42_16

private noncomputable def v42_8 : Nat :=
  sevenBlock! data 683 14 4 2 8 8 v42_16

private theorem p42_8 :
    Dense.pack ((data.drop 8).take 8) 683 14 4 2 v42_16 = v42_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q42_8 : Dense.pack (data.drop 8) 683 14 4 2 0 = v42_8 :=
  Dense.suffix (start := 8) (count := 8) q42_16 p42_8

private theorem p42_0 : Dense.pack (data.take 8) 683 14 4 2 v42_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed42 : Dense.widePack data 683 14 4 2 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q42_8 p42_0

private noncomputable def v43_64 : Nat :=
  sevenBlock! data 683 17 4 3 64 4 0

private theorem q43_64 : Dense.pack (data.drop 64) 683 17 4 3 0 = v43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v43_56 : Nat :=
  sevenBlock! data 683 17 4 3 56 8 v43_64

private theorem p43_56 :
    Dense.pack ((data.drop 56).take 8) 683 17 4 3 v43_64 = v43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_56 : Dense.pack (data.drop 56) 683 17 4 3 0 = v43_56 :=
  Dense.suffix (start := 56) (count := 8) q43_64 p43_56

private noncomputable def v43_48 : Nat :=
  sevenBlock! data 683 17 4 3 48 8 v43_56

private theorem p43_48 :
    Dense.pack ((data.drop 48).take 8) 683 17 4 3 v43_56 = v43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_48 : Dense.pack (data.drop 48) 683 17 4 3 0 = v43_48 :=
  Dense.suffix (start := 48) (count := 8) q43_56 p43_48

private noncomputable def v43_40 : Nat :=
  sevenBlock! data 683 17 4 3 40 8 v43_48

private theorem p43_40 :
    Dense.pack ((data.drop 40).take 8) 683 17 4 3 v43_48 = v43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_40 : Dense.pack (data.drop 40) 683 17 4 3 0 = v43_40 :=
  Dense.suffix (start := 40) (count := 8) q43_48 p43_40

private noncomputable def v43_32 : Nat :=
  sevenBlock! data 683 17 4 3 32 8 v43_40

private theorem p43_32 :
    Dense.pack ((data.drop 32).take 8) 683 17 4 3 v43_40 = v43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_32 : Dense.pack (data.drop 32) 683 17 4 3 0 = v43_32 :=
  Dense.suffix (start := 32) (count := 8) q43_40 p43_32

private noncomputable def v43_24 : Nat :=
  sevenBlock! data 683 17 4 3 24 8 v43_32

private theorem p43_24 :
    Dense.pack ((data.drop 24).take 8) 683 17 4 3 v43_32 = v43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_24 : Dense.pack (data.drop 24) 683 17 4 3 0 = v43_24 :=
  Dense.suffix (start := 24) (count := 8) q43_32 p43_24

private noncomputable def v43_16 : Nat :=
  sevenBlock! data 683 17 4 3 16 8 v43_24

private theorem p43_16 :
    Dense.pack ((data.drop 16).take 8) 683 17 4 3 v43_24 = v43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_16 : Dense.pack (data.drop 16) 683 17 4 3 0 = v43_16 :=
  Dense.suffix (start := 16) (count := 8) q43_24 p43_16

private noncomputable def v43_8 : Nat :=
  sevenBlock! data 683 17 4 3 8 8 v43_16

private theorem p43_8 :
    Dense.pack ((data.drop 8).take 8) 683 17 4 3 v43_16 = v43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q43_8 : Dense.pack (data.drop 8) 683 17 4 3 0 = v43_8 :=
  Dense.suffix (start := 8) (count := 8) q43_16 p43_8

private theorem p43_0 : Dense.pack (data.take 8) 683 17 4 3 v43_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed43 : Dense.widePack data 683 17 4 3 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q43_8 p43_0

end Erdos699.Peaks.Eight.Product1020.Poly
