module

public import Erdos699.EightProduct2101PolyData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Taylor conditions at first coordinate 1
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product2101.Poly
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

private noncomputable def v10_56 : Nat :=
  sevenBlock! data 693 1 1 0 56 8 0

private theorem q10_56 : Dense.pack (data.drop 56) 693 1 1 0 0 = v10_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v10_48 : Nat :=
  sevenBlock! data 693 1 1 0 48 8 v10_56

private theorem p10_48 :
    Dense.pack ((data.drop 48).take 8) 693 1 1 0 v10_56 = v10_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_48 : Dense.pack (data.drop 48) 693 1 1 0 0 = v10_48 :=
  Dense.suffix (start := 48) (count := 8) q10_56 p10_48

private noncomputable def v10_40 : Nat :=
  sevenBlock! data 693 1 1 0 40 8 v10_48

private theorem p10_40 :
    Dense.pack ((data.drop 40).take 8) 693 1 1 0 v10_48 = v10_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_40 : Dense.pack (data.drop 40) 693 1 1 0 0 = v10_40 :=
  Dense.suffix (start := 40) (count := 8) q10_48 p10_40

private noncomputable def v10_32 : Nat :=
  sevenBlock! data 693 1 1 0 32 8 v10_40

private theorem p10_32 :
    Dense.pack ((data.drop 32).take 8) 693 1 1 0 v10_40 = v10_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_32 : Dense.pack (data.drop 32) 693 1 1 0 0 = v10_32 :=
  Dense.suffix (start := 32) (count := 8) q10_40 p10_32

private noncomputable def v10_24 : Nat :=
  sevenBlock! data 693 1 1 0 24 8 v10_32

private theorem p10_24 :
    Dense.pack ((data.drop 24).take 8) 693 1 1 0 v10_32 = v10_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_24 : Dense.pack (data.drop 24) 693 1 1 0 0 = v10_24 :=
  Dense.suffix (start := 24) (count := 8) q10_32 p10_24

private noncomputable def v10_16 : Nat :=
  sevenBlock! data 693 1 1 0 16 8 v10_24

private theorem p10_16 :
    Dense.pack ((data.drop 16).take 8) 693 1 1 0 v10_24 = v10_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_16 : Dense.pack (data.drop 16) 693 1 1 0 0 = v10_16 :=
  Dense.suffix (start := 16) (count := 8) q10_24 p10_16

private noncomputable def v10_8 : Nat :=
  sevenBlock! data 693 1 1 0 8 8 v10_16

private theorem p10_8 :
    Dense.pack ((data.drop 8).take 8) 693 1 1 0 v10_16 = v10_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q10_8 : Dense.pack (data.drop 8) 693 1 1 0 0 = v10_8 :=
  Dense.suffix (start := 8) (count := 8) q10_16 p10_8

private theorem p10_0 : Dense.pack (data.take 8) 693 1 1 0 v10_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed10 : Dense.widePack data 693 1 1 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q10_8 p10_0

private noncomputable def v11_56 : Nat :=
  sevenBlock! data 693 5 1 1 56 8 0

private theorem q11_56 : Dense.pack (data.drop 56) 693 5 1 1 0 = v11_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v11_48 : Nat :=
  sevenBlock! data 693 5 1 1 48 8 v11_56

private theorem p11_48 :
    Dense.pack ((data.drop 48).take 8) 693 5 1 1 v11_56 = v11_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_48 : Dense.pack (data.drop 48) 693 5 1 1 0 = v11_48 :=
  Dense.suffix (start := 48) (count := 8) q11_56 p11_48

private noncomputable def v11_40 : Nat :=
  sevenBlock! data 693 5 1 1 40 8 v11_48

private theorem p11_40 :
    Dense.pack ((data.drop 40).take 8) 693 5 1 1 v11_48 = v11_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_40 : Dense.pack (data.drop 40) 693 5 1 1 0 = v11_40 :=
  Dense.suffix (start := 40) (count := 8) q11_48 p11_40

private noncomputable def v11_32 : Nat :=
  sevenBlock! data 693 5 1 1 32 8 v11_40

private theorem p11_32 :
    Dense.pack ((data.drop 32).take 8) 693 5 1 1 v11_40 = v11_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_32 : Dense.pack (data.drop 32) 693 5 1 1 0 = v11_32 :=
  Dense.suffix (start := 32) (count := 8) q11_40 p11_32

private noncomputable def v11_24 : Nat :=
  sevenBlock! data 693 5 1 1 24 8 v11_32

private theorem p11_24 :
    Dense.pack ((data.drop 24).take 8) 693 5 1 1 v11_32 = v11_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_24 : Dense.pack (data.drop 24) 693 5 1 1 0 = v11_24 :=
  Dense.suffix (start := 24) (count := 8) q11_32 p11_24

private noncomputable def v11_16 : Nat :=
  sevenBlock! data 693 5 1 1 16 8 v11_24

private theorem p11_16 :
    Dense.pack ((data.drop 16).take 8) 693 5 1 1 v11_24 = v11_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_16 : Dense.pack (data.drop 16) 693 5 1 1 0 = v11_16 :=
  Dense.suffix (start := 16) (count := 8) q11_24 p11_16

private noncomputable def v11_8 : Nat :=
  sevenBlock! data 693 5 1 1 8 8 v11_16

private theorem p11_8 :
    Dense.pack ((data.drop 8).take 8) 693 5 1 1 v11_16 = v11_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q11_8 : Dense.pack (data.drop 8) 693 5 1 1 0 = v11_8 :=
  Dense.suffix (start := 8) (count := 8) q11_16 p11_8

private theorem p11_0 : Dense.pack (data.take 8) 693 5 1 1 v11_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed11 : Dense.widePack data 693 5 1 1 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q11_8 p11_0

private noncomputable def v12_56 : Nat :=
  sevenBlock! data 693 15 1 2 56 8 0

private theorem q12_56 : Dense.pack (data.drop 56) 693 15 1 2 0 = v12_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v12_48 : Nat :=
  sevenBlock! data 693 15 1 2 48 8 v12_56

private theorem p12_48 :
    Dense.pack ((data.drop 48).take 8) 693 15 1 2 v12_56 = v12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_48 : Dense.pack (data.drop 48) 693 15 1 2 0 = v12_48 :=
  Dense.suffix (start := 48) (count := 8) q12_56 p12_48

private noncomputable def v12_40 : Nat :=
  sevenBlock! data 693 15 1 2 40 8 v12_48

private theorem p12_40 :
    Dense.pack ((data.drop 40).take 8) 693 15 1 2 v12_48 = v12_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_40 : Dense.pack (data.drop 40) 693 15 1 2 0 = v12_40 :=
  Dense.suffix (start := 40) (count := 8) q12_48 p12_40

private noncomputable def v12_32 : Nat :=
  sevenBlock! data 693 15 1 2 32 8 v12_40

private theorem p12_32 :
    Dense.pack ((data.drop 32).take 8) 693 15 1 2 v12_40 = v12_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_32 : Dense.pack (data.drop 32) 693 15 1 2 0 = v12_32 :=
  Dense.suffix (start := 32) (count := 8) q12_40 p12_32

private noncomputable def v12_24 : Nat :=
  sevenBlock! data 693 15 1 2 24 8 v12_32

private theorem p12_24 :
    Dense.pack ((data.drop 24).take 8) 693 15 1 2 v12_32 = v12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_24 : Dense.pack (data.drop 24) 693 15 1 2 0 = v12_24 :=
  Dense.suffix (start := 24) (count := 8) q12_32 p12_24

private noncomputable def v12_16 : Nat :=
  sevenBlock! data 693 15 1 2 16 8 v12_24

private theorem p12_16 :
    Dense.pack ((data.drop 16).take 8) 693 15 1 2 v12_24 = v12_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_16 : Dense.pack (data.drop 16) 693 15 1 2 0 = v12_16 :=
  Dense.suffix (start := 16) (count := 8) q12_24 p12_16

private noncomputable def v12_8 : Nat :=
  sevenBlock! data 693 15 1 2 8 8 v12_16

private theorem p12_8 :
    Dense.pack ((data.drop 8).take 8) 693 15 1 2 v12_16 = v12_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q12_8 : Dense.pack (data.drop 8) 693 15 1 2 0 = v12_8 :=
  Dense.suffix (start := 8) (count := 8) q12_16 p12_8

private theorem p12_0 : Dense.pack (data.take 8) 693 15 1 2 v12_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed12 : Dense.widePack data 693 15 1 2 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q12_8 p12_0

private noncomputable def v13_56 : Nat :=
  sevenBlock! data 693 10 1 3 56 8 0

private theorem q13_56 : Dense.pack (data.drop 56) 693 10 1 3 0 = v13_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v13_48 : Nat :=
  sevenBlock! data 693 10 1 3 48 8 v13_56

private theorem p13_48 :
    Dense.pack ((data.drop 48).take 8) 693 10 1 3 v13_56 = v13_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_48 : Dense.pack (data.drop 48) 693 10 1 3 0 = v13_48 :=
  Dense.suffix (start := 48) (count := 8) q13_56 p13_48

private noncomputable def v13_40 : Nat :=
  sevenBlock! data 693 10 1 3 40 8 v13_48

private theorem p13_40 :
    Dense.pack ((data.drop 40).take 8) 693 10 1 3 v13_48 = v13_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_40 : Dense.pack (data.drop 40) 693 10 1 3 0 = v13_40 :=
  Dense.suffix (start := 40) (count := 8) q13_48 p13_40

private noncomputable def v13_32 : Nat :=
  sevenBlock! data 693 10 1 3 32 8 v13_40

private theorem p13_32 :
    Dense.pack ((data.drop 32).take 8) 693 10 1 3 v13_40 = v13_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_32 : Dense.pack (data.drop 32) 693 10 1 3 0 = v13_32 :=
  Dense.suffix (start := 32) (count := 8) q13_40 p13_32

private noncomputable def v13_24 : Nat :=
  sevenBlock! data 693 10 1 3 24 8 v13_32

private theorem p13_24 :
    Dense.pack ((data.drop 24).take 8) 693 10 1 3 v13_32 = v13_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_24 : Dense.pack (data.drop 24) 693 10 1 3 0 = v13_24 :=
  Dense.suffix (start := 24) (count := 8) q13_32 p13_24

private noncomputable def v13_16 : Nat :=
  sevenBlock! data 693 10 1 3 16 8 v13_24

private theorem p13_16 :
    Dense.pack ((data.drop 16).take 8) 693 10 1 3 v13_24 = v13_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_16 : Dense.pack (data.drop 16) 693 10 1 3 0 = v13_16 :=
  Dense.suffix (start := 16) (count := 8) q13_24 p13_16

private noncomputable def v13_8 : Nat :=
  sevenBlock! data 693 10 1 3 8 8 v13_16

private theorem p13_8 :
    Dense.pack ((data.drop 8).take 8) 693 10 1 3 v13_16 = v13_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q13_8 : Dense.pack (data.drop 8) 693 10 1 3 0 = v13_8 :=
  Dense.suffix (start := 8) (count := 8) q13_16 p13_8

private theorem p13_0 : Dense.pack (data.take 8) 693 10 1 3 v13_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed13 : Dense.widePack data 693 10 1 3 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q13_8 p13_0

private noncomputable def v14_56 : Nat :=
  sevenBlock! data 693 14 1 4 56 8 0

private theorem q14_56 : Dense.pack (data.drop 56) 693 14 1 4 0 = v14_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v14_48 : Nat :=
  sevenBlock! data 693 14 1 4 48 8 v14_56

private theorem p14_48 :
    Dense.pack ((data.drop 48).take 8) 693 14 1 4 v14_56 = v14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_48 : Dense.pack (data.drop 48) 693 14 1 4 0 = v14_48 :=
  Dense.suffix (start := 48) (count := 8) q14_56 p14_48

private noncomputable def v14_40 : Nat :=
  sevenBlock! data 693 14 1 4 40 8 v14_48

private theorem p14_40 :
    Dense.pack ((data.drop 40).take 8) 693 14 1 4 v14_48 = v14_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_40 : Dense.pack (data.drop 40) 693 14 1 4 0 = v14_40 :=
  Dense.suffix (start := 40) (count := 8) q14_48 p14_40

private noncomputable def v14_32 : Nat :=
  sevenBlock! data 693 14 1 4 32 8 v14_40

private theorem p14_32 :
    Dense.pack ((data.drop 32).take 8) 693 14 1 4 v14_40 = v14_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_32 : Dense.pack (data.drop 32) 693 14 1 4 0 = v14_32 :=
  Dense.suffix (start := 32) (count := 8) q14_40 p14_32

private noncomputable def v14_24 : Nat :=
  sevenBlock! data 693 14 1 4 24 8 v14_32

private theorem p14_24 :
    Dense.pack ((data.drop 24).take 8) 693 14 1 4 v14_32 = v14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_24 : Dense.pack (data.drop 24) 693 14 1 4 0 = v14_24 :=
  Dense.suffix (start := 24) (count := 8) q14_32 p14_24

private noncomputable def v14_16 : Nat :=
  sevenBlock! data 693 14 1 4 16 8 v14_24

private theorem p14_16 :
    Dense.pack ((data.drop 16).take 8) 693 14 1 4 v14_24 = v14_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_16 : Dense.pack (data.drop 16) 693 14 1 4 0 = v14_16 :=
  Dense.suffix (start := 16) (count := 8) q14_24 p14_16

private noncomputable def v14_8 : Nat :=
  sevenBlock! data 693 14 1 4 8 8 v14_16

private theorem p14_8 :
    Dense.pack ((data.drop 8).take 8) 693 14 1 4 v14_16 = v14_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q14_8 : Dense.pack (data.drop 8) 693 14 1 4 0 = v14_8 :=
  Dense.suffix (start := 8) (count := 8) q14_16 p14_8

private theorem p14_0 : Dense.pack (data.take 8) 693 14 1 4 v14_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed14 : Dense.widePack data 693 14 1 4 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q14_8 p14_0

private noncomputable def v15_56 : Nat :=
  sevenBlock! data 693 8 1 5 56 8 0

private theorem q15_56 : Dense.pack (data.drop 56) 693 8 1 5 0 = v15_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v15_48 : Nat :=
  sevenBlock! data 693 8 1 5 48 8 v15_56

private theorem p15_48 :
    Dense.pack ((data.drop 48).take 8) 693 8 1 5 v15_56 = v15_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_48 : Dense.pack (data.drop 48) 693 8 1 5 0 = v15_48 :=
  Dense.suffix (start := 48) (count := 8) q15_56 p15_48

private noncomputable def v15_40 : Nat :=
  sevenBlock! data 693 8 1 5 40 8 v15_48

private theorem p15_40 :
    Dense.pack ((data.drop 40).take 8) 693 8 1 5 v15_48 = v15_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_40 : Dense.pack (data.drop 40) 693 8 1 5 0 = v15_40 :=
  Dense.suffix (start := 40) (count := 8) q15_48 p15_40

private noncomputable def v15_32 : Nat :=
  sevenBlock! data 693 8 1 5 32 8 v15_40

private theorem p15_32 :
    Dense.pack ((data.drop 32).take 8) 693 8 1 5 v15_40 = v15_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_32 : Dense.pack (data.drop 32) 693 8 1 5 0 = v15_32 :=
  Dense.suffix (start := 32) (count := 8) q15_40 p15_32

private noncomputable def v15_24 : Nat :=
  sevenBlock! data 693 8 1 5 24 8 v15_32

private theorem p15_24 :
    Dense.pack ((data.drop 24).take 8) 693 8 1 5 v15_32 = v15_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_24 : Dense.pack (data.drop 24) 693 8 1 5 0 = v15_24 :=
  Dense.suffix (start := 24) (count := 8) q15_32 p15_24

private noncomputable def v15_16 : Nat :=
  sevenBlock! data 693 8 1 5 16 8 v15_24

private theorem p15_16 :
    Dense.pack ((data.drop 16).take 8) 693 8 1 5 v15_24 = v15_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_16 : Dense.pack (data.drop 16) 693 8 1 5 0 = v15_16 :=
  Dense.suffix (start := 16) (count := 8) q15_24 p15_16

private noncomputable def v15_8 : Nat :=
  sevenBlock! data 693 8 1 5 8 8 v15_16

private theorem p15_8 :
    Dense.pack ((data.drop 8).take 8) 693 8 1 5 v15_16 = v15_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q15_8 : Dense.pack (data.drop 8) 693 8 1 5 0 = v15_8 :=
  Dense.suffix (start := 8) (count := 8) q15_16 p15_8

private theorem p15_0 : Dense.pack (data.take 8) 693 8 1 5 v15_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed15 : Dense.widePack data 693 8 1 5 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q15_8 p15_0

private noncomputable def v16_56 : Nat :=
  sevenBlock! data 693 4 1 6 56 8 0

private theorem q16_56 : Dense.pack (data.drop 56) 693 4 1 6 0 = v16_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v16_48 : Nat :=
  sevenBlock! data 693 4 1 6 48 8 v16_56

private theorem p16_48 :
    Dense.pack ((data.drop 48).take 8) 693 4 1 6 v16_56 = v16_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_48 : Dense.pack (data.drop 48) 693 4 1 6 0 = v16_48 :=
  Dense.suffix (start := 48) (count := 8) q16_56 p16_48

private noncomputable def v16_40 : Nat :=
  sevenBlock! data 693 4 1 6 40 8 v16_48

private theorem p16_40 :
    Dense.pack ((data.drop 40).take 8) 693 4 1 6 v16_48 = v16_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_40 : Dense.pack (data.drop 40) 693 4 1 6 0 = v16_40 :=
  Dense.suffix (start := 40) (count := 8) q16_48 p16_40

private noncomputable def v16_32 : Nat :=
  sevenBlock! data 693 4 1 6 32 8 v16_40

private theorem p16_32 :
    Dense.pack ((data.drop 32).take 8) 693 4 1 6 v16_40 = v16_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_32 : Dense.pack (data.drop 32) 693 4 1 6 0 = v16_32 :=
  Dense.suffix (start := 32) (count := 8) q16_40 p16_32

private noncomputable def v16_24 : Nat :=
  sevenBlock! data 693 4 1 6 24 8 v16_32

private theorem p16_24 :
    Dense.pack ((data.drop 24).take 8) 693 4 1 6 v16_32 = v16_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_24 : Dense.pack (data.drop 24) 693 4 1 6 0 = v16_24 :=
  Dense.suffix (start := 24) (count := 8) q16_32 p16_24

private noncomputable def v16_16 : Nat :=
  sevenBlock! data 693 4 1 6 16 8 v16_24

private theorem p16_16 :
    Dense.pack ((data.drop 16).take 8) 693 4 1 6 v16_24 = v16_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_16 : Dense.pack (data.drop 16) 693 4 1 6 0 = v16_16 :=
  Dense.suffix (start := 16) (count := 8) q16_24 p16_16

private noncomputable def v16_8 : Nat :=
  sevenBlock! data 693 4 1 6 8 8 v16_16

private theorem p16_8 :
    Dense.pack ((data.drop 8).take 8) 693 4 1 6 v16_16 = v16_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q16_8 : Dense.pack (data.drop 8) 693 4 1 6 0 = v16_8 :=
  Dense.suffix (start := 8) (count := 8) q16_16 p16_8

private theorem p16_0 : Dense.pack (data.take 8) 693 4 1 6 v16_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed16 : Dense.widePack data 693 4 1 6 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q16_8 p16_0

end Erdos699.Peaks.Eight.Product2101.Poly
