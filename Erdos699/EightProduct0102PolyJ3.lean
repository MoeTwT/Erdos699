module

public import Erdos699.EightProduct0102PolyData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Taylor conditions at first coordinate 3
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product0102.Poly
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

private noncomputable def v30_56 : Nat :=
  sevenBlock! data 820 15 3 0 56 6 0

private theorem q30_56 : Dense.pack (data.drop 56) 820 15 3 0 0 = v30_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v30_48 : Nat :=
  sevenBlock! data 820 15 3 0 48 8 v30_56

private theorem p30_48 :
    Dense.pack ((data.drop 48).take 8) 820 15 3 0 v30_56 = v30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_48 : Dense.pack (data.drop 48) 820 15 3 0 0 = v30_48 :=
  Dense.suffix (start := 48) (count := 8) q30_56 p30_48

private noncomputable def v30_40 : Nat :=
  sevenBlock! data 820 15 3 0 40 8 v30_48

private theorem p30_40 :
    Dense.pack ((data.drop 40).take 8) 820 15 3 0 v30_48 = v30_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_40 : Dense.pack (data.drop 40) 820 15 3 0 0 = v30_40 :=
  Dense.suffix (start := 40) (count := 8) q30_48 p30_40

private noncomputable def v30_32 : Nat :=
  sevenBlock! data 820 15 3 0 32 8 v30_40

private theorem p30_32 :
    Dense.pack ((data.drop 32).take 8) 820 15 3 0 v30_40 = v30_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_32 : Dense.pack (data.drop 32) 820 15 3 0 0 = v30_32 :=
  Dense.suffix (start := 32) (count := 8) q30_40 p30_32

private noncomputable def v30_24 : Nat :=
  sevenBlock! data 820 15 3 0 24 8 v30_32

private theorem p30_24 :
    Dense.pack ((data.drop 24).take 8) 820 15 3 0 v30_32 = v30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_24 : Dense.pack (data.drop 24) 820 15 3 0 0 = v30_24 :=
  Dense.suffix (start := 24) (count := 8) q30_32 p30_24

private noncomputable def v30_16 : Nat :=
  sevenBlock! data 820 15 3 0 16 8 v30_24

private theorem p30_16 :
    Dense.pack ((data.drop 16).take 8) 820 15 3 0 v30_24 = v30_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_16 : Dense.pack (data.drop 16) 820 15 3 0 0 = v30_16 :=
  Dense.suffix (start := 16) (count := 8) q30_24 p30_16

private noncomputable def v30_8 : Nat :=
  sevenBlock! data 820 15 3 0 8 8 v30_16

private theorem p30_8 :
    Dense.pack ((data.drop 8).take 8) 820 15 3 0 v30_16 = v30_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q30_8 : Dense.pack (data.drop 8) 820 15 3 0 0 = v30_8 :=
  Dense.suffix (start := 8) (count := 8) q30_16 p30_8

private theorem p30_0 : Dense.pack (data.take 8) 820 15 3 0 v30_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed30 : Dense.widePack data 820 15 3 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q30_8 p30_0

private noncomputable def v31_56 : Nat :=
  sevenBlock! data 820 10 3 1 56 6 0

private theorem q31_56 : Dense.pack (data.drop 56) 820 10 3 1 0 = v31_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v31_48 : Nat :=
  sevenBlock! data 820 10 3 1 48 8 v31_56

private theorem p31_48 :
    Dense.pack ((data.drop 48).take 8) 820 10 3 1 v31_56 = v31_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_48 : Dense.pack (data.drop 48) 820 10 3 1 0 = v31_48 :=
  Dense.suffix (start := 48) (count := 8) q31_56 p31_48

private noncomputable def v31_40 : Nat :=
  sevenBlock! data 820 10 3 1 40 8 v31_48

private theorem p31_40 :
    Dense.pack ((data.drop 40).take 8) 820 10 3 1 v31_48 = v31_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_40 : Dense.pack (data.drop 40) 820 10 3 1 0 = v31_40 :=
  Dense.suffix (start := 40) (count := 8) q31_48 p31_40

private noncomputable def v31_32 : Nat :=
  sevenBlock! data 820 10 3 1 32 8 v31_40

private theorem p31_32 :
    Dense.pack ((data.drop 32).take 8) 820 10 3 1 v31_40 = v31_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_32 : Dense.pack (data.drop 32) 820 10 3 1 0 = v31_32 :=
  Dense.suffix (start := 32) (count := 8) q31_40 p31_32

private noncomputable def v31_24 : Nat :=
  sevenBlock! data 820 10 3 1 24 8 v31_32

private theorem p31_24 :
    Dense.pack ((data.drop 24).take 8) 820 10 3 1 v31_32 = v31_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_24 : Dense.pack (data.drop 24) 820 10 3 1 0 = v31_24 :=
  Dense.suffix (start := 24) (count := 8) q31_32 p31_24

private noncomputable def v31_16 : Nat :=
  sevenBlock! data 820 10 3 1 16 8 v31_24

private theorem p31_16 :
    Dense.pack ((data.drop 16).take 8) 820 10 3 1 v31_24 = v31_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_16 : Dense.pack (data.drop 16) 820 10 3 1 0 = v31_16 :=
  Dense.suffix (start := 16) (count := 8) q31_24 p31_16

private noncomputable def v31_8 : Nat :=
  sevenBlock! data 820 10 3 1 8 8 v31_16

private theorem p31_8 :
    Dense.pack ((data.drop 8).take 8) 820 10 3 1 v31_16 = v31_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q31_8 : Dense.pack (data.drop 8) 820 10 3 1 0 = v31_8 :=
  Dense.suffix (start := 8) (count := 8) q31_16 p31_8

private theorem p31_0 : Dense.pack (data.take 8) 820 10 3 1 v31_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed31 : Dense.widePack data 820 10 3 1 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q31_8 p31_0

private noncomputable def v32_56 : Nat :=
  sevenBlock! data 820 9 3 2 56 6 0

private theorem q32_56 : Dense.pack (data.drop 56) 820 9 3 2 0 = v32_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v32_48 : Nat :=
  sevenBlock! data 820 9 3 2 48 8 v32_56

private theorem p32_48 :
    Dense.pack ((data.drop 48).take 8) 820 9 3 2 v32_56 = v32_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_48 : Dense.pack (data.drop 48) 820 9 3 2 0 = v32_48 :=
  Dense.suffix (start := 48) (count := 8) q32_56 p32_48

private noncomputable def v32_40 : Nat :=
  sevenBlock! data 820 9 3 2 40 8 v32_48

private theorem p32_40 :
    Dense.pack ((data.drop 40).take 8) 820 9 3 2 v32_48 = v32_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_40 : Dense.pack (data.drop 40) 820 9 3 2 0 = v32_40 :=
  Dense.suffix (start := 40) (count := 8) q32_48 p32_40

private noncomputable def v32_32 : Nat :=
  sevenBlock! data 820 9 3 2 32 8 v32_40

private theorem p32_32 :
    Dense.pack ((data.drop 32).take 8) 820 9 3 2 v32_40 = v32_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_32 : Dense.pack (data.drop 32) 820 9 3 2 0 = v32_32 :=
  Dense.suffix (start := 32) (count := 8) q32_40 p32_32

private noncomputable def v32_24 : Nat :=
  sevenBlock! data 820 9 3 2 24 8 v32_32

private theorem p32_24 :
    Dense.pack ((data.drop 24).take 8) 820 9 3 2 v32_32 = v32_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_24 : Dense.pack (data.drop 24) 820 9 3 2 0 = v32_24 :=
  Dense.suffix (start := 24) (count := 8) q32_32 p32_24

private noncomputable def v32_16 : Nat :=
  sevenBlock! data 820 9 3 2 16 8 v32_24

private theorem p32_16 :
    Dense.pack ((data.drop 16).take 8) 820 9 3 2 v32_24 = v32_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_16 : Dense.pack (data.drop 16) 820 9 3 2 0 = v32_16 :=
  Dense.suffix (start := 16) (count := 8) q32_24 p32_16

private noncomputable def v32_8 : Nat :=
  sevenBlock! data 820 9 3 2 8 8 v32_16

private theorem p32_8 :
    Dense.pack ((data.drop 8).take 8) 820 9 3 2 v32_16 = v32_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q32_8 : Dense.pack (data.drop 8) 820 9 3 2 0 = v32_8 :=
  Dense.suffix (start := 8) (count := 8) q32_16 p32_8

private theorem p32_0 : Dense.pack (data.take 8) 820 9 3 2 v32_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed32 : Dense.widePack data 820 9 3 2 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q32_8 p32_0

private noncomputable def v33_56 : Nat :=
  sevenBlock! data 820 11 3 3 56 6 0

private theorem q33_56 : Dense.pack (data.drop 56) 820 11 3 3 0 = v33_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v33_48 : Nat :=
  sevenBlock! data 820 11 3 3 48 8 v33_56

private theorem p33_48 :
    Dense.pack ((data.drop 48).take 8) 820 11 3 3 v33_56 = v33_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_48 : Dense.pack (data.drop 48) 820 11 3 3 0 = v33_48 :=
  Dense.suffix (start := 48) (count := 8) q33_56 p33_48

private noncomputable def v33_40 : Nat :=
  sevenBlock! data 820 11 3 3 40 8 v33_48

private theorem p33_40 :
    Dense.pack ((data.drop 40).take 8) 820 11 3 3 v33_48 = v33_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_40 : Dense.pack (data.drop 40) 820 11 3 3 0 = v33_40 :=
  Dense.suffix (start := 40) (count := 8) q33_48 p33_40

private noncomputable def v33_32 : Nat :=
  sevenBlock! data 820 11 3 3 32 8 v33_40

private theorem p33_32 :
    Dense.pack ((data.drop 32).take 8) 820 11 3 3 v33_40 = v33_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_32 : Dense.pack (data.drop 32) 820 11 3 3 0 = v33_32 :=
  Dense.suffix (start := 32) (count := 8) q33_40 p33_32

private noncomputable def v33_24 : Nat :=
  sevenBlock! data 820 11 3 3 24 8 v33_32

private theorem p33_24 :
    Dense.pack ((data.drop 24).take 8) 820 11 3 3 v33_32 = v33_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_24 : Dense.pack (data.drop 24) 820 11 3 3 0 = v33_24 :=
  Dense.suffix (start := 24) (count := 8) q33_32 p33_24

private noncomputable def v33_16 : Nat :=
  sevenBlock! data 820 11 3 3 16 8 v33_24

private theorem p33_16 :
    Dense.pack ((data.drop 16).take 8) 820 11 3 3 v33_24 = v33_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_16 : Dense.pack (data.drop 16) 820 11 3 3 0 = v33_16 :=
  Dense.suffix (start := 16) (count := 8) q33_24 p33_16

private noncomputable def v33_8 : Nat :=
  sevenBlock! data 820 11 3 3 8 8 v33_16

private theorem p33_8 :
    Dense.pack ((data.drop 8).take 8) 820 11 3 3 v33_16 = v33_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q33_8 : Dense.pack (data.drop 8) 820 11 3 3 0 = v33_8 :=
  Dense.suffix (start := 8) (count := 8) q33_16 p33_8

private theorem p33_0 : Dense.pack (data.take 8) 820 11 3 3 v33_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed33 : Dense.widePack data 820 11 3 3 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q33_8 p33_0

private noncomputable def v34_56 : Nat :=
  sevenBlock! data 820 16 3 4 56 6 0

private theorem q34_56 : Dense.pack (data.drop 56) 820 16 3 4 0 = v34_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v34_48 : Nat :=
  sevenBlock! data 820 16 3 4 48 8 v34_56

private theorem p34_48 :
    Dense.pack ((data.drop 48).take 8) 820 16 3 4 v34_56 = v34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_48 : Dense.pack (data.drop 48) 820 16 3 4 0 = v34_48 :=
  Dense.suffix (start := 48) (count := 8) q34_56 p34_48

private noncomputable def v34_40 : Nat :=
  sevenBlock! data 820 16 3 4 40 8 v34_48

private theorem p34_40 :
    Dense.pack ((data.drop 40).take 8) 820 16 3 4 v34_48 = v34_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_40 : Dense.pack (data.drop 40) 820 16 3 4 0 = v34_40 :=
  Dense.suffix (start := 40) (count := 8) q34_48 p34_40

private noncomputable def v34_32 : Nat :=
  sevenBlock! data 820 16 3 4 32 8 v34_40

private theorem p34_32 :
    Dense.pack ((data.drop 32).take 8) 820 16 3 4 v34_40 = v34_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_32 : Dense.pack (data.drop 32) 820 16 3 4 0 = v34_32 :=
  Dense.suffix (start := 32) (count := 8) q34_40 p34_32

private noncomputable def v34_24 : Nat :=
  sevenBlock! data 820 16 3 4 24 8 v34_32

private theorem p34_24 :
    Dense.pack ((data.drop 24).take 8) 820 16 3 4 v34_32 = v34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_24 : Dense.pack (data.drop 24) 820 16 3 4 0 = v34_24 :=
  Dense.suffix (start := 24) (count := 8) q34_32 p34_24

private noncomputable def v34_16 : Nat :=
  sevenBlock! data 820 16 3 4 16 8 v34_24

private theorem p34_16 :
    Dense.pack ((data.drop 16).take 8) 820 16 3 4 v34_24 = v34_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_16 : Dense.pack (data.drop 16) 820 16 3 4 0 = v34_16 :=
  Dense.suffix (start := 16) (count := 8) q34_24 p34_16

private noncomputable def v34_8 : Nat :=
  sevenBlock! data 820 16 3 4 8 8 v34_16

private theorem p34_8 :
    Dense.pack ((data.drop 8).take 8) 820 16 3 4 v34_16 = v34_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q34_8 : Dense.pack (data.drop 8) 820 16 3 4 0 = v34_8 :=
  Dense.suffix (start := 8) (count := 8) q34_16 p34_8

private theorem p34_0 : Dense.pack (data.take 8) 820 16 3 4 v34_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed34 : Dense.widePack data 820 16 3 4 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q34_8 p34_0

end Erdos699.Peaks.Eight.Product0102.Poly
