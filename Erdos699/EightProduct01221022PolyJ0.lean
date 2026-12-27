module

public import Erdos699.EightProduct01221022PolyData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Taylor conditions at first coordinate 0
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product01221022.Poly
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

private noncomputable def v00_56 : Nat :=
  sevenBlock! data 642 5 0 0 56 6 0

private theorem q00_56 : Dense.pack (data.drop 56) 642 5 0 0 0 = v00_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v00_48 : Nat :=
  sevenBlock! data 642 5 0 0 48 8 v00_56

private theorem p00_48 :
    Dense.pack ((data.drop 48).take 8) 642 5 0 0 v00_56 = v00_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_48 : Dense.pack (data.drop 48) 642 5 0 0 0 = v00_48 :=
  Dense.suffix (start := 48) (count := 8) q00_56 p00_48

private noncomputable def v00_40 : Nat :=
  sevenBlock! data 642 5 0 0 40 8 v00_48

private theorem p00_40 :
    Dense.pack ((data.drop 40).take 8) 642 5 0 0 v00_48 = v00_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_40 : Dense.pack (data.drop 40) 642 5 0 0 0 = v00_40 :=
  Dense.suffix (start := 40) (count := 8) q00_48 p00_40

private noncomputable def v00_32 : Nat :=
  sevenBlock! data 642 5 0 0 32 8 v00_40

private theorem p00_32 :
    Dense.pack ((data.drop 32).take 8) 642 5 0 0 v00_40 = v00_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_32 : Dense.pack (data.drop 32) 642 5 0 0 0 = v00_32 :=
  Dense.suffix (start := 32) (count := 8) q00_40 p00_32

private noncomputable def v00_24 : Nat :=
  sevenBlock! data 642 5 0 0 24 8 v00_32

private theorem p00_24 :
    Dense.pack ((data.drop 24).take 8) 642 5 0 0 v00_32 = v00_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_24 : Dense.pack (data.drop 24) 642 5 0 0 0 = v00_24 :=
  Dense.suffix (start := 24) (count := 8) q00_32 p00_24

private noncomputable def v00_16 : Nat :=
  sevenBlock! data 642 5 0 0 16 8 v00_24

private theorem p00_16 :
    Dense.pack ((data.drop 16).take 8) 642 5 0 0 v00_24 = v00_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_16 : Dense.pack (data.drop 16) 642 5 0 0 0 = v00_16 :=
  Dense.suffix (start := 16) (count := 8) q00_24 p00_16

private noncomputable def v00_8 : Nat :=
  sevenBlock! data 642 5 0 0 8 8 v00_16

private theorem p00_8 :
    Dense.pack ((data.drop 8).take 8) 642 5 0 0 v00_16 = v00_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q00_8 : Dense.pack (data.drop 8) 642 5 0 0 0 = v00_8 :=
  Dense.suffix (start := 8) (count := 8) q00_16 p00_8

private theorem p00_0 : Dense.pack (data.take 8) 642 5 0 0 v00_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed00 : Dense.widePack data 642 5 0 0 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q00_8 p00_0

private noncomputable def v01_56 : Nat :=
  sevenBlock! data 642 9 0 1 56 6 0

private theorem q01_56 : Dense.pack (data.drop 56) 642 9 0 1 0 = v01_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v01_48 : Nat :=
  sevenBlock! data 642 9 0 1 48 8 v01_56

private theorem p01_48 :
    Dense.pack ((data.drop 48).take 8) 642 9 0 1 v01_56 = v01_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_48 : Dense.pack (data.drop 48) 642 9 0 1 0 = v01_48 :=
  Dense.suffix (start := 48) (count := 8) q01_56 p01_48

private noncomputable def v01_40 : Nat :=
  sevenBlock! data 642 9 0 1 40 8 v01_48

private theorem p01_40 :
    Dense.pack ((data.drop 40).take 8) 642 9 0 1 v01_48 = v01_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_40 : Dense.pack (data.drop 40) 642 9 0 1 0 = v01_40 :=
  Dense.suffix (start := 40) (count := 8) q01_48 p01_40

private noncomputable def v01_32 : Nat :=
  sevenBlock! data 642 9 0 1 32 8 v01_40

private theorem p01_32 :
    Dense.pack ((data.drop 32).take 8) 642 9 0 1 v01_40 = v01_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_32 : Dense.pack (data.drop 32) 642 9 0 1 0 = v01_32 :=
  Dense.suffix (start := 32) (count := 8) q01_40 p01_32

private noncomputable def v01_24 : Nat :=
  sevenBlock! data 642 9 0 1 24 8 v01_32

private theorem p01_24 :
    Dense.pack ((data.drop 24).take 8) 642 9 0 1 v01_32 = v01_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_24 : Dense.pack (data.drop 24) 642 9 0 1 0 = v01_24 :=
  Dense.suffix (start := 24) (count := 8) q01_32 p01_24

private noncomputable def v01_16 : Nat :=
  sevenBlock! data 642 9 0 1 16 8 v01_24

private theorem p01_16 :
    Dense.pack ((data.drop 16).take 8) 642 9 0 1 v01_24 = v01_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_16 : Dense.pack (data.drop 16) 642 9 0 1 0 = v01_16 :=
  Dense.suffix (start := 16) (count := 8) q01_24 p01_16

private noncomputable def v01_8 : Nat :=
  sevenBlock! data 642 9 0 1 8 8 v01_16

private theorem p01_8 :
    Dense.pack ((data.drop 8).take 8) 642 9 0 1 v01_16 = v01_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q01_8 : Dense.pack (data.drop 8) 642 9 0 1 0 = v01_8 :=
  Dense.suffix (start := 8) (count := 8) q01_16 p01_8

private theorem p01_0 : Dense.pack (data.take 8) 642 9 0 1 v01_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed01 : Dense.widePack data 642 9 0 1 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q01_8 p01_0

private noncomputable def v03_56 : Nat :=
  sevenBlock! data 642 16 0 3 56 6 0

private theorem q03_56 : Dense.pack (data.drop 56) 642 16 0 3 0 = v03_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v03_48 : Nat :=
  sevenBlock! data 642 16 0 3 48 8 v03_56

private theorem p03_48 :
    Dense.pack ((data.drop 48).take 8) 642 16 0 3 v03_56 = v03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_48 : Dense.pack (data.drop 48) 642 16 0 3 0 = v03_48 :=
  Dense.suffix (start := 48) (count := 8) q03_56 p03_48

private noncomputable def v03_40 : Nat :=
  sevenBlock! data 642 16 0 3 40 8 v03_48

private theorem p03_40 :
    Dense.pack ((data.drop 40).take 8) 642 16 0 3 v03_48 = v03_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_40 : Dense.pack (data.drop 40) 642 16 0 3 0 = v03_40 :=
  Dense.suffix (start := 40) (count := 8) q03_48 p03_40

private noncomputable def v03_32 : Nat :=
  sevenBlock! data 642 16 0 3 32 8 v03_40

private theorem p03_32 :
    Dense.pack ((data.drop 32).take 8) 642 16 0 3 v03_40 = v03_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_32 : Dense.pack (data.drop 32) 642 16 0 3 0 = v03_32 :=
  Dense.suffix (start := 32) (count := 8) q03_40 p03_32

private noncomputable def v03_24 : Nat :=
  sevenBlock! data 642 16 0 3 24 8 v03_32

private theorem p03_24 :
    Dense.pack ((data.drop 24).take 8) 642 16 0 3 v03_32 = v03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_24 : Dense.pack (data.drop 24) 642 16 0 3 0 = v03_24 :=
  Dense.suffix (start := 24) (count := 8) q03_32 p03_24

private noncomputable def v03_16 : Nat :=
  sevenBlock! data 642 16 0 3 16 8 v03_24

private theorem p03_16 :
    Dense.pack ((data.drop 16).take 8) 642 16 0 3 v03_24 = v03_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_16 : Dense.pack (data.drop 16) 642 16 0 3 0 = v03_16 :=
  Dense.suffix (start := 16) (count := 8) q03_24 p03_16

private noncomputable def v03_8 : Nat :=
  sevenBlock! data 642 16 0 3 8 8 v03_16

private theorem p03_8 :
    Dense.pack ((data.drop 8).take 8) 642 16 0 3 v03_16 = v03_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q03_8 : Dense.pack (data.drop 8) 642 16 0 3 0 = v03_8 :=
  Dense.suffix (start := 8) (count := 8) q03_16 p03_8

private theorem p03_0 : Dense.pack (data.take 8) 642 16 0 3 v03_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed03 : Dense.widePack data 642 16 0 3 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q03_8 p03_0

private noncomputable def v04_56 : Nat :=
  sevenBlock! data 642 15 0 4 56 6 0

private theorem q04_56 : Dense.pack (data.drop 56) 642 15 0 4 0 = v04_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v04_48 : Nat :=
  sevenBlock! data 642 15 0 4 48 8 v04_56

private theorem p04_48 :
    Dense.pack ((data.drop 48).take 8) 642 15 0 4 v04_56 = v04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_48 : Dense.pack (data.drop 48) 642 15 0 4 0 = v04_48 :=
  Dense.suffix (start := 48) (count := 8) q04_56 p04_48

private noncomputable def v04_40 : Nat :=
  sevenBlock! data 642 15 0 4 40 8 v04_48

private theorem p04_40 :
    Dense.pack ((data.drop 40).take 8) 642 15 0 4 v04_48 = v04_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_40 : Dense.pack (data.drop 40) 642 15 0 4 0 = v04_40 :=
  Dense.suffix (start := 40) (count := 8) q04_48 p04_40

private noncomputable def v04_32 : Nat :=
  sevenBlock! data 642 15 0 4 32 8 v04_40

private theorem p04_32 :
    Dense.pack ((data.drop 32).take 8) 642 15 0 4 v04_40 = v04_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_32 : Dense.pack (data.drop 32) 642 15 0 4 0 = v04_32 :=
  Dense.suffix (start := 32) (count := 8) q04_40 p04_32

private noncomputable def v04_24 : Nat :=
  sevenBlock! data 642 15 0 4 24 8 v04_32

private theorem p04_24 :
    Dense.pack ((data.drop 24).take 8) 642 15 0 4 v04_32 = v04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_24 : Dense.pack (data.drop 24) 642 15 0 4 0 = v04_24 :=
  Dense.suffix (start := 24) (count := 8) q04_32 p04_24

private noncomputable def v04_16 : Nat :=
  sevenBlock! data 642 15 0 4 16 8 v04_24

private theorem p04_16 :
    Dense.pack ((data.drop 16).take 8) 642 15 0 4 v04_24 = v04_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_16 : Dense.pack (data.drop 16) 642 15 0 4 0 = v04_16 :=
  Dense.suffix (start := 16) (count := 8) q04_24 p04_16

private noncomputable def v04_8 : Nat :=
  sevenBlock! data 642 15 0 4 8 8 v04_16

private theorem p04_8 :
    Dense.pack ((data.drop 8).take 8) 642 15 0 4 v04_16 = v04_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q04_8 : Dense.pack (data.drop 8) 642 15 0 4 0 = v04_8 :=
  Dense.suffix (start := 8) (count := 8) q04_16 p04_8

private theorem p04_0 : Dense.pack (data.take 8) 642 15 0 4 v04_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed04 : Dense.widePack data 642 15 0 4 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q04_8 p04_0

private noncomputable def v05_56 : Nat :=
  sevenBlock! data 642 8 0 5 56 6 0

private theorem q05_56 : Dense.pack (data.drop 56) 642 8 0 5 0 = v05_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v05_48 : Nat :=
  sevenBlock! data 642 8 0 5 48 8 v05_56

private theorem p05_48 :
    Dense.pack ((data.drop 48).take 8) 642 8 0 5 v05_56 = v05_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_48 : Dense.pack (data.drop 48) 642 8 0 5 0 = v05_48 :=
  Dense.suffix (start := 48) (count := 8) q05_56 p05_48

private noncomputable def v05_40 : Nat :=
  sevenBlock! data 642 8 0 5 40 8 v05_48

private theorem p05_40 :
    Dense.pack ((data.drop 40).take 8) 642 8 0 5 v05_48 = v05_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_40 : Dense.pack (data.drop 40) 642 8 0 5 0 = v05_40 :=
  Dense.suffix (start := 40) (count := 8) q05_48 p05_40

private noncomputable def v05_32 : Nat :=
  sevenBlock! data 642 8 0 5 32 8 v05_40

private theorem p05_32 :
    Dense.pack ((data.drop 32).take 8) 642 8 0 5 v05_40 = v05_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_32 : Dense.pack (data.drop 32) 642 8 0 5 0 = v05_32 :=
  Dense.suffix (start := 32) (count := 8) q05_40 p05_32

private noncomputable def v05_24 : Nat :=
  sevenBlock! data 642 8 0 5 24 8 v05_32

private theorem p05_24 :
    Dense.pack ((data.drop 24).take 8) 642 8 0 5 v05_32 = v05_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_24 : Dense.pack (data.drop 24) 642 8 0 5 0 = v05_24 :=
  Dense.suffix (start := 24) (count := 8) q05_32 p05_24

private noncomputable def v05_16 : Nat :=
  sevenBlock! data 642 8 0 5 16 8 v05_24

private theorem p05_16 :
    Dense.pack ((data.drop 16).take 8) 642 8 0 5 v05_24 = v05_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_16 : Dense.pack (data.drop 16) 642 8 0 5 0 = v05_16 :=
  Dense.suffix (start := 16) (count := 8) q05_24 p05_16

private noncomputable def v05_8 : Nat :=
  sevenBlock! data 642 8 0 5 8 8 v05_16

private theorem p05_8 :
    Dense.pack ((data.drop 8).take 8) 642 8 0 5 v05_16 = v05_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q05_8 : Dense.pack (data.drop 8) 642 8 0 5 0 = v05_8 :=
  Dense.suffix (start := 8) (count := 8) q05_16 p05_8

private theorem p05_0 : Dense.pack (data.take 8) 642 8 0 5 v05_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed05 : Dense.widePack data 642 8 0 5 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q05_8 p05_0

private noncomputable def v06_56 : Nat :=
  sevenBlock! data 642 3 0 6 56 6 0

private theorem q06_56 : Dense.pack (data.drop 56) 642 3 0 6 0 = v06_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v06_48 : Nat :=
  sevenBlock! data 642 3 0 6 48 8 v06_56

private theorem p06_48 :
    Dense.pack ((data.drop 48).take 8) 642 3 0 6 v06_56 = v06_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_48 : Dense.pack (data.drop 48) 642 3 0 6 0 = v06_48 :=
  Dense.suffix (start := 48) (count := 8) q06_56 p06_48

private noncomputable def v06_40 : Nat :=
  sevenBlock! data 642 3 0 6 40 8 v06_48

private theorem p06_40 :
    Dense.pack ((data.drop 40).take 8) 642 3 0 6 v06_48 = v06_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_40 : Dense.pack (data.drop 40) 642 3 0 6 0 = v06_40 :=
  Dense.suffix (start := 40) (count := 8) q06_48 p06_40

private noncomputable def v06_32 : Nat :=
  sevenBlock! data 642 3 0 6 32 8 v06_40

private theorem p06_32 :
    Dense.pack ((data.drop 32).take 8) 642 3 0 6 v06_40 = v06_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_32 : Dense.pack (data.drop 32) 642 3 0 6 0 = v06_32 :=
  Dense.suffix (start := 32) (count := 8) q06_40 p06_32

private noncomputable def v06_24 : Nat :=
  sevenBlock! data 642 3 0 6 24 8 v06_32

private theorem p06_24 :
    Dense.pack ((data.drop 24).take 8) 642 3 0 6 v06_32 = v06_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_24 : Dense.pack (data.drop 24) 642 3 0 6 0 = v06_24 :=
  Dense.suffix (start := 24) (count := 8) q06_32 p06_24

private noncomputable def v06_16 : Nat :=
  sevenBlock! data 642 3 0 6 16 8 v06_24

private theorem p06_16 :
    Dense.pack ((data.drop 16).take 8) 642 3 0 6 v06_24 = v06_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_16 : Dense.pack (data.drop 16) 642 3 0 6 0 = v06_16 :=
  Dense.suffix (start := 16) (count := 8) q06_24 p06_16

private noncomputable def v06_8 : Nat :=
  sevenBlock! data 642 3 0 6 8 8 v06_16

private theorem p06_8 :
    Dense.pack ((data.drop 8).take 8) 642 3 0 6 v06_16 = v06_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q06_8 : Dense.pack (data.drop 8) 642 3 0 6 0 = v06_8 :=
  Dense.suffix (start := 8) (count := 8) q06_16 p06_8

private theorem p06_0 : Dense.pack (data.take 8) 642 3 0 6 v06_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed06 : Dense.widePack data 642 3 0 6 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q06_8 p06_0

private noncomputable def v07_56 : Nat :=
  sevenBlock! data 642 1 0 7 56 6 0

private theorem q07_56 : Dense.pack (data.drop 56) 642 1 0 7 0 = v07_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def v07_48 : Nat :=
  sevenBlock! data 642 1 0 7 48 8 v07_56

private theorem p07_48 :
    Dense.pack ((data.drop 48).take 8) 642 1 0 7 v07_56 = v07_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_48 : Dense.pack (data.drop 48) 642 1 0 7 0 = v07_48 :=
  Dense.suffix (start := 48) (count := 8) q07_56 p07_48

private noncomputable def v07_40 : Nat :=
  sevenBlock! data 642 1 0 7 40 8 v07_48

private theorem p07_40 :
    Dense.pack ((data.drop 40).take 8) 642 1 0 7 v07_48 = v07_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_40 : Dense.pack (data.drop 40) 642 1 0 7 0 = v07_40 :=
  Dense.suffix (start := 40) (count := 8) q07_48 p07_40

private noncomputable def v07_32 : Nat :=
  sevenBlock! data 642 1 0 7 32 8 v07_40

private theorem p07_32 :
    Dense.pack ((data.drop 32).take 8) 642 1 0 7 v07_40 = v07_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_32 : Dense.pack (data.drop 32) 642 1 0 7 0 = v07_32 :=
  Dense.suffix (start := 32) (count := 8) q07_40 p07_32

private noncomputable def v07_24 : Nat :=
  sevenBlock! data 642 1 0 7 24 8 v07_32

private theorem p07_24 :
    Dense.pack ((data.drop 24).take 8) 642 1 0 7 v07_32 = v07_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_24 : Dense.pack (data.drop 24) 642 1 0 7 0 = v07_24 :=
  Dense.suffix (start := 24) (count := 8) q07_32 p07_24

private noncomputable def v07_16 : Nat :=
  sevenBlock! data 642 1 0 7 16 8 v07_24

private theorem p07_16 :
    Dense.pack ((data.drop 16).take 8) 642 1 0 7 v07_24 = v07_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_16 : Dense.pack (data.drop 16) 642 1 0 7 0 = v07_16 :=
  Dense.suffix (start := 16) (count := 8) q07_24 p07_16

private noncomputable def v07_8 : Nat :=
  sevenBlock! data 642 1 0 7 8 8 v07_16

private theorem p07_8 :
    Dense.pack ((data.drop 8).take 8) 642 1 0 7 v07_16 = v07_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem q07_8 : Dense.pack (data.drop 8) 642 1 0 7 0 = v07_8 :=
  Dense.suffix (start := 8) (count := 8) q07_16 p07_8

private theorem p07_0 : Dense.pack (data.take 8) 642 1 0 7 v07_8 = 0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

theorem packed07 : Dense.widePack data 642 1 0 7 0 = 0 := by
  rw [Dense.widePack_eq]
  exact Dense.first (count := 8) q07_8 p07_0

end Erdos699.Peaks.Eight.Product01221022.Poly
