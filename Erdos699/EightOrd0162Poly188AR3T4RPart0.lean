module

public import Erdos699.EightOrd0162Poly188AR3T4REdges

/-!
# Rows 0 through 62 for form A, table R, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR34_60 : Nat :=
  fastBlock! R 11946 54 3 4 60 3 vR34_63

private theorem pR34_60 :
    Nodes.pack ((R.drop 60).take 3) 11946 54 3 4 vR34_63 = vR34_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_60 (next : Nodes.pack (R.drop 63) 11946 54 3 4 0 = vR34_63) : Nodes.pack (R.drop 60) 11946 54 3 4 0 = vR34_60 :=
  Nodes.suffix (start := 60) (count := 3) next pR34_60

private noncomputable def vR34_56 : Nat :=
  fastBlock! R 11946 54 3 4 56 4 vR34_60

private theorem pR34_56 :
    Nodes.pack ((R.drop 56).take 4) 11946 54 3 4 vR34_60 = vR34_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_56 (next : Nodes.pack (R.drop 63) 11946 54 3 4 0 = vR34_63) : Nodes.pack (R.drop 56) 11946 54 3 4 0 = vR34_56 :=
  Nodes.suffix (start := 56) (count := 4) (qR34_60 next) pR34_56

private noncomputable def vR34_52 : Nat :=
  fastBlock! R 11946 54 3 4 52 4 vR34_56

private theorem pR34_52 :
    Nodes.pack ((R.drop 52).take 4) 11946 54 3 4 vR34_56 = vR34_52 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_52 (next : Nodes.pack (R.drop 63) 11946 54 3 4 0 = vR34_63) : Nodes.pack (R.drop 52) 11946 54 3 4 0 = vR34_52 :=
  Nodes.suffix (start := 52) (count := 4) (qR34_56 next) pR34_52

private noncomputable def vR34_48 : Nat :=
  fastBlock! R 11946 54 3 4 48 4 vR34_52

private theorem pR34_48 :
    Nodes.pack ((R.drop 48).take 4) 11946 54 3 4 vR34_52 = vR34_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_48 (next : Nodes.pack (R.drop 63) 11946 54 3 4 0 = vR34_63) : Nodes.pack (R.drop 48) 11946 54 3 4 0 = vR34_48 :=
  Nodes.suffix (start := 48) (count := 4) (qR34_52 next) pR34_48

private noncomputable def vR34_44 : Nat :=
  fastBlock! R 11946 54 3 4 44 4 vR34_48

private theorem pR34_44 :
    Nodes.pack ((R.drop 44).take 4) 11946 54 3 4 vR34_48 = vR34_44 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_44 (next : Nodes.pack (R.drop 63) 11946 54 3 4 0 = vR34_63) : Nodes.pack (R.drop 44) 11946 54 3 4 0 = vR34_44 :=
  Nodes.suffix (start := 44) (count := 4) (qR34_48 next) pR34_44

private noncomputable def vR34_40 : Nat :=
  fastBlock! R 11946 54 3 4 40 4 vR34_44

private theorem pR34_40 :
    Nodes.pack ((R.drop 40).take 4) 11946 54 3 4 vR34_44 = vR34_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_40 (next : Nodes.pack (R.drop 63) 11946 54 3 4 0 = vR34_63) : Nodes.pack (R.drop 40) 11946 54 3 4 0 = vR34_40 :=
  Nodes.suffix (start := 40) (count := 4) (qR34_44 next) pR34_40

private noncomputable def vR34_36 : Nat :=
  fastBlock! R 11946 54 3 4 36 4 vR34_40

private theorem pR34_36 :
    Nodes.pack ((R.drop 36).take 4) 11946 54 3 4 vR34_40 = vR34_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_36 (next : Nodes.pack (R.drop 63) 11946 54 3 4 0 = vR34_63) : Nodes.pack (R.drop 36) 11946 54 3 4 0 = vR34_36 :=
  Nodes.suffix (start := 36) (count := 4) (qR34_40 next) pR34_36

private noncomputable def vR34_32 : Nat :=
  fastBlock! R 11946 54 3 4 32 4 vR34_36

private theorem pR34_32 :
    Nodes.pack ((R.drop 32).take 4) 11946 54 3 4 vR34_36 = vR34_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_32 (next : Nodes.pack (R.drop 63) 11946 54 3 4 0 = vR34_63) : Nodes.pack (R.drop 32) 11946 54 3 4 0 = vR34_32 :=
  Nodes.suffix (start := 32) (count := 4) (qR34_36 next) pR34_32

private noncomputable def vR34_28 : Nat :=
  fastBlock! R 11946 54 3 4 28 4 vR34_32

private theorem pR34_28 :
    Nodes.pack ((R.drop 28).take 4) 11946 54 3 4 vR34_32 = vR34_28 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_28 (next : Nodes.pack (R.drop 63) 11946 54 3 4 0 = vR34_63) : Nodes.pack (R.drop 28) 11946 54 3 4 0 = vR34_28 :=
  Nodes.suffix (start := 28) (count := 4) (qR34_32 next) pR34_28

private noncomputable def vR34_24 : Nat :=
  fastBlock! R 11946 54 3 4 24 4 vR34_28

private theorem pR34_24 :
    Nodes.pack ((R.drop 24).take 4) 11946 54 3 4 vR34_28 = vR34_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_24 (next : Nodes.pack (R.drop 63) 11946 54 3 4 0 = vR34_63) : Nodes.pack (R.drop 24) 11946 54 3 4 0 = vR34_24 :=
  Nodes.suffix (start := 24) (count := 4) (qR34_28 next) pR34_24

private noncomputable def vR34_20 : Nat :=
  fastBlock! R 11946 54 3 4 20 4 vR34_24

private theorem pR34_20 :
    Nodes.pack ((R.drop 20).take 4) 11946 54 3 4 vR34_24 = vR34_20 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_20 (next : Nodes.pack (R.drop 63) 11946 54 3 4 0 = vR34_63) : Nodes.pack (R.drop 20) 11946 54 3 4 0 = vR34_20 :=
  Nodes.suffix (start := 20) (count := 4) (qR34_24 next) pR34_20

private noncomputable def vR34_16 : Nat :=
  fastBlock! R 11946 54 3 4 16 4 vR34_20

private theorem pR34_16 :
    Nodes.pack ((R.drop 16).take 4) 11946 54 3 4 vR34_20 = vR34_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_16 (next : Nodes.pack (R.drop 63) 11946 54 3 4 0 = vR34_63) : Nodes.pack (R.drop 16) 11946 54 3 4 0 = vR34_16 :=
  Nodes.suffix (start := 16) (count := 4) (qR34_20 next) pR34_16

private noncomputable def vR34_12 : Nat :=
  fastBlock! R 11946 54 3 4 12 4 vR34_16

private theorem pR34_12 :
    Nodes.pack ((R.drop 12).take 4) 11946 54 3 4 vR34_16 = vR34_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_12 (next : Nodes.pack (R.drop 63) 11946 54 3 4 0 = vR34_63) : Nodes.pack (R.drop 12) 11946 54 3 4 0 = vR34_12 :=
  Nodes.suffix (start := 12) (count := 4) (qR34_16 next) pR34_12

private noncomputable def vR34_8 : Nat :=
  fastBlock! R 11946 54 3 4 8 4 vR34_12

private theorem pR34_8 :
    Nodes.pack ((R.drop 8).take 4) 11946 54 3 4 vR34_12 = vR34_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_8 (next : Nodes.pack (R.drop 63) 11946 54 3 4 0 = vR34_63) : Nodes.pack (R.drop 8) 11946 54 3 4 0 = vR34_8 :=
  Nodes.suffix (start := 8) (count := 4) (qR34_12 next) pR34_8

private noncomputable def vR34_4 : Nat :=
  fastBlock! R 11946 54 3 4 4 4 vR34_8

private theorem pR34_4 :
    Nodes.pack ((R.drop 4).take 4) 11946 54 3 4 vR34_8 = vR34_4 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_4 (next : Nodes.pack (R.drop 63) 11946 54 3 4 0 = vR34_63) : Nodes.pack (R.drop 4) 11946 54 3 4 0 = vR34_4 :=
  Nodes.suffix (start := 4) (count := 4) (qR34_8 next) pR34_4

private theorem pR34_0 :
    Nodes.pack (R.take 4) 11946 54 3 4 vR34_4 = vR34_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR34_0 (next : Nodes.pack (R.drop 63) 11946 54 3 4 0 = vR34_63) : Nodes.pack R 11946 54 3 4 0 = vR34_0 :=
  Nodes.first (count := 4) (qR34_4 next) pR34_0

end Erdos699.Peaks.Eight.Ord0162.P188
