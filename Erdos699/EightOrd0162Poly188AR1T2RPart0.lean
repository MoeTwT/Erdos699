module

public import Erdos699.EightOrd0162Poly188AR1T2REdges

/-!
# Rows 0 through 62 for form A, table R, point (1, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR12_60 : Nat :=
  fastBlock! R 11946 47 1 2 60 3 vR12_63

private theorem pR12_60 :
    Nodes.pack ((R.drop 60).take 3) 11946 47 1 2 vR12_63 = vR12_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_60 (next : Nodes.pack (R.drop 63) 11946 47 1 2 0 = vR12_63) : Nodes.pack (R.drop 60) 11946 47 1 2 0 = vR12_60 :=
  Nodes.suffix (start := 60) (count := 3) next pR12_60

private noncomputable def vR12_56 : Nat :=
  fastBlock! R 11946 47 1 2 56 4 vR12_60

private theorem pR12_56 :
    Nodes.pack ((R.drop 56).take 4) 11946 47 1 2 vR12_60 = vR12_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_56 (next : Nodes.pack (R.drop 63) 11946 47 1 2 0 = vR12_63) : Nodes.pack (R.drop 56) 11946 47 1 2 0 = vR12_56 :=
  Nodes.suffix (start := 56) (count := 4) (qR12_60 next) pR12_56

private noncomputable def vR12_52 : Nat :=
  fastBlock! R 11946 47 1 2 52 4 vR12_56

private theorem pR12_52 :
    Nodes.pack ((R.drop 52).take 4) 11946 47 1 2 vR12_56 = vR12_52 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_52 (next : Nodes.pack (R.drop 63) 11946 47 1 2 0 = vR12_63) : Nodes.pack (R.drop 52) 11946 47 1 2 0 = vR12_52 :=
  Nodes.suffix (start := 52) (count := 4) (qR12_56 next) pR12_52

private noncomputable def vR12_48 : Nat :=
  fastBlock! R 11946 47 1 2 48 4 vR12_52

private theorem pR12_48 :
    Nodes.pack ((R.drop 48).take 4) 11946 47 1 2 vR12_52 = vR12_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_48 (next : Nodes.pack (R.drop 63) 11946 47 1 2 0 = vR12_63) : Nodes.pack (R.drop 48) 11946 47 1 2 0 = vR12_48 :=
  Nodes.suffix (start := 48) (count := 4) (qR12_52 next) pR12_48

private noncomputable def vR12_44 : Nat :=
  fastBlock! R 11946 47 1 2 44 4 vR12_48

private theorem pR12_44 :
    Nodes.pack ((R.drop 44).take 4) 11946 47 1 2 vR12_48 = vR12_44 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_44 (next : Nodes.pack (R.drop 63) 11946 47 1 2 0 = vR12_63) : Nodes.pack (R.drop 44) 11946 47 1 2 0 = vR12_44 :=
  Nodes.suffix (start := 44) (count := 4) (qR12_48 next) pR12_44

private noncomputable def vR12_40 : Nat :=
  fastBlock! R 11946 47 1 2 40 4 vR12_44

private theorem pR12_40 :
    Nodes.pack ((R.drop 40).take 4) 11946 47 1 2 vR12_44 = vR12_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_40 (next : Nodes.pack (R.drop 63) 11946 47 1 2 0 = vR12_63) : Nodes.pack (R.drop 40) 11946 47 1 2 0 = vR12_40 :=
  Nodes.suffix (start := 40) (count := 4) (qR12_44 next) pR12_40

private noncomputable def vR12_36 : Nat :=
  fastBlock! R 11946 47 1 2 36 4 vR12_40

private theorem pR12_36 :
    Nodes.pack ((R.drop 36).take 4) 11946 47 1 2 vR12_40 = vR12_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_36 (next : Nodes.pack (R.drop 63) 11946 47 1 2 0 = vR12_63) : Nodes.pack (R.drop 36) 11946 47 1 2 0 = vR12_36 :=
  Nodes.suffix (start := 36) (count := 4) (qR12_40 next) pR12_36

private noncomputable def vR12_32 : Nat :=
  fastBlock! R 11946 47 1 2 32 4 vR12_36

private theorem pR12_32 :
    Nodes.pack ((R.drop 32).take 4) 11946 47 1 2 vR12_36 = vR12_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_32 (next : Nodes.pack (R.drop 63) 11946 47 1 2 0 = vR12_63) : Nodes.pack (R.drop 32) 11946 47 1 2 0 = vR12_32 :=
  Nodes.suffix (start := 32) (count := 4) (qR12_36 next) pR12_32

private noncomputable def vR12_28 : Nat :=
  fastBlock! R 11946 47 1 2 28 4 vR12_32

private theorem pR12_28 :
    Nodes.pack ((R.drop 28).take 4) 11946 47 1 2 vR12_32 = vR12_28 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_28 (next : Nodes.pack (R.drop 63) 11946 47 1 2 0 = vR12_63) : Nodes.pack (R.drop 28) 11946 47 1 2 0 = vR12_28 :=
  Nodes.suffix (start := 28) (count := 4) (qR12_32 next) pR12_28

private noncomputable def vR12_24 : Nat :=
  fastBlock! R 11946 47 1 2 24 4 vR12_28

private theorem pR12_24 :
    Nodes.pack ((R.drop 24).take 4) 11946 47 1 2 vR12_28 = vR12_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_24 (next : Nodes.pack (R.drop 63) 11946 47 1 2 0 = vR12_63) : Nodes.pack (R.drop 24) 11946 47 1 2 0 = vR12_24 :=
  Nodes.suffix (start := 24) (count := 4) (qR12_28 next) pR12_24

private noncomputable def vR12_20 : Nat :=
  fastBlock! R 11946 47 1 2 20 4 vR12_24

private theorem pR12_20 :
    Nodes.pack ((R.drop 20).take 4) 11946 47 1 2 vR12_24 = vR12_20 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_20 (next : Nodes.pack (R.drop 63) 11946 47 1 2 0 = vR12_63) : Nodes.pack (R.drop 20) 11946 47 1 2 0 = vR12_20 :=
  Nodes.suffix (start := 20) (count := 4) (qR12_24 next) pR12_20

private noncomputable def vR12_16 : Nat :=
  fastBlock! R 11946 47 1 2 16 4 vR12_20

private theorem pR12_16 :
    Nodes.pack ((R.drop 16).take 4) 11946 47 1 2 vR12_20 = vR12_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_16 (next : Nodes.pack (R.drop 63) 11946 47 1 2 0 = vR12_63) : Nodes.pack (R.drop 16) 11946 47 1 2 0 = vR12_16 :=
  Nodes.suffix (start := 16) (count := 4) (qR12_20 next) pR12_16

private noncomputable def vR12_12 : Nat :=
  fastBlock! R 11946 47 1 2 12 4 vR12_16

private theorem pR12_12 :
    Nodes.pack ((R.drop 12).take 4) 11946 47 1 2 vR12_16 = vR12_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_12 (next : Nodes.pack (R.drop 63) 11946 47 1 2 0 = vR12_63) : Nodes.pack (R.drop 12) 11946 47 1 2 0 = vR12_12 :=
  Nodes.suffix (start := 12) (count := 4) (qR12_16 next) pR12_12

private noncomputable def vR12_8 : Nat :=
  fastBlock! R 11946 47 1 2 8 4 vR12_12

private theorem pR12_8 :
    Nodes.pack ((R.drop 8).take 4) 11946 47 1 2 vR12_12 = vR12_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_8 (next : Nodes.pack (R.drop 63) 11946 47 1 2 0 = vR12_63) : Nodes.pack (R.drop 8) 11946 47 1 2 0 = vR12_8 :=
  Nodes.suffix (start := 8) (count := 4) (qR12_12 next) pR12_8

private noncomputable def vR12_4 : Nat :=
  fastBlock! R 11946 47 1 2 4 4 vR12_8

private theorem pR12_4 :
    Nodes.pack ((R.drop 4).take 4) 11946 47 1 2 vR12_8 = vR12_4 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_4 (next : Nodes.pack (R.drop 63) 11946 47 1 2 0 = vR12_63) : Nodes.pack (R.drop 4) 11946 47 1 2 0 = vR12_4 :=
  Nodes.suffix (start := 4) (count := 4) (qR12_8 next) pR12_4

private theorem pR12_0 :
    Nodes.pack (R.take 4) 11946 47 1 2 vR12_4 = vR12_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR12_0 (next : Nodes.pack (R.drop 63) 11946 47 1 2 0 = vR12_63) : Nodes.pack R 11946 47 1 2 0 = vR12_0 :=
  Nodes.first (count := 4) (qR12_4 next) pR12_0

end Erdos699.Peaks.Eight.Ord0162.P188
