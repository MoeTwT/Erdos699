module

public import Erdos699.EightOrd0162Poly188AR0T3REdges

/-!
# Rows 0 through 62 for form A, table R, point (0, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR03_60 : Nat :=
  fastBlock! R 11946 47 0 3 60 3 vR03_63

private theorem pR03_60 :
    Nodes.pack ((R.drop 60).take 3) 11946 47 0 3 vR03_63 = vR03_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_60 (next : Nodes.pack (R.drop 63) 11946 47 0 3 0 = vR03_63) : Nodes.pack (R.drop 60) 11946 47 0 3 0 = vR03_60 :=
  Nodes.suffix (start := 60) (count := 3) next pR03_60

private noncomputable def vR03_56 : Nat :=
  fastBlock! R 11946 47 0 3 56 4 vR03_60

private theorem pR03_56 :
    Nodes.pack ((R.drop 56).take 4) 11946 47 0 3 vR03_60 = vR03_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_56 (next : Nodes.pack (R.drop 63) 11946 47 0 3 0 = vR03_63) : Nodes.pack (R.drop 56) 11946 47 0 3 0 = vR03_56 :=
  Nodes.suffix (start := 56) (count := 4) (qR03_60 next) pR03_56

private noncomputable def vR03_52 : Nat :=
  fastBlock! R 11946 47 0 3 52 4 vR03_56

private theorem pR03_52 :
    Nodes.pack ((R.drop 52).take 4) 11946 47 0 3 vR03_56 = vR03_52 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_52 (next : Nodes.pack (R.drop 63) 11946 47 0 3 0 = vR03_63) : Nodes.pack (R.drop 52) 11946 47 0 3 0 = vR03_52 :=
  Nodes.suffix (start := 52) (count := 4) (qR03_56 next) pR03_52

private noncomputable def vR03_48 : Nat :=
  fastBlock! R 11946 47 0 3 48 4 vR03_52

private theorem pR03_48 :
    Nodes.pack ((R.drop 48).take 4) 11946 47 0 3 vR03_52 = vR03_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_48 (next : Nodes.pack (R.drop 63) 11946 47 0 3 0 = vR03_63) : Nodes.pack (R.drop 48) 11946 47 0 3 0 = vR03_48 :=
  Nodes.suffix (start := 48) (count := 4) (qR03_52 next) pR03_48

private noncomputable def vR03_44 : Nat :=
  fastBlock! R 11946 47 0 3 44 4 vR03_48

private theorem pR03_44 :
    Nodes.pack ((R.drop 44).take 4) 11946 47 0 3 vR03_48 = vR03_44 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_44 (next : Nodes.pack (R.drop 63) 11946 47 0 3 0 = vR03_63) : Nodes.pack (R.drop 44) 11946 47 0 3 0 = vR03_44 :=
  Nodes.suffix (start := 44) (count := 4) (qR03_48 next) pR03_44

private noncomputable def vR03_40 : Nat :=
  fastBlock! R 11946 47 0 3 40 4 vR03_44

private theorem pR03_40 :
    Nodes.pack ((R.drop 40).take 4) 11946 47 0 3 vR03_44 = vR03_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_40 (next : Nodes.pack (R.drop 63) 11946 47 0 3 0 = vR03_63) : Nodes.pack (R.drop 40) 11946 47 0 3 0 = vR03_40 :=
  Nodes.suffix (start := 40) (count := 4) (qR03_44 next) pR03_40

private noncomputable def vR03_36 : Nat :=
  fastBlock! R 11946 47 0 3 36 4 vR03_40

private theorem pR03_36 :
    Nodes.pack ((R.drop 36).take 4) 11946 47 0 3 vR03_40 = vR03_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_36 (next : Nodes.pack (R.drop 63) 11946 47 0 3 0 = vR03_63) : Nodes.pack (R.drop 36) 11946 47 0 3 0 = vR03_36 :=
  Nodes.suffix (start := 36) (count := 4) (qR03_40 next) pR03_36

private noncomputable def vR03_32 : Nat :=
  fastBlock! R 11946 47 0 3 32 4 vR03_36

private theorem pR03_32 :
    Nodes.pack ((R.drop 32).take 4) 11946 47 0 3 vR03_36 = vR03_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_32 (next : Nodes.pack (R.drop 63) 11946 47 0 3 0 = vR03_63) : Nodes.pack (R.drop 32) 11946 47 0 3 0 = vR03_32 :=
  Nodes.suffix (start := 32) (count := 4) (qR03_36 next) pR03_32

private noncomputable def vR03_28 : Nat :=
  fastBlock! R 11946 47 0 3 28 4 vR03_32

private theorem pR03_28 :
    Nodes.pack ((R.drop 28).take 4) 11946 47 0 3 vR03_32 = vR03_28 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_28 (next : Nodes.pack (R.drop 63) 11946 47 0 3 0 = vR03_63) : Nodes.pack (R.drop 28) 11946 47 0 3 0 = vR03_28 :=
  Nodes.suffix (start := 28) (count := 4) (qR03_32 next) pR03_28

private noncomputable def vR03_24 : Nat :=
  fastBlock! R 11946 47 0 3 24 4 vR03_28

private theorem pR03_24 :
    Nodes.pack ((R.drop 24).take 4) 11946 47 0 3 vR03_28 = vR03_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_24 (next : Nodes.pack (R.drop 63) 11946 47 0 3 0 = vR03_63) : Nodes.pack (R.drop 24) 11946 47 0 3 0 = vR03_24 :=
  Nodes.suffix (start := 24) (count := 4) (qR03_28 next) pR03_24

private noncomputable def vR03_20 : Nat :=
  fastBlock! R 11946 47 0 3 20 4 vR03_24

private theorem pR03_20 :
    Nodes.pack ((R.drop 20).take 4) 11946 47 0 3 vR03_24 = vR03_20 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_20 (next : Nodes.pack (R.drop 63) 11946 47 0 3 0 = vR03_63) : Nodes.pack (R.drop 20) 11946 47 0 3 0 = vR03_20 :=
  Nodes.suffix (start := 20) (count := 4) (qR03_24 next) pR03_20

private noncomputable def vR03_16 : Nat :=
  fastBlock! R 11946 47 0 3 16 4 vR03_20

private theorem pR03_16 :
    Nodes.pack ((R.drop 16).take 4) 11946 47 0 3 vR03_20 = vR03_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_16 (next : Nodes.pack (R.drop 63) 11946 47 0 3 0 = vR03_63) : Nodes.pack (R.drop 16) 11946 47 0 3 0 = vR03_16 :=
  Nodes.suffix (start := 16) (count := 4) (qR03_20 next) pR03_16

private noncomputable def vR03_12 : Nat :=
  fastBlock! R 11946 47 0 3 12 4 vR03_16

private theorem pR03_12 :
    Nodes.pack ((R.drop 12).take 4) 11946 47 0 3 vR03_16 = vR03_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_12 (next : Nodes.pack (R.drop 63) 11946 47 0 3 0 = vR03_63) : Nodes.pack (R.drop 12) 11946 47 0 3 0 = vR03_12 :=
  Nodes.suffix (start := 12) (count := 4) (qR03_16 next) pR03_12

private noncomputable def vR03_8 : Nat :=
  fastBlock! R 11946 47 0 3 8 4 vR03_12

private theorem pR03_8 :
    Nodes.pack ((R.drop 8).take 4) 11946 47 0 3 vR03_12 = vR03_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_8 (next : Nodes.pack (R.drop 63) 11946 47 0 3 0 = vR03_63) : Nodes.pack (R.drop 8) 11946 47 0 3 0 = vR03_8 :=
  Nodes.suffix (start := 8) (count := 4) (qR03_12 next) pR03_8

private noncomputable def vR03_4 : Nat :=
  fastBlock! R 11946 47 0 3 4 4 vR03_8

private theorem pR03_4 :
    Nodes.pack ((R.drop 4).take 4) 11946 47 0 3 vR03_8 = vR03_4 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_4 (next : Nodes.pack (R.drop 63) 11946 47 0 3 0 = vR03_63) : Nodes.pack (R.drop 4) 11946 47 0 3 0 = vR03_4 :=
  Nodes.suffix (start := 4) (count := 4) (qR03_8 next) pR03_4

private theorem pR03_0 :
    Nodes.pack (R.take 4) 11946 47 0 3 vR03_4 = vR03_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR03_0 (next : Nodes.pack (R.drop 63) 11946 47 0 3 0 = vR03_63) : Nodes.pack R 11946 47 0 3 0 = vR03_0 :=
  Nodes.first (count := 4) (qR03_4 next) pR03_0

end Erdos699.Peaks.Eight.Ord0162.P188
