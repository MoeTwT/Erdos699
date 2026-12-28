module

public import Erdos699.EightOrd0162Poly188AR1T2LEdges

/-!
# Rows 0 through 62 for form A, table L, point (1, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL12_60 : Nat :=
  fastBlock! L 11946 47 1 2 60 3 vL12_63

private theorem pL12_60 :
    Nodes.pack ((L.drop 60).take 3) 11946 47 1 2 vL12_63 = vL12_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_60 (next : Nodes.pack (L.drop 63) 11946 47 1 2 0 = vL12_63) : Nodes.pack (L.drop 60) 11946 47 1 2 0 = vL12_60 :=
  Nodes.suffix (start := 60) (count := 3) next pL12_60

private noncomputable def vL12_56 : Nat :=
  fastBlock! L 11946 47 1 2 56 4 vL12_60

private theorem pL12_56 :
    Nodes.pack ((L.drop 56).take 4) 11946 47 1 2 vL12_60 = vL12_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_56 (next : Nodes.pack (L.drop 63) 11946 47 1 2 0 = vL12_63) : Nodes.pack (L.drop 56) 11946 47 1 2 0 = vL12_56 :=
  Nodes.suffix (start := 56) (count := 4) (qL12_60 next) pL12_56

private noncomputable def vL12_52 : Nat :=
  fastBlock! L 11946 47 1 2 52 4 vL12_56

private theorem pL12_52 :
    Nodes.pack ((L.drop 52).take 4) 11946 47 1 2 vL12_56 = vL12_52 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_52 (next : Nodes.pack (L.drop 63) 11946 47 1 2 0 = vL12_63) : Nodes.pack (L.drop 52) 11946 47 1 2 0 = vL12_52 :=
  Nodes.suffix (start := 52) (count := 4) (qL12_56 next) pL12_52

private noncomputable def vL12_48 : Nat :=
  fastBlock! L 11946 47 1 2 48 4 vL12_52

private theorem pL12_48 :
    Nodes.pack ((L.drop 48).take 4) 11946 47 1 2 vL12_52 = vL12_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_48 (next : Nodes.pack (L.drop 63) 11946 47 1 2 0 = vL12_63) : Nodes.pack (L.drop 48) 11946 47 1 2 0 = vL12_48 :=
  Nodes.suffix (start := 48) (count := 4) (qL12_52 next) pL12_48

private noncomputable def vL12_44 : Nat :=
  fastBlock! L 11946 47 1 2 44 4 vL12_48

private theorem pL12_44 :
    Nodes.pack ((L.drop 44).take 4) 11946 47 1 2 vL12_48 = vL12_44 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_44 (next : Nodes.pack (L.drop 63) 11946 47 1 2 0 = vL12_63) : Nodes.pack (L.drop 44) 11946 47 1 2 0 = vL12_44 :=
  Nodes.suffix (start := 44) (count := 4) (qL12_48 next) pL12_44

private noncomputable def vL12_40 : Nat :=
  fastBlock! L 11946 47 1 2 40 4 vL12_44

private theorem pL12_40 :
    Nodes.pack ((L.drop 40).take 4) 11946 47 1 2 vL12_44 = vL12_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_40 (next : Nodes.pack (L.drop 63) 11946 47 1 2 0 = vL12_63) : Nodes.pack (L.drop 40) 11946 47 1 2 0 = vL12_40 :=
  Nodes.suffix (start := 40) (count := 4) (qL12_44 next) pL12_40

private noncomputable def vL12_36 : Nat :=
  fastBlock! L 11946 47 1 2 36 4 vL12_40

private theorem pL12_36 :
    Nodes.pack ((L.drop 36).take 4) 11946 47 1 2 vL12_40 = vL12_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_36 (next : Nodes.pack (L.drop 63) 11946 47 1 2 0 = vL12_63) : Nodes.pack (L.drop 36) 11946 47 1 2 0 = vL12_36 :=
  Nodes.suffix (start := 36) (count := 4) (qL12_40 next) pL12_36

private noncomputable def vL12_32 : Nat :=
  fastBlock! L 11946 47 1 2 32 4 vL12_36

private theorem pL12_32 :
    Nodes.pack ((L.drop 32).take 4) 11946 47 1 2 vL12_36 = vL12_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_32 (next : Nodes.pack (L.drop 63) 11946 47 1 2 0 = vL12_63) : Nodes.pack (L.drop 32) 11946 47 1 2 0 = vL12_32 :=
  Nodes.suffix (start := 32) (count := 4) (qL12_36 next) pL12_32

private noncomputable def vL12_28 : Nat :=
  fastBlock! L 11946 47 1 2 28 4 vL12_32

private theorem pL12_28 :
    Nodes.pack ((L.drop 28).take 4) 11946 47 1 2 vL12_32 = vL12_28 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_28 (next : Nodes.pack (L.drop 63) 11946 47 1 2 0 = vL12_63) : Nodes.pack (L.drop 28) 11946 47 1 2 0 = vL12_28 :=
  Nodes.suffix (start := 28) (count := 4) (qL12_32 next) pL12_28

private noncomputable def vL12_24 : Nat :=
  fastBlock! L 11946 47 1 2 24 4 vL12_28

private theorem pL12_24 :
    Nodes.pack ((L.drop 24).take 4) 11946 47 1 2 vL12_28 = vL12_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_24 (next : Nodes.pack (L.drop 63) 11946 47 1 2 0 = vL12_63) : Nodes.pack (L.drop 24) 11946 47 1 2 0 = vL12_24 :=
  Nodes.suffix (start := 24) (count := 4) (qL12_28 next) pL12_24

private noncomputable def vL12_20 : Nat :=
  fastBlock! L 11946 47 1 2 20 4 vL12_24

private theorem pL12_20 :
    Nodes.pack ((L.drop 20).take 4) 11946 47 1 2 vL12_24 = vL12_20 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_20 (next : Nodes.pack (L.drop 63) 11946 47 1 2 0 = vL12_63) : Nodes.pack (L.drop 20) 11946 47 1 2 0 = vL12_20 :=
  Nodes.suffix (start := 20) (count := 4) (qL12_24 next) pL12_20

private noncomputable def vL12_16 : Nat :=
  fastBlock! L 11946 47 1 2 16 4 vL12_20

private theorem pL12_16 :
    Nodes.pack ((L.drop 16).take 4) 11946 47 1 2 vL12_20 = vL12_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_16 (next : Nodes.pack (L.drop 63) 11946 47 1 2 0 = vL12_63) : Nodes.pack (L.drop 16) 11946 47 1 2 0 = vL12_16 :=
  Nodes.suffix (start := 16) (count := 4) (qL12_20 next) pL12_16

private noncomputable def vL12_12 : Nat :=
  fastBlock! L 11946 47 1 2 12 4 vL12_16

private theorem pL12_12 :
    Nodes.pack ((L.drop 12).take 4) 11946 47 1 2 vL12_16 = vL12_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_12 (next : Nodes.pack (L.drop 63) 11946 47 1 2 0 = vL12_63) : Nodes.pack (L.drop 12) 11946 47 1 2 0 = vL12_12 :=
  Nodes.suffix (start := 12) (count := 4) (qL12_16 next) pL12_12

private noncomputable def vL12_8 : Nat :=
  fastBlock! L 11946 47 1 2 8 4 vL12_12

private theorem pL12_8 :
    Nodes.pack ((L.drop 8).take 4) 11946 47 1 2 vL12_12 = vL12_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_8 (next : Nodes.pack (L.drop 63) 11946 47 1 2 0 = vL12_63) : Nodes.pack (L.drop 8) 11946 47 1 2 0 = vL12_8 :=
  Nodes.suffix (start := 8) (count := 4) (qL12_12 next) pL12_8

private noncomputable def vL12_4 : Nat :=
  fastBlock! L 11946 47 1 2 4 4 vL12_8

private theorem pL12_4 :
    Nodes.pack ((L.drop 4).take 4) 11946 47 1 2 vL12_8 = vL12_4 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_4 (next : Nodes.pack (L.drop 63) 11946 47 1 2 0 = vL12_63) : Nodes.pack (L.drop 4) 11946 47 1 2 0 = vL12_4 :=
  Nodes.suffix (start := 4) (count := 4) (qL12_8 next) pL12_4

private theorem pL12_0 :
    Nodes.pack (L.take 4) 11946 47 1 2 vL12_4 = vL12_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL12_0 (next : Nodes.pack (L.drop 63) 11946 47 1 2 0 = vL12_63) : Nodes.pack L 11946 47 1 2 0 = vL12_0 :=
  Nodes.first (count := 4) (qL12_4 next) pL12_0

end Erdos699.Peaks.Eight.Ord0162.P188
