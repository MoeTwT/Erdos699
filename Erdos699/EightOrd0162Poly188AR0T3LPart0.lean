module

public import Erdos699.EightOrd0162Poly188AR0T3LEdges

/-!
# Rows 0 through 62 for form A, table L, point (0, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL03_60 : Nat :=
  fastBlock! L 11946 47 0 3 60 3 vL03_63

private theorem pL03_60 :
    Nodes.pack ((L.drop 60).take 3) 11946 47 0 3 vL03_63 = vL03_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_60 (next : Nodes.pack (L.drop 63) 11946 47 0 3 0 = vL03_63) : Nodes.pack (L.drop 60) 11946 47 0 3 0 = vL03_60 :=
  Nodes.suffix (start := 60) (count := 3) next pL03_60

private noncomputable def vL03_56 : Nat :=
  fastBlock! L 11946 47 0 3 56 4 vL03_60

private theorem pL03_56 :
    Nodes.pack ((L.drop 56).take 4) 11946 47 0 3 vL03_60 = vL03_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_56 (next : Nodes.pack (L.drop 63) 11946 47 0 3 0 = vL03_63) : Nodes.pack (L.drop 56) 11946 47 0 3 0 = vL03_56 :=
  Nodes.suffix (start := 56) (count := 4) (qL03_60 next) pL03_56

private noncomputable def vL03_52 : Nat :=
  fastBlock! L 11946 47 0 3 52 4 vL03_56

private theorem pL03_52 :
    Nodes.pack ((L.drop 52).take 4) 11946 47 0 3 vL03_56 = vL03_52 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_52 (next : Nodes.pack (L.drop 63) 11946 47 0 3 0 = vL03_63) : Nodes.pack (L.drop 52) 11946 47 0 3 0 = vL03_52 :=
  Nodes.suffix (start := 52) (count := 4) (qL03_56 next) pL03_52

private noncomputable def vL03_48 : Nat :=
  fastBlock! L 11946 47 0 3 48 4 vL03_52

private theorem pL03_48 :
    Nodes.pack ((L.drop 48).take 4) 11946 47 0 3 vL03_52 = vL03_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_48 (next : Nodes.pack (L.drop 63) 11946 47 0 3 0 = vL03_63) : Nodes.pack (L.drop 48) 11946 47 0 3 0 = vL03_48 :=
  Nodes.suffix (start := 48) (count := 4) (qL03_52 next) pL03_48

private noncomputable def vL03_44 : Nat :=
  fastBlock! L 11946 47 0 3 44 4 vL03_48

private theorem pL03_44 :
    Nodes.pack ((L.drop 44).take 4) 11946 47 0 3 vL03_48 = vL03_44 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_44 (next : Nodes.pack (L.drop 63) 11946 47 0 3 0 = vL03_63) : Nodes.pack (L.drop 44) 11946 47 0 3 0 = vL03_44 :=
  Nodes.suffix (start := 44) (count := 4) (qL03_48 next) pL03_44

private noncomputable def vL03_40 : Nat :=
  fastBlock! L 11946 47 0 3 40 4 vL03_44

private theorem pL03_40 :
    Nodes.pack ((L.drop 40).take 4) 11946 47 0 3 vL03_44 = vL03_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_40 (next : Nodes.pack (L.drop 63) 11946 47 0 3 0 = vL03_63) : Nodes.pack (L.drop 40) 11946 47 0 3 0 = vL03_40 :=
  Nodes.suffix (start := 40) (count := 4) (qL03_44 next) pL03_40

private noncomputable def vL03_36 : Nat :=
  fastBlock! L 11946 47 0 3 36 4 vL03_40

private theorem pL03_36 :
    Nodes.pack ((L.drop 36).take 4) 11946 47 0 3 vL03_40 = vL03_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_36 (next : Nodes.pack (L.drop 63) 11946 47 0 3 0 = vL03_63) : Nodes.pack (L.drop 36) 11946 47 0 3 0 = vL03_36 :=
  Nodes.suffix (start := 36) (count := 4) (qL03_40 next) pL03_36

private noncomputable def vL03_32 : Nat :=
  fastBlock! L 11946 47 0 3 32 4 vL03_36

private theorem pL03_32 :
    Nodes.pack ((L.drop 32).take 4) 11946 47 0 3 vL03_36 = vL03_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_32 (next : Nodes.pack (L.drop 63) 11946 47 0 3 0 = vL03_63) : Nodes.pack (L.drop 32) 11946 47 0 3 0 = vL03_32 :=
  Nodes.suffix (start := 32) (count := 4) (qL03_36 next) pL03_32

private noncomputable def vL03_28 : Nat :=
  fastBlock! L 11946 47 0 3 28 4 vL03_32

private theorem pL03_28 :
    Nodes.pack ((L.drop 28).take 4) 11946 47 0 3 vL03_32 = vL03_28 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_28 (next : Nodes.pack (L.drop 63) 11946 47 0 3 0 = vL03_63) : Nodes.pack (L.drop 28) 11946 47 0 3 0 = vL03_28 :=
  Nodes.suffix (start := 28) (count := 4) (qL03_32 next) pL03_28

private noncomputable def vL03_24 : Nat :=
  fastBlock! L 11946 47 0 3 24 4 vL03_28

private theorem pL03_24 :
    Nodes.pack ((L.drop 24).take 4) 11946 47 0 3 vL03_28 = vL03_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_24 (next : Nodes.pack (L.drop 63) 11946 47 0 3 0 = vL03_63) : Nodes.pack (L.drop 24) 11946 47 0 3 0 = vL03_24 :=
  Nodes.suffix (start := 24) (count := 4) (qL03_28 next) pL03_24

private noncomputable def vL03_20 : Nat :=
  fastBlock! L 11946 47 0 3 20 4 vL03_24

private theorem pL03_20 :
    Nodes.pack ((L.drop 20).take 4) 11946 47 0 3 vL03_24 = vL03_20 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_20 (next : Nodes.pack (L.drop 63) 11946 47 0 3 0 = vL03_63) : Nodes.pack (L.drop 20) 11946 47 0 3 0 = vL03_20 :=
  Nodes.suffix (start := 20) (count := 4) (qL03_24 next) pL03_20

private noncomputable def vL03_16 : Nat :=
  fastBlock! L 11946 47 0 3 16 4 vL03_20

private theorem pL03_16 :
    Nodes.pack ((L.drop 16).take 4) 11946 47 0 3 vL03_20 = vL03_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_16 (next : Nodes.pack (L.drop 63) 11946 47 0 3 0 = vL03_63) : Nodes.pack (L.drop 16) 11946 47 0 3 0 = vL03_16 :=
  Nodes.suffix (start := 16) (count := 4) (qL03_20 next) pL03_16

private noncomputable def vL03_12 : Nat :=
  fastBlock! L 11946 47 0 3 12 4 vL03_16

private theorem pL03_12 :
    Nodes.pack ((L.drop 12).take 4) 11946 47 0 3 vL03_16 = vL03_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_12 (next : Nodes.pack (L.drop 63) 11946 47 0 3 0 = vL03_63) : Nodes.pack (L.drop 12) 11946 47 0 3 0 = vL03_12 :=
  Nodes.suffix (start := 12) (count := 4) (qL03_16 next) pL03_12

private noncomputable def vL03_8 : Nat :=
  fastBlock! L 11946 47 0 3 8 4 vL03_12

private theorem pL03_8 :
    Nodes.pack ((L.drop 8).take 4) 11946 47 0 3 vL03_12 = vL03_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_8 (next : Nodes.pack (L.drop 63) 11946 47 0 3 0 = vL03_63) : Nodes.pack (L.drop 8) 11946 47 0 3 0 = vL03_8 :=
  Nodes.suffix (start := 8) (count := 4) (qL03_12 next) pL03_8

private noncomputable def vL03_4 : Nat :=
  fastBlock! L 11946 47 0 3 4 4 vL03_8

private theorem pL03_4 :
    Nodes.pack ((L.drop 4).take 4) 11946 47 0 3 vL03_8 = vL03_4 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_4 (next : Nodes.pack (L.drop 63) 11946 47 0 3 0 = vL03_63) : Nodes.pack (L.drop 4) 11946 47 0 3 0 = vL03_4 :=
  Nodes.suffix (start := 4) (count := 4) (qL03_8 next) pL03_4

private theorem pL03_0 :
    Nodes.pack (L.take 4) 11946 47 0 3 vL03_4 = vL03_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL03_0 (next : Nodes.pack (L.drop 63) 11946 47 0 3 0 = vL03_63) : Nodes.pack L 11946 47 0 3 0 = vL03_0 :=
  Nodes.first (count := 4) (qL03_4 next) pL03_0

end Erdos699.Peaks.Eight.Ord0162.P188
