module

public import Erdos699.EightOrd0143Poly232AR3T4LEdges

/-!
# Rows 0 through 57 for form A, table L, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL34_56 : Nat :=
  fastBlock! L 23500 58 3 4 56 2 vL34_58

private theorem pL34_56 :
    Nodes.pack ((L.drop 56).take 2) 23500 58 3 4 vL34_58 = vL34_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_56 (next : Nodes.pack (L.drop 58) 23500 58 3 4 0 = vL34_58) : Nodes.pack (L.drop 56) 23500 58 3 4 0 = vL34_56 :=
  Nodes.suffix (start := 56) (count := 2) next pL34_56

private noncomputable def vL34_52 : Nat :=
  fastBlock! L 23500 58 3 4 52 4 vL34_56

private theorem pL34_52 :
    Nodes.pack ((L.drop 52).take 4) 23500 58 3 4 vL34_56 = vL34_52 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_52 (next : Nodes.pack (L.drop 58) 23500 58 3 4 0 = vL34_58) : Nodes.pack (L.drop 52) 23500 58 3 4 0 = vL34_52 :=
  Nodes.suffix (start := 52) (count := 4) (qL34_56 next) pL34_52

private noncomputable def vL34_48 : Nat :=
  fastBlock! L 23500 58 3 4 48 4 vL34_52

private theorem pL34_48 :
    Nodes.pack ((L.drop 48).take 4) 23500 58 3 4 vL34_52 = vL34_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_48 (next : Nodes.pack (L.drop 58) 23500 58 3 4 0 = vL34_58) : Nodes.pack (L.drop 48) 23500 58 3 4 0 = vL34_48 :=
  Nodes.suffix (start := 48) (count := 4) (qL34_52 next) pL34_48

private noncomputable def vL34_44 : Nat :=
  fastBlock! L 23500 58 3 4 44 4 vL34_48

private theorem pL34_44 :
    Nodes.pack ((L.drop 44).take 4) 23500 58 3 4 vL34_48 = vL34_44 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_44 (next : Nodes.pack (L.drop 58) 23500 58 3 4 0 = vL34_58) : Nodes.pack (L.drop 44) 23500 58 3 4 0 = vL34_44 :=
  Nodes.suffix (start := 44) (count := 4) (qL34_48 next) pL34_44

private noncomputable def vL34_40 : Nat :=
  fastBlock! L 23500 58 3 4 40 4 vL34_44

private theorem pL34_40 :
    Nodes.pack ((L.drop 40).take 4) 23500 58 3 4 vL34_44 = vL34_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_40 (next : Nodes.pack (L.drop 58) 23500 58 3 4 0 = vL34_58) : Nodes.pack (L.drop 40) 23500 58 3 4 0 = vL34_40 :=
  Nodes.suffix (start := 40) (count := 4) (qL34_44 next) pL34_40

private noncomputable def vL34_36 : Nat :=
  fastBlock! L 23500 58 3 4 36 4 vL34_40

private theorem pL34_36 :
    Nodes.pack ((L.drop 36).take 4) 23500 58 3 4 vL34_40 = vL34_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_36 (next : Nodes.pack (L.drop 58) 23500 58 3 4 0 = vL34_58) : Nodes.pack (L.drop 36) 23500 58 3 4 0 = vL34_36 :=
  Nodes.suffix (start := 36) (count := 4) (qL34_40 next) pL34_36

private noncomputable def vL34_32 : Nat :=
  fastBlock! L 23500 58 3 4 32 4 vL34_36

private theorem pL34_32 :
    Nodes.pack ((L.drop 32).take 4) 23500 58 3 4 vL34_36 = vL34_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_32 (next : Nodes.pack (L.drop 58) 23500 58 3 4 0 = vL34_58) : Nodes.pack (L.drop 32) 23500 58 3 4 0 = vL34_32 :=
  Nodes.suffix (start := 32) (count := 4) (qL34_36 next) pL34_32

private noncomputable def vL34_28 : Nat :=
  fastBlock! L 23500 58 3 4 28 4 vL34_32

private theorem pL34_28 :
    Nodes.pack ((L.drop 28).take 4) 23500 58 3 4 vL34_32 = vL34_28 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_28 (next : Nodes.pack (L.drop 58) 23500 58 3 4 0 = vL34_58) : Nodes.pack (L.drop 28) 23500 58 3 4 0 = vL34_28 :=
  Nodes.suffix (start := 28) (count := 4) (qL34_32 next) pL34_28

private noncomputable def vL34_24 : Nat :=
  fastBlock! L 23500 58 3 4 24 4 vL34_28

private theorem pL34_24 :
    Nodes.pack ((L.drop 24).take 4) 23500 58 3 4 vL34_28 = vL34_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_24 (next : Nodes.pack (L.drop 58) 23500 58 3 4 0 = vL34_58) : Nodes.pack (L.drop 24) 23500 58 3 4 0 = vL34_24 :=
  Nodes.suffix (start := 24) (count := 4) (qL34_28 next) pL34_24

private noncomputable def vL34_20 : Nat :=
  fastBlock! L 23500 58 3 4 20 4 vL34_24

private theorem pL34_20 :
    Nodes.pack ((L.drop 20).take 4) 23500 58 3 4 vL34_24 = vL34_20 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_20 (next : Nodes.pack (L.drop 58) 23500 58 3 4 0 = vL34_58) : Nodes.pack (L.drop 20) 23500 58 3 4 0 = vL34_20 :=
  Nodes.suffix (start := 20) (count := 4) (qL34_24 next) pL34_20

private noncomputable def vL34_16 : Nat :=
  fastBlock! L 23500 58 3 4 16 4 vL34_20

private theorem pL34_16 :
    Nodes.pack ((L.drop 16).take 4) 23500 58 3 4 vL34_20 = vL34_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_16 (next : Nodes.pack (L.drop 58) 23500 58 3 4 0 = vL34_58) : Nodes.pack (L.drop 16) 23500 58 3 4 0 = vL34_16 :=
  Nodes.suffix (start := 16) (count := 4) (qL34_20 next) pL34_16

private noncomputable def vL34_12 : Nat :=
  fastBlock! L 23500 58 3 4 12 4 vL34_16

private theorem pL34_12 :
    Nodes.pack ((L.drop 12).take 4) 23500 58 3 4 vL34_16 = vL34_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_12 (next : Nodes.pack (L.drop 58) 23500 58 3 4 0 = vL34_58) : Nodes.pack (L.drop 12) 23500 58 3 4 0 = vL34_12 :=
  Nodes.suffix (start := 12) (count := 4) (qL34_16 next) pL34_12

private noncomputable def vL34_8 : Nat :=
  fastBlock! L 23500 58 3 4 8 4 vL34_12

private theorem pL34_8 :
    Nodes.pack ((L.drop 8).take 4) 23500 58 3 4 vL34_12 = vL34_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_8 (next : Nodes.pack (L.drop 58) 23500 58 3 4 0 = vL34_58) : Nodes.pack (L.drop 8) 23500 58 3 4 0 = vL34_8 :=
  Nodes.suffix (start := 8) (count := 4) (qL34_12 next) pL34_8

private noncomputable def vL34_4 : Nat :=
  fastBlock! L 23500 58 3 4 4 4 vL34_8

private theorem pL34_4 :
    Nodes.pack ((L.drop 4).take 4) 23500 58 3 4 vL34_8 = vL34_4 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_4 (next : Nodes.pack (L.drop 58) 23500 58 3 4 0 = vL34_58) : Nodes.pack (L.drop 4) 23500 58 3 4 0 = vL34_4 :=
  Nodes.suffix (start := 4) (count := 4) (qL34_8 next) pL34_4

private theorem pL34_0 :
    Nodes.pack (L.take 4) 23500 58 3 4 vL34_4 = vL34_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL34_0 (next : Nodes.pack (L.drop 58) 23500 58 3 4 0 = vL34_58) : Nodes.pack L 23500 58 3 4 0 = vL34_0 :=
  Nodes.first (count := 4) (qL34_4 next) pL34_0

end Erdos699.Peaks.Eight.Ord0143.P232
