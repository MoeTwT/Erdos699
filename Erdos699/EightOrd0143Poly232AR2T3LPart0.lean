module

public import Erdos699.EightOrd0143Poly232AR2T3LEdges

/-!
# Rows 0 through 57 for form A, table L, point (2, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL23_56 : Nat :=
  fastBlock! L 23500 52 2 3 56 2 vL23_58

private theorem pL23_56 :
    Nodes.pack ((L.drop 56).take 2) 23500 52 2 3 vL23_58 = vL23_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_56 (next : Nodes.pack (L.drop 58) 23500 52 2 3 0 = vL23_58) : Nodes.pack (L.drop 56) 23500 52 2 3 0 = vL23_56 :=
  Nodes.suffix (start := 56) (count := 2) next pL23_56

private noncomputable def vL23_52 : Nat :=
  fastBlock! L 23500 52 2 3 52 4 vL23_56

private theorem pL23_52 :
    Nodes.pack ((L.drop 52).take 4) 23500 52 2 3 vL23_56 = vL23_52 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_52 (next : Nodes.pack (L.drop 58) 23500 52 2 3 0 = vL23_58) : Nodes.pack (L.drop 52) 23500 52 2 3 0 = vL23_52 :=
  Nodes.suffix (start := 52) (count := 4) (qL23_56 next) pL23_52

private noncomputable def vL23_48 : Nat :=
  fastBlock! L 23500 52 2 3 48 4 vL23_52

private theorem pL23_48 :
    Nodes.pack ((L.drop 48).take 4) 23500 52 2 3 vL23_52 = vL23_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_48 (next : Nodes.pack (L.drop 58) 23500 52 2 3 0 = vL23_58) : Nodes.pack (L.drop 48) 23500 52 2 3 0 = vL23_48 :=
  Nodes.suffix (start := 48) (count := 4) (qL23_52 next) pL23_48

private noncomputable def vL23_44 : Nat :=
  fastBlock! L 23500 52 2 3 44 4 vL23_48

private theorem pL23_44 :
    Nodes.pack ((L.drop 44).take 4) 23500 52 2 3 vL23_48 = vL23_44 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_44 (next : Nodes.pack (L.drop 58) 23500 52 2 3 0 = vL23_58) : Nodes.pack (L.drop 44) 23500 52 2 3 0 = vL23_44 :=
  Nodes.suffix (start := 44) (count := 4) (qL23_48 next) pL23_44

private noncomputable def vL23_40 : Nat :=
  fastBlock! L 23500 52 2 3 40 4 vL23_44

private theorem pL23_40 :
    Nodes.pack ((L.drop 40).take 4) 23500 52 2 3 vL23_44 = vL23_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_40 (next : Nodes.pack (L.drop 58) 23500 52 2 3 0 = vL23_58) : Nodes.pack (L.drop 40) 23500 52 2 3 0 = vL23_40 :=
  Nodes.suffix (start := 40) (count := 4) (qL23_44 next) pL23_40

private noncomputable def vL23_36 : Nat :=
  fastBlock! L 23500 52 2 3 36 4 vL23_40

private theorem pL23_36 :
    Nodes.pack ((L.drop 36).take 4) 23500 52 2 3 vL23_40 = vL23_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_36 (next : Nodes.pack (L.drop 58) 23500 52 2 3 0 = vL23_58) : Nodes.pack (L.drop 36) 23500 52 2 3 0 = vL23_36 :=
  Nodes.suffix (start := 36) (count := 4) (qL23_40 next) pL23_36

private noncomputable def vL23_32 : Nat :=
  fastBlock! L 23500 52 2 3 32 4 vL23_36

private theorem pL23_32 :
    Nodes.pack ((L.drop 32).take 4) 23500 52 2 3 vL23_36 = vL23_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_32 (next : Nodes.pack (L.drop 58) 23500 52 2 3 0 = vL23_58) : Nodes.pack (L.drop 32) 23500 52 2 3 0 = vL23_32 :=
  Nodes.suffix (start := 32) (count := 4) (qL23_36 next) pL23_32

private noncomputable def vL23_28 : Nat :=
  fastBlock! L 23500 52 2 3 28 4 vL23_32

private theorem pL23_28 :
    Nodes.pack ((L.drop 28).take 4) 23500 52 2 3 vL23_32 = vL23_28 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_28 (next : Nodes.pack (L.drop 58) 23500 52 2 3 0 = vL23_58) : Nodes.pack (L.drop 28) 23500 52 2 3 0 = vL23_28 :=
  Nodes.suffix (start := 28) (count := 4) (qL23_32 next) pL23_28

private noncomputable def vL23_24 : Nat :=
  fastBlock! L 23500 52 2 3 24 4 vL23_28

private theorem pL23_24 :
    Nodes.pack ((L.drop 24).take 4) 23500 52 2 3 vL23_28 = vL23_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_24 (next : Nodes.pack (L.drop 58) 23500 52 2 3 0 = vL23_58) : Nodes.pack (L.drop 24) 23500 52 2 3 0 = vL23_24 :=
  Nodes.suffix (start := 24) (count := 4) (qL23_28 next) pL23_24

private noncomputable def vL23_20 : Nat :=
  fastBlock! L 23500 52 2 3 20 4 vL23_24

private theorem pL23_20 :
    Nodes.pack ((L.drop 20).take 4) 23500 52 2 3 vL23_24 = vL23_20 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_20 (next : Nodes.pack (L.drop 58) 23500 52 2 3 0 = vL23_58) : Nodes.pack (L.drop 20) 23500 52 2 3 0 = vL23_20 :=
  Nodes.suffix (start := 20) (count := 4) (qL23_24 next) pL23_20

private noncomputable def vL23_16 : Nat :=
  fastBlock! L 23500 52 2 3 16 4 vL23_20

private theorem pL23_16 :
    Nodes.pack ((L.drop 16).take 4) 23500 52 2 3 vL23_20 = vL23_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_16 (next : Nodes.pack (L.drop 58) 23500 52 2 3 0 = vL23_58) : Nodes.pack (L.drop 16) 23500 52 2 3 0 = vL23_16 :=
  Nodes.suffix (start := 16) (count := 4) (qL23_20 next) pL23_16

private noncomputable def vL23_12 : Nat :=
  fastBlock! L 23500 52 2 3 12 4 vL23_16

private theorem pL23_12 :
    Nodes.pack ((L.drop 12).take 4) 23500 52 2 3 vL23_16 = vL23_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_12 (next : Nodes.pack (L.drop 58) 23500 52 2 3 0 = vL23_58) : Nodes.pack (L.drop 12) 23500 52 2 3 0 = vL23_12 :=
  Nodes.suffix (start := 12) (count := 4) (qL23_16 next) pL23_12

private noncomputable def vL23_8 : Nat :=
  fastBlock! L 23500 52 2 3 8 4 vL23_12

private theorem pL23_8 :
    Nodes.pack ((L.drop 8).take 4) 23500 52 2 3 vL23_12 = vL23_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_8 (next : Nodes.pack (L.drop 58) 23500 52 2 3 0 = vL23_58) : Nodes.pack (L.drop 8) 23500 52 2 3 0 = vL23_8 :=
  Nodes.suffix (start := 8) (count := 4) (qL23_12 next) pL23_8

private noncomputable def vL23_4 : Nat :=
  fastBlock! L 23500 52 2 3 4 4 vL23_8

private theorem pL23_4 :
    Nodes.pack ((L.drop 4).take 4) 23500 52 2 3 vL23_8 = vL23_4 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL23_4 (next : Nodes.pack (L.drop 58) 23500 52 2 3 0 = vL23_58) : Nodes.pack (L.drop 4) 23500 52 2 3 0 = vL23_4 :=
  Nodes.suffix (start := 4) (count := 4) (qL23_8 next) pL23_4

private theorem pL23_0 :
    Nodes.pack (L.take 4) 23500 52 2 3 vL23_4 = vL23_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL23_0 (next : Nodes.pack (L.drop 58) 23500 52 2 3 0 = vL23_58) : Nodes.pack L 23500 52 2 3 0 = vL23_0 :=
  Nodes.first (count := 4) (qL23_4 next) pL23_0

end Erdos699.Peaks.Eight.Ord0143.P232
