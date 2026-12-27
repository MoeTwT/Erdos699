module

public import Erdos699.EightOrd0143Poly232BR2T3PEdges

/-!
# Rows 0 through 57 for form B, table P, point (2, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP23_56 : Nat :=
  fastBlock! P 23500 52 2 3 56 2 vP23_58

private theorem pP23_56 :
    Nodes.pack ((P.drop 56).take 2) 23500 52 2 3 vP23_58 = vP23_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_56 (next : Nodes.pack (P.drop 58) 23500 52 2 3 0 = vP23_58) : Nodes.pack (P.drop 56) 23500 52 2 3 0 = vP23_56 :=
  Nodes.suffix (start := 56) (count := 2) next pP23_56

private noncomputable def vP23_52 : Nat :=
  fastBlock! P 23500 52 2 3 52 4 vP23_56

private theorem pP23_52 :
    Nodes.pack ((P.drop 52).take 4) 23500 52 2 3 vP23_56 = vP23_52 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_52 (next : Nodes.pack (P.drop 58) 23500 52 2 3 0 = vP23_58) : Nodes.pack (P.drop 52) 23500 52 2 3 0 = vP23_52 :=
  Nodes.suffix (start := 52) (count := 4) (qP23_56 next) pP23_52

private noncomputable def vP23_48 : Nat :=
  fastBlock! P 23500 52 2 3 48 4 vP23_52

private theorem pP23_48 :
    Nodes.pack ((P.drop 48).take 4) 23500 52 2 3 vP23_52 = vP23_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_48 (next : Nodes.pack (P.drop 58) 23500 52 2 3 0 = vP23_58) : Nodes.pack (P.drop 48) 23500 52 2 3 0 = vP23_48 :=
  Nodes.suffix (start := 48) (count := 4) (qP23_52 next) pP23_48

private noncomputable def vP23_44 : Nat :=
  fastBlock! P 23500 52 2 3 44 4 vP23_48

private theorem pP23_44 :
    Nodes.pack ((P.drop 44).take 4) 23500 52 2 3 vP23_48 = vP23_44 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_44 (next : Nodes.pack (P.drop 58) 23500 52 2 3 0 = vP23_58) : Nodes.pack (P.drop 44) 23500 52 2 3 0 = vP23_44 :=
  Nodes.suffix (start := 44) (count := 4) (qP23_48 next) pP23_44

private noncomputable def vP23_40 : Nat :=
  fastBlock! P 23500 52 2 3 40 4 vP23_44

private theorem pP23_40 :
    Nodes.pack ((P.drop 40).take 4) 23500 52 2 3 vP23_44 = vP23_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_40 (next : Nodes.pack (P.drop 58) 23500 52 2 3 0 = vP23_58) : Nodes.pack (P.drop 40) 23500 52 2 3 0 = vP23_40 :=
  Nodes.suffix (start := 40) (count := 4) (qP23_44 next) pP23_40

private noncomputable def vP23_36 : Nat :=
  fastBlock! P 23500 52 2 3 36 4 vP23_40

private theorem pP23_36 :
    Nodes.pack ((P.drop 36).take 4) 23500 52 2 3 vP23_40 = vP23_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_36 (next : Nodes.pack (P.drop 58) 23500 52 2 3 0 = vP23_58) : Nodes.pack (P.drop 36) 23500 52 2 3 0 = vP23_36 :=
  Nodes.suffix (start := 36) (count := 4) (qP23_40 next) pP23_36

private noncomputable def vP23_32 : Nat :=
  fastBlock! P 23500 52 2 3 32 4 vP23_36

private theorem pP23_32 :
    Nodes.pack ((P.drop 32).take 4) 23500 52 2 3 vP23_36 = vP23_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_32 (next : Nodes.pack (P.drop 58) 23500 52 2 3 0 = vP23_58) : Nodes.pack (P.drop 32) 23500 52 2 3 0 = vP23_32 :=
  Nodes.suffix (start := 32) (count := 4) (qP23_36 next) pP23_32

private noncomputable def vP23_28 : Nat :=
  fastBlock! P 23500 52 2 3 28 4 vP23_32

private theorem pP23_28 :
    Nodes.pack ((P.drop 28).take 4) 23500 52 2 3 vP23_32 = vP23_28 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_28 (next : Nodes.pack (P.drop 58) 23500 52 2 3 0 = vP23_58) : Nodes.pack (P.drop 28) 23500 52 2 3 0 = vP23_28 :=
  Nodes.suffix (start := 28) (count := 4) (qP23_32 next) pP23_28

private noncomputable def vP23_24 : Nat :=
  fastBlock! P 23500 52 2 3 24 4 vP23_28

private theorem pP23_24 :
    Nodes.pack ((P.drop 24).take 4) 23500 52 2 3 vP23_28 = vP23_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_24 (next : Nodes.pack (P.drop 58) 23500 52 2 3 0 = vP23_58) : Nodes.pack (P.drop 24) 23500 52 2 3 0 = vP23_24 :=
  Nodes.suffix (start := 24) (count := 4) (qP23_28 next) pP23_24

private noncomputable def vP23_20 : Nat :=
  fastBlock! P 23500 52 2 3 20 4 vP23_24

private theorem pP23_20 :
    Nodes.pack ((P.drop 20).take 4) 23500 52 2 3 vP23_24 = vP23_20 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_20 (next : Nodes.pack (P.drop 58) 23500 52 2 3 0 = vP23_58) : Nodes.pack (P.drop 20) 23500 52 2 3 0 = vP23_20 :=
  Nodes.suffix (start := 20) (count := 4) (qP23_24 next) pP23_20

private noncomputable def vP23_16 : Nat :=
  fastBlock! P 23500 52 2 3 16 4 vP23_20

private theorem pP23_16 :
    Nodes.pack ((P.drop 16).take 4) 23500 52 2 3 vP23_20 = vP23_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_16 (next : Nodes.pack (P.drop 58) 23500 52 2 3 0 = vP23_58) : Nodes.pack (P.drop 16) 23500 52 2 3 0 = vP23_16 :=
  Nodes.suffix (start := 16) (count := 4) (qP23_20 next) pP23_16

private noncomputable def vP23_12 : Nat :=
  fastBlock! P 23500 52 2 3 12 4 vP23_16

private theorem pP23_12 :
    Nodes.pack ((P.drop 12).take 4) 23500 52 2 3 vP23_16 = vP23_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_12 (next : Nodes.pack (P.drop 58) 23500 52 2 3 0 = vP23_58) : Nodes.pack (P.drop 12) 23500 52 2 3 0 = vP23_12 :=
  Nodes.suffix (start := 12) (count := 4) (qP23_16 next) pP23_12

private noncomputable def vP23_8 : Nat :=
  fastBlock! P 23500 52 2 3 8 4 vP23_12

private theorem pP23_8 :
    Nodes.pack ((P.drop 8).take 4) 23500 52 2 3 vP23_12 = vP23_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_8 (next : Nodes.pack (P.drop 58) 23500 52 2 3 0 = vP23_58) : Nodes.pack (P.drop 8) 23500 52 2 3 0 = vP23_8 :=
  Nodes.suffix (start := 8) (count := 4) (qP23_12 next) pP23_8

private noncomputable def vP23_4 : Nat :=
  fastBlock! P 23500 52 2 3 4 4 vP23_8

private theorem pP23_4 :
    Nodes.pack ((P.drop 4).take 4) 23500 52 2 3 vP23_8 = vP23_4 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_4 (next : Nodes.pack (P.drop 58) 23500 52 2 3 0 = vP23_58) : Nodes.pack (P.drop 4) 23500 52 2 3 0 = vP23_4 :=
  Nodes.suffix (start := 4) (count := 4) (qP23_8 next) pP23_4

private theorem pP23_0 :
    Nodes.pack (P.take 4) 23500 52 2 3 vP23_4 = vP23_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP23_0 (next : Nodes.pack (P.drop 58) 23500 52 2 3 0 = vP23_58) : Nodes.pack P 23500 52 2 3 0 = vP23_0 :=
  Nodes.first (count := 4) (qP23_4 next) pP23_0

end Erdos699.Peaks.Eight.Ord0143.P232
