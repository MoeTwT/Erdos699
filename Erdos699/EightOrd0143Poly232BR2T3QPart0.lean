module

public import Erdos699.EightOrd0143Poly232BR2T3QEdges

/-!
# Rows 0 through 57 for form B, table Q, point (2, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ23_56 : Nat :=
  fastBlock! Q 23500 52 2 3 56 2 vQ23_58

private theorem pQ23_56 :
    Nodes.pack ((Q.drop 56).take 2) 23500 52 2 3 vQ23_58 = vQ23_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_56 (next : Nodes.pack (Q.drop 58) 23500 52 2 3 0 = vQ23_58) : Nodes.pack (Q.drop 56) 23500 52 2 3 0 = vQ23_56 :=
  Nodes.suffix (start := 56) (count := 2) next pQ23_56

private noncomputable def vQ23_52 : Nat :=
  fastBlock! Q 23500 52 2 3 52 4 vQ23_56

private theorem pQ23_52 :
    Nodes.pack ((Q.drop 52).take 4) 23500 52 2 3 vQ23_56 = vQ23_52 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_52 (next : Nodes.pack (Q.drop 58) 23500 52 2 3 0 = vQ23_58) : Nodes.pack (Q.drop 52) 23500 52 2 3 0 = vQ23_52 :=
  Nodes.suffix (start := 52) (count := 4) (qQ23_56 next) pQ23_52

private noncomputable def vQ23_48 : Nat :=
  fastBlock! Q 23500 52 2 3 48 4 vQ23_52

private theorem pQ23_48 :
    Nodes.pack ((Q.drop 48).take 4) 23500 52 2 3 vQ23_52 = vQ23_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_48 (next : Nodes.pack (Q.drop 58) 23500 52 2 3 0 = vQ23_58) : Nodes.pack (Q.drop 48) 23500 52 2 3 0 = vQ23_48 :=
  Nodes.suffix (start := 48) (count := 4) (qQ23_52 next) pQ23_48

private noncomputable def vQ23_44 : Nat :=
  fastBlock! Q 23500 52 2 3 44 4 vQ23_48

private theorem pQ23_44 :
    Nodes.pack ((Q.drop 44).take 4) 23500 52 2 3 vQ23_48 = vQ23_44 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_44 (next : Nodes.pack (Q.drop 58) 23500 52 2 3 0 = vQ23_58) : Nodes.pack (Q.drop 44) 23500 52 2 3 0 = vQ23_44 :=
  Nodes.suffix (start := 44) (count := 4) (qQ23_48 next) pQ23_44

private noncomputable def vQ23_40 : Nat :=
  fastBlock! Q 23500 52 2 3 40 4 vQ23_44

private theorem pQ23_40 :
    Nodes.pack ((Q.drop 40).take 4) 23500 52 2 3 vQ23_44 = vQ23_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_40 (next : Nodes.pack (Q.drop 58) 23500 52 2 3 0 = vQ23_58) : Nodes.pack (Q.drop 40) 23500 52 2 3 0 = vQ23_40 :=
  Nodes.suffix (start := 40) (count := 4) (qQ23_44 next) pQ23_40

private noncomputable def vQ23_36 : Nat :=
  fastBlock! Q 23500 52 2 3 36 4 vQ23_40

private theorem pQ23_36 :
    Nodes.pack ((Q.drop 36).take 4) 23500 52 2 3 vQ23_40 = vQ23_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_36 (next : Nodes.pack (Q.drop 58) 23500 52 2 3 0 = vQ23_58) : Nodes.pack (Q.drop 36) 23500 52 2 3 0 = vQ23_36 :=
  Nodes.suffix (start := 36) (count := 4) (qQ23_40 next) pQ23_36

private noncomputable def vQ23_32 : Nat :=
  fastBlock! Q 23500 52 2 3 32 4 vQ23_36

private theorem pQ23_32 :
    Nodes.pack ((Q.drop 32).take 4) 23500 52 2 3 vQ23_36 = vQ23_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_32 (next : Nodes.pack (Q.drop 58) 23500 52 2 3 0 = vQ23_58) : Nodes.pack (Q.drop 32) 23500 52 2 3 0 = vQ23_32 :=
  Nodes.suffix (start := 32) (count := 4) (qQ23_36 next) pQ23_32

private noncomputable def vQ23_28 : Nat :=
  fastBlock! Q 23500 52 2 3 28 4 vQ23_32

private theorem pQ23_28 :
    Nodes.pack ((Q.drop 28).take 4) 23500 52 2 3 vQ23_32 = vQ23_28 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_28 (next : Nodes.pack (Q.drop 58) 23500 52 2 3 0 = vQ23_58) : Nodes.pack (Q.drop 28) 23500 52 2 3 0 = vQ23_28 :=
  Nodes.suffix (start := 28) (count := 4) (qQ23_32 next) pQ23_28

private noncomputable def vQ23_24 : Nat :=
  fastBlock! Q 23500 52 2 3 24 4 vQ23_28

private theorem pQ23_24 :
    Nodes.pack ((Q.drop 24).take 4) 23500 52 2 3 vQ23_28 = vQ23_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_24 (next : Nodes.pack (Q.drop 58) 23500 52 2 3 0 = vQ23_58) : Nodes.pack (Q.drop 24) 23500 52 2 3 0 = vQ23_24 :=
  Nodes.suffix (start := 24) (count := 4) (qQ23_28 next) pQ23_24

private noncomputable def vQ23_20 : Nat :=
  fastBlock! Q 23500 52 2 3 20 4 vQ23_24

private theorem pQ23_20 :
    Nodes.pack ((Q.drop 20).take 4) 23500 52 2 3 vQ23_24 = vQ23_20 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_20 (next : Nodes.pack (Q.drop 58) 23500 52 2 3 0 = vQ23_58) : Nodes.pack (Q.drop 20) 23500 52 2 3 0 = vQ23_20 :=
  Nodes.suffix (start := 20) (count := 4) (qQ23_24 next) pQ23_20

private noncomputable def vQ23_16 : Nat :=
  fastBlock! Q 23500 52 2 3 16 4 vQ23_20

private theorem pQ23_16 :
    Nodes.pack ((Q.drop 16).take 4) 23500 52 2 3 vQ23_20 = vQ23_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_16 (next : Nodes.pack (Q.drop 58) 23500 52 2 3 0 = vQ23_58) : Nodes.pack (Q.drop 16) 23500 52 2 3 0 = vQ23_16 :=
  Nodes.suffix (start := 16) (count := 4) (qQ23_20 next) pQ23_16

private noncomputable def vQ23_12 : Nat :=
  fastBlock! Q 23500 52 2 3 12 4 vQ23_16

private theorem pQ23_12 :
    Nodes.pack ((Q.drop 12).take 4) 23500 52 2 3 vQ23_16 = vQ23_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_12 (next : Nodes.pack (Q.drop 58) 23500 52 2 3 0 = vQ23_58) : Nodes.pack (Q.drop 12) 23500 52 2 3 0 = vQ23_12 :=
  Nodes.suffix (start := 12) (count := 4) (qQ23_16 next) pQ23_12

private noncomputable def vQ23_8 : Nat :=
  fastBlock! Q 23500 52 2 3 8 4 vQ23_12

private theorem pQ23_8 :
    Nodes.pack ((Q.drop 8).take 4) 23500 52 2 3 vQ23_12 = vQ23_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_8 (next : Nodes.pack (Q.drop 58) 23500 52 2 3 0 = vQ23_58) : Nodes.pack (Q.drop 8) 23500 52 2 3 0 = vQ23_8 :=
  Nodes.suffix (start := 8) (count := 4) (qQ23_12 next) pQ23_8

private noncomputable def vQ23_4 : Nat :=
  fastBlock! Q 23500 52 2 3 4 4 vQ23_8

private theorem pQ23_4 :
    Nodes.pack ((Q.drop 4).take 4) 23500 52 2 3 vQ23_8 = vQ23_4 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_4 (next : Nodes.pack (Q.drop 58) 23500 52 2 3 0 = vQ23_58) : Nodes.pack (Q.drop 4) 23500 52 2 3 0 = vQ23_4 :=
  Nodes.suffix (start := 4) (count := 4) (qQ23_8 next) pQ23_4

private theorem pQ23_0 :
    Nodes.pack (Q.take 4) 23500 52 2 3 vQ23_4 = vQ23_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ23_0 (next : Nodes.pack (Q.drop 58) 23500 52 2 3 0 = vQ23_58) : Nodes.pack Q 23500 52 2 3 0 = vQ23_0 :=
  Nodes.first (count := 4) (qQ23_4 next) pQ23_0

end Erdos699.Peaks.Eight.Ord0143.P232
