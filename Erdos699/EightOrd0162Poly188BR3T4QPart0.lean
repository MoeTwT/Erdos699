module

public import Erdos699.EightOrd0162Poly188BR3T4QEdges

/-!
# Rows 0 through 62 for form B, table Q, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ34_60 : Nat :=
  fastBlock! Q 11946 54 3 4 60 3 vQ34_63

private theorem pQ34_60 :
    Nodes.pack ((Q.drop 60).take 3) 11946 54 3 4 vQ34_63 = vQ34_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_60 (next : Nodes.pack (Q.drop 63) 11946 54 3 4 0 = vQ34_63) : Nodes.pack (Q.drop 60) 11946 54 3 4 0 = vQ34_60 :=
  Nodes.suffix (start := 60) (count := 3) next pQ34_60

private noncomputable def vQ34_56 : Nat :=
  fastBlock! Q 11946 54 3 4 56 4 vQ34_60

private theorem pQ34_56 :
    Nodes.pack ((Q.drop 56).take 4) 11946 54 3 4 vQ34_60 = vQ34_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_56 (next : Nodes.pack (Q.drop 63) 11946 54 3 4 0 = vQ34_63) : Nodes.pack (Q.drop 56) 11946 54 3 4 0 = vQ34_56 :=
  Nodes.suffix (start := 56) (count := 4) (qQ34_60 next) pQ34_56

private noncomputable def vQ34_52 : Nat :=
  fastBlock! Q 11946 54 3 4 52 4 vQ34_56

private theorem pQ34_52 :
    Nodes.pack ((Q.drop 52).take 4) 11946 54 3 4 vQ34_56 = vQ34_52 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_52 (next : Nodes.pack (Q.drop 63) 11946 54 3 4 0 = vQ34_63) : Nodes.pack (Q.drop 52) 11946 54 3 4 0 = vQ34_52 :=
  Nodes.suffix (start := 52) (count := 4) (qQ34_56 next) pQ34_52

private noncomputable def vQ34_48 : Nat :=
  fastBlock! Q 11946 54 3 4 48 4 vQ34_52

private theorem pQ34_48 :
    Nodes.pack ((Q.drop 48).take 4) 11946 54 3 4 vQ34_52 = vQ34_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_48 (next : Nodes.pack (Q.drop 63) 11946 54 3 4 0 = vQ34_63) : Nodes.pack (Q.drop 48) 11946 54 3 4 0 = vQ34_48 :=
  Nodes.suffix (start := 48) (count := 4) (qQ34_52 next) pQ34_48

private noncomputable def vQ34_44 : Nat :=
  fastBlock! Q 11946 54 3 4 44 4 vQ34_48

private theorem pQ34_44 :
    Nodes.pack ((Q.drop 44).take 4) 11946 54 3 4 vQ34_48 = vQ34_44 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_44 (next : Nodes.pack (Q.drop 63) 11946 54 3 4 0 = vQ34_63) : Nodes.pack (Q.drop 44) 11946 54 3 4 0 = vQ34_44 :=
  Nodes.suffix (start := 44) (count := 4) (qQ34_48 next) pQ34_44

private noncomputable def vQ34_40 : Nat :=
  fastBlock! Q 11946 54 3 4 40 4 vQ34_44

private theorem pQ34_40 :
    Nodes.pack ((Q.drop 40).take 4) 11946 54 3 4 vQ34_44 = vQ34_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_40 (next : Nodes.pack (Q.drop 63) 11946 54 3 4 0 = vQ34_63) : Nodes.pack (Q.drop 40) 11946 54 3 4 0 = vQ34_40 :=
  Nodes.suffix (start := 40) (count := 4) (qQ34_44 next) pQ34_40

private noncomputable def vQ34_36 : Nat :=
  fastBlock! Q 11946 54 3 4 36 4 vQ34_40

private theorem pQ34_36 :
    Nodes.pack ((Q.drop 36).take 4) 11946 54 3 4 vQ34_40 = vQ34_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_36 (next : Nodes.pack (Q.drop 63) 11946 54 3 4 0 = vQ34_63) : Nodes.pack (Q.drop 36) 11946 54 3 4 0 = vQ34_36 :=
  Nodes.suffix (start := 36) (count := 4) (qQ34_40 next) pQ34_36

private noncomputable def vQ34_32 : Nat :=
  fastBlock! Q 11946 54 3 4 32 4 vQ34_36

private theorem pQ34_32 :
    Nodes.pack ((Q.drop 32).take 4) 11946 54 3 4 vQ34_36 = vQ34_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_32 (next : Nodes.pack (Q.drop 63) 11946 54 3 4 0 = vQ34_63) : Nodes.pack (Q.drop 32) 11946 54 3 4 0 = vQ34_32 :=
  Nodes.suffix (start := 32) (count := 4) (qQ34_36 next) pQ34_32

private noncomputable def vQ34_28 : Nat :=
  fastBlock! Q 11946 54 3 4 28 4 vQ34_32

private theorem pQ34_28 :
    Nodes.pack ((Q.drop 28).take 4) 11946 54 3 4 vQ34_32 = vQ34_28 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_28 (next : Nodes.pack (Q.drop 63) 11946 54 3 4 0 = vQ34_63) : Nodes.pack (Q.drop 28) 11946 54 3 4 0 = vQ34_28 :=
  Nodes.suffix (start := 28) (count := 4) (qQ34_32 next) pQ34_28

private noncomputable def vQ34_24 : Nat :=
  fastBlock! Q 11946 54 3 4 24 4 vQ34_28

private theorem pQ34_24 :
    Nodes.pack ((Q.drop 24).take 4) 11946 54 3 4 vQ34_28 = vQ34_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_24 (next : Nodes.pack (Q.drop 63) 11946 54 3 4 0 = vQ34_63) : Nodes.pack (Q.drop 24) 11946 54 3 4 0 = vQ34_24 :=
  Nodes.suffix (start := 24) (count := 4) (qQ34_28 next) pQ34_24

private noncomputable def vQ34_20 : Nat :=
  fastBlock! Q 11946 54 3 4 20 4 vQ34_24

private theorem pQ34_20 :
    Nodes.pack ((Q.drop 20).take 4) 11946 54 3 4 vQ34_24 = vQ34_20 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_20 (next : Nodes.pack (Q.drop 63) 11946 54 3 4 0 = vQ34_63) : Nodes.pack (Q.drop 20) 11946 54 3 4 0 = vQ34_20 :=
  Nodes.suffix (start := 20) (count := 4) (qQ34_24 next) pQ34_20

private noncomputable def vQ34_16 : Nat :=
  fastBlock! Q 11946 54 3 4 16 4 vQ34_20

private theorem pQ34_16 :
    Nodes.pack ((Q.drop 16).take 4) 11946 54 3 4 vQ34_20 = vQ34_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_16 (next : Nodes.pack (Q.drop 63) 11946 54 3 4 0 = vQ34_63) : Nodes.pack (Q.drop 16) 11946 54 3 4 0 = vQ34_16 :=
  Nodes.suffix (start := 16) (count := 4) (qQ34_20 next) pQ34_16

private noncomputable def vQ34_12 : Nat :=
  fastBlock! Q 11946 54 3 4 12 4 vQ34_16

private theorem pQ34_12 :
    Nodes.pack ((Q.drop 12).take 4) 11946 54 3 4 vQ34_16 = vQ34_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_12 (next : Nodes.pack (Q.drop 63) 11946 54 3 4 0 = vQ34_63) : Nodes.pack (Q.drop 12) 11946 54 3 4 0 = vQ34_12 :=
  Nodes.suffix (start := 12) (count := 4) (qQ34_16 next) pQ34_12

private noncomputable def vQ34_8 : Nat :=
  fastBlock! Q 11946 54 3 4 8 4 vQ34_12

private theorem pQ34_8 :
    Nodes.pack ((Q.drop 8).take 4) 11946 54 3 4 vQ34_12 = vQ34_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_8 (next : Nodes.pack (Q.drop 63) 11946 54 3 4 0 = vQ34_63) : Nodes.pack (Q.drop 8) 11946 54 3 4 0 = vQ34_8 :=
  Nodes.suffix (start := 8) (count := 4) (qQ34_12 next) pQ34_8

private noncomputable def vQ34_4 : Nat :=
  fastBlock! Q 11946 54 3 4 4 4 vQ34_8

private theorem pQ34_4 :
    Nodes.pack ((Q.drop 4).take 4) 11946 54 3 4 vQ34_8 = vQ34_4 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_4 (next : Nodes.pack (Q.drop 63) 11946 54 3 4 0 = vQ34_63) : Nodes.pack (Q.drop 4) 11946 54 3 4 0 = vQ34_4 :=
  Nodes.suffix (start := 4) (count := 4) (qQ34_8 next) pQ34_4

private theorem pQ34_0 :
    Nodes.pack (Q.take 4) 11946 54 3 4 vQ34_4 = vQ34_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ34_0 (next : Nodes.pack (Q.drop 63) 11946 54 3 4 0 = vQ34_63) : Nodes.pack Q 11946 54 3 4 0 = vQ34_0 :=
  Nodes.first (count := 4) (qQ34_4 next) pQ34_0

end Erdos699.Peaks.Eight.Ord0162.P188
