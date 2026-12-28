module

public import Erdos699.EightOrd0162Poly188BR3T4PEdges

/-!
# Rows 0 through 62 for form B, table P, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP34_60 : Nat :=
  fastBlock! P 11946 54 3 4 60 3 vP34_63

private theorem pP34_60 :
    Nodes.pack ((P.drop 60).take 3) 11946 54 3 4 vP34_63 = vP34_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_60 (next : Nodes.pack (P.drop 63) 11946 54 3 4 0 = vP34_63) : Nodes.pack (P.drop 60) 11946 54 3 4 0 = vP34_60 :=
  Nodes.suffix (start := 60) (count := 3) next pP34_60

private noncomputable def vP34_56 : Nat :=
  fastBlock! P 11946 54 3 4 56 4 vP34_60

private theorem pP34_56 :
    Nodes.pack ((P.drop 56).take 4) 11946 54 3 4 vP34_60 = vP34_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_56 (next : Nodes.pack (P.drop 63) 11946 54 3 4 0 = vP34_63) : Nodes.pack (P.drop 56) 11946 54 3 4 0 = vP34_56 :=
  Nodes.suffix (start := 56) (count := 4) (qP34_60 next) pP34_56

private noncomputable def vP34_52 : Nat :=
  fastBlock! P 11946 54 3 4 52 4 vP34_56

private theorem pP34_52 :
    Nodes.pack ((P.drop 52).take 4) 11946 54 3 4 vP34_56 = vP34_52 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_52 (next : Nodes.pack (P.drop 63) 11946 54 3 4 0 = vP34_63) : Nodes.pack (P.drop 52) 11946 54 3 4 0 = vP34_52 :=
  Nodes.suffix (start := 52) (count := 4) (qP34_56 next) pP34_52

private noncomputable def vP34_48 : Nat :=
  fastBlock! P 11946 54 3 4 48 4 vP34_52

private theorem pP34_48 :
    Nodes.pack ((P.drop 48).take 4) 11946 54 3 4 vP34_52 = vP34_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_48 (next : Nodes.pack (P.drop 63) 11946 54 3 4 0 = vP34_63) : Nodes.pack (P.drop 48) 11946 54 3 4 0 = vP34_48 :=
  Nodes.suffix (start := 48) (count := 4) (qP34_52 next) pP34_48

private noncomputable def vP34_44 : Nat :=
  fastBlock! P 11946 54 3 4 44 4 vP34_48

private theorem pP34_44 :
    Nodes.pack ((P.drop 44).take 4) 11946 54 3 4 vP34_48 = vP34_44 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_44 (next : Nodes.pack (P.drop 63) 11946 54 3 4 0 = vP34_63) : Nodes.pack (P.drop 44) 11946 54 3 4 0 = vP34_44 :=
  Nodes.suffix (start := 44) (count := 4) (qP34_48 next) pP34_44

private noncomputable def vP34_40 : Nat :=
  fastBlock! P 11946 54 3 4 40 4 vP34_44

private theorem pP34_40 :
    Nodes.pack ((P.drop 40).take 4) 11946 54 3 4 vP34_44 = vP34_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_40 (next : Nodes.pack (P.drop 63) 11946 54 3 4 0 = vP34_63) : Nodes.pack (P.drop 40) 11946 54 3 4 0 = vP34_40 :=
  Nodes.suffix (start := 40) (count := 4) (qP34_44 next) pP34_40

private noncomputable def vP34_36 : Nat :=
  fastBlock! P 11946 54 3 4 36 4 vP34_40

private theorem pP34_36 :
    Nodes.pack ((P.drop 36).take 4) 11946 54 3 4 vP34_40 = vP34_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_36 (next : Nodes.pack (P.drop 63) 11946 54 3 4 0 = vP34_63) : Nodes.pack (P.drop 36) 11946 54 3 4 0 = vP34_36 :=
  Nodes.suffix (start := 36) (count := 4) (qP34_40 next) pP34_36

private noncomputable def vP34_32 : Nat :=
  fastBlock! P 11946 54 3 4 32 4 vP34_36

private theorem pP34_32 :
    Nodes.pack ((P.drop 32).take 4) 11946 54 3 4 vP34_36 = vP34_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_32 (next : Nodes.pack (P.drop 63) 11946 54 3 4 0 = vP34_63) : Nodes.pack (P.drop 32) 11946 54 3 4 0 = vP34_32 :=
  Nodes.suffix (start := 32) (count := 4) (qP34_36 next) pP34_32

private noncomputable def vP34_28 : Nat :=
  fastBlock! P 11946 54 3 4 28 4 vP34_32

private theorem pP34_28 :
    Nodes.pack ((P.drop 28).take 4) 11946 54 3 4 vP34_32 = vP34_28 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_28 (next : Nodes.pack (P.drop 63) 11946 54 3 4 0 = vP34_63) : Nodes.pack (P.drop 28) 11946 54 3 4 0 = vP34_28 :=
  Nodes.suffix (start := 28) (count := 4) (qP34_32 next) pP34_28

private noncomputable def vP34_24 : Nat :=
  fastBlock! P 11946 54 3 4 24 4 vP34_28

private theorem pP34_24 :
    Nodes.pack ((P.drop 24).take 4) 11946 54 3 4 vP34_28 = vP34_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_24 (next : Nodes.pack (P.drop 63) 11946 54 3 4 0 = vP34_63) : Nodes.pack (P.drop 24) 11946 54 3 4 0 = vP34_24 :=
  Nodes.suffix (start := 24) (count := 4) (qP34_28 next) pP34_24

private noncomputable def vP34_20 : Nat :=
  fastBlock! P 11946 54 3 4 20 4 vP34_24

private theorem pP34_20 :
    Nodes.pack ((P.drop 20).take 4) 11946 54 3 4 vP34_24 = vP34_20 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_20 (next : Nodes.pack (P.drop 63) 11946 54 3 4 0 = vP34_63) : Nodes.pack (P.drop 20) 11946 54 3 4 0 = vP34_20 :=
  Nodes.suffix (start := 20) (count := 4) (qP34_24 next) pP34_20

private noncomputable def vP34_16 : Nat :=
  fastBlock! P 11946 54 3 4 16 4 vP34_20

private theorem pP34_16 :
    Nodes.pack ((P.drop 16).take 4) 11946 54 3 4 vP34_20 = vP34_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_16 (next : Nodes.pack (P.drop 63) 11946 54 3 4 0 = vP34_63) : Nodes.pack (P.drop 16) 11946 54 3 4 0 = vP34_16 :=
  Nodes.suffix (start := 16) (count := 4) (qP34_20 next) pP34_16

private noncomputable def vP34_12 : Nat :=
  fastBlock! P 11946 54 3 4 12 4 vP34_16

private theorem pP34_12 :
    Nodes.pack ((P.drop 12).take 4) 11946 54 3 4 vP34_16 = vP34_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_12 (next : Nodes.pack (P.drop 63) 11946 54 3 4 0 = vP34_63) : Nodes.pack (P.drop 12) 11946 54 3 4 0 = vP34_12 :=
  Nodes.suffix (start := 12) (count := 4) (qP34_16 next) pP34_12

private noncomputable def vP34_8 : Nat :=
  fastBlock! P 11946 54 3 4 8 4 vP34_12

private theorem pP34_8 :
    Nodes.pack ((P.drop 8).take 4) 11946 54 3 4 vP34_12 = vP34_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_8 (next : Nodes.pack (P.drop 63) 11946 54 3 4 0 = vP34_63) : Nodes.pack (P.drop 8) 11946 54 3 4 0 = vP34_8 :=
  Nodes.suffix (start := 8) (count := 4) (qP34_12 next) pP34_8

private noncomputable def vP34_4 : Nat :=
  fastBlock! P 11946 54 3 4 4 4 vP34_8

private theorem pP34_4 :
    Nodes.pack ((P.drop 4).take 4) 11946 54 3 4 vP34_8 = vP34_4 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_4 (next : Nodes.pack (P.drop 63) 11946 54 3 4 0 = vP34_63) : Nodes.pack (P.drop 4) 11946 54 3 4 0 = vP34_4 :=
  Nodes.suffix (start := 4) (count := 4) (qP34_8 next) pP34_4

private theorem pP34_0 :
    Nodes.pack (P.take 4) 11946 54 3 4 vP34_4 = vP34_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP34_0 (next : Nodes.pack (P.drop 63) 11946 54 3 4 0 = vP34_63) : Nodes.pack P 11946 54 3 4 0 = vP34_0 :=
  Nodes.first (count := 4) (qP34_4 next) pP34_0

end Erdos699.Peaks.Eight.Ord0162.P188
