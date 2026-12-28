module

public import Erdos699.EightOrd0162Poly188BR1T2PEdges

/-!
# Rows 0 through 62 for form B, table P, point (1, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP12_60 : Nat :=
  fastBlock! P 11946 47 1 2 60 3 vP12_63

private theorem pP12_60 :
    Nodes.pack ((P.drop 60).take 3) 11946 47 1 2 vP12_63 = vP12_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_60 (next : Nodes.pack (P.drop 63) 11946 47 1 2 0 = vP12_63) : Nodes.pack (P.drop 60) 11946 47 1 2 0 = vP12_60 :=
  Nodes.suffix (start := 60) (count := 3) next pP12_60

private noncomputable def vP12_56 : Nat :=
  fastBlock! P 11946 47 1 2 56 4 vP12_60

private theorem pP12_56 :
    Nodes.pack ((P.drop 56).take 4) 11946 47 1 2 vP12_60 = vP12_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_56 (next : Nodes.pack (P.drop 63) 11946 47 1 2 0 = vP12_63) : Nodes.pack (P.drop 56) 11946 47 1 2 0 = vP12_56 :=
  Nodes.suffix (start := 56) (count := 4) (qP12_60 next) pP12_56

private noncomputable def vP12_52 : Nat :=
  fastBlock! P 11946 47 1 2 52 4 vP12_56

private theorem pP12_52 :
    Nodes.pack ((P.drop 52).take 4) 11946 47 1 2 vP12_56 = vP12_52 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_52 (next : Nodes.pack (P.drop 63) 11946 47 1 2 0 = vP12_63) : Nodes.pack (P.drop 52) 11946 47 1 2 0 = vP12_52 :=
  Nodes.suffix (start := 52) (count := 4) (qP12_56 next) pP12_52

private noncomputable def vP12_48 : Nat :=
  fastBlock! P 11946 47 1 2 48 4 vP12_52

private theorem pP12_48 :
    Nodes.pack ((P.drop 48).take 4) 11946 47 1 2 vP12_52 = vP12_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_48 (next : Nodes.pack (P.drop 63) 11946 47 1 2 0 = vP12_63) : Nodes.pack (P.drop 48) 11946 47 1 2 0 = vP12_48 :=
  Nodes.suffix (start := 48) (count := 4) (qP12_52 next) pP12_48

private noncomputable def vP12_44 : Nat :=
  fastBlock! P 11946 47 1 2 44 4 vP12_48

private theorem pP12_44 :
    Nodes.pack ((P.drop 44).take 4) 11946 47 1 2 vP12_48 = vP12_44 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_44 (next : Nodes.pack (P.drop 63) 11946 47 1 2 0 = vP12_63) : Nodes.pack (P.drop 44) 11946 47 1 2 0 = vP12_44 :=
  Nodes.suffix (start := 44) (count := 4) (qP12_48 next) pP12_44

private noncomputable def vP12_40 : Nat :=
  fastBlock! P 11946 47 1 2 40 4 vP12_44

private theorem pP12_40 :
    Nodes.pack ((P.drop 40).take 4) 11946 47 1 2 vP12_44 = vP12_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_40 (next : Nodes.pack (P.drop 63) 11946 47 1 2 0 = vP12_63) : Nodes.pack (P.drop 40) 11946 47 1 2 0 = vP12_40 :=
  Nodes.suffix (start := 40) (count := 4) (qP12_44 next) pP12_40

private noncomputable def vP12_36 : Nat :=
  fastBlock! P 11946 47 1 2 36 4 vP12_40

private theorem pP12_36 :
    Nodes.pack ((P.drop 36).take 4) 11946 47 1 2 vP12_40 = vP12_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_36 (next : Nodes.pack (P.drop 63) 11946 47 1 2 0 = vP12_63) : Nodes.pack (P.drop 36) 11946 47 1 2 0 = vP12_36 :=
  Nodes.suffix (start := 36) (count := 4) (qP12_40 next) pP12_36

private noncomputable def vP12_32 : Nat :=
  fastBlock! P 11946 47 1 2 32 4 vP12_36

private theorem pP12_32 :
    Nodes.pack ((P.drop 32).take 4) 11946 47 1 2 vP12_36 = vP12_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_32 (next : Nodes.pack (P.drop 63) 11946 47 1 2 0 = vP12_63) : Nodes.pack (P.drop 32) 11946 47 1 2 0 = vP12_32 :=
  Nodes.suffix (start := 32) (count := 4) (qP12_36 next) pP12_32

private noncomputable def vP12_28 : Nat :=
  fastBlock! P 11946 47 1 2 28 4 vP12_32

private theorem pP12_28 :
    Nodes.pack ((P.drop 28).take 4) 11946 47 1 2 vP12_32 = vP12_28 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_28 (next : Nodes.pack (P.drop 63) 11946 47 1 2 0 = vP12_63) : Nodes.pack (P.drop 28) 11946 47 1 2 0 = vP12_28 :=
  Nodes.suffix (start := 28) (count := 4) (qP12_32 next) pP12_28

private noncomputable def vP12_24 : Nat :=
  fastBlock! P 11946 47 1 2 24 4 vP12_28

private theorem pP12_24 :
    Nodes.pack ((P.drop 24).take 4) 11946 47 1 2 vP12_28 = vP12_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_24 (next : Nodes.pack (P.drop 63) 11946 47 1 2 0 = vP12_63) : Nodes.pack (P.drop 24) 11946 47 1 2 0 = vP12_24 :=
  Nodes.suffix (start := 24) (count := 4) (qP12_28 next) pP12_24

private noncomputable def vP12_20 : Nat :=
  fastBlock! P 11946 47 1 2 20 4 vP12_24

private theorem pP12_20 :
    Nodes.pack ((P.drop 20).take 4) 11946 47 1 2 vP12_24 = vP12_20 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_20 (next : Nodes.pack (P.drop 63) 11946 47 1 2 0 = vP12_63) : Nodes.pack (P.drop 20) 11946 47 1 2 0 = vP12_20 :=
  Nodes.suffix (start := 20) (count := 4) (qP12_24 next) pP12_20

private noncomputable def vP12_16 : Nat :=
  fastBlock! P 11946 47 1 2 16 4 vP12_20

private theorem pP12_16 :
    Nodes.pack ((P.drop 16).take 4) 11946 47 1 2 vP12_20 = vP12_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_16 (next : Nodes.pack (P.drop 63) 11946 47 1 2 0 = vP12_63) : Nodes.pack (P.drop 16) 11946 47 1 2 0 = vP12_16 :=
  Nodes.suffix (start := 16) (count := 4) (qP12_20 next) pP12_16

private noncomputable def vP12_12 : Nat :=
  fastBlock! P 11946 47 1 2 12 4 vP12_16

private theorem pP12_12 :
    Nodes.pack ((P.drop 12).take 4) 11946 47 1 2 vP12_16 = vP12_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_12 (next : Nodes.pack (P.drop 63) 11946 47 1 2 0 = vP12_63) : Nodes.pack (P.drop 12) 11946 47 1 2 0 = vP12_12 :=
  Nodes.suffix (start := 12) (count := 4) (qP12_16 next) pP12_12

private noncomputable def vP12_8 : Nat :=
  fastBlock! P 11946 47 1 2 8 4 vP12_12

private theorem pP12_8 :
    Nodes.pack ((P.drop 8).take 4) 11946 47 1 2 vP12_12 = vP12_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_8 (next : Nodes.pack (P.drop 63) 11946 47 1 2 0 = vP12_63) : Nodes.pack (P.drop 8) 11946 47 1 2 0 = vP12_8 :=
  Nodes.suffix (start := 8) (count := 4) (qP12_12 next) pP12_8

private noncomputable def vP12_4 : Nat :=
  fastBlock! P 11946 47 1 2 4 4 vP12_8

private theorem pP12_4 :
    Nodes.pack ((P.drop 4).take 4) 11946 47 1 2 vP12_8 = vP12_4 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_4 (next : Nodes.pack (P.drop 63) 11946 47 1 2 0 = vP12_63) : Nodes.pack (P.drop 4) 11946 47 1 2 0 = vP12_4 :=
  Nodes.suffix (start := 4) (count := 4) (qP12_8 next) pP12_4

private theorem pP12_0 :
    Nodes.pack (P.take 4) 11946 47 1 2 vP12_4 = vP12_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP12_0 (next : Nodes.pack (P.drop 63) 11946 47 1 2 0 = vP12_63) : Nodes.pack P 11946 47 1 2 0 = vP12_0 :=
  Nodes.first (count := 4) (qP12_4 next) pP12_0

end Erdos699.Peaks.Eight.Ord0162.P188
