module

public import Erdos699.EightOrd0162Poly188BR0T3PEdges

/-!
# Rows 0 through 62 for form B, table P, point (0, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP03_60 : Nat :=
  fastBlock! P 11946 47 0 3 60 3 vP03_63

private theorem pP03_60 :
    Nodes.pack ((P.drop 60).take 3) 11946 47 0 3 vP03_63 = vP03_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_60 (next : Nodes.pack (P.drop 63) 11946 47 0 3 0 = vP03_63) : Nodes.pack (P.drop 60) 11946 47 0 3 0 = vP03_60 :=
  Nodes.suffix (start := 60) (count := 3) next pP03_60

private noncomputable def vP03_56 : Nat :=
  fastBlock! P 11946 47 0 3 56 4 vP03_60

private theorem pP03_56 :
    Nodes.pack ((P.drop 56).take 4) 11946 47 0 3 vP03_60 = vP03_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_56 (next : Nodes.pack (P.drop 63) 11946 47 0 3 0 = vP03_63) : Nodes.pack (P.drop 56) 11946 47 0 3 0 = vP03_56 :=
  Nodes.suffix (start := 56) (count := 4) (qP03_60 next) pP03_56

private noncomputable def vP03_52 : Nat :=
  fastBlock! P 11946 47 0 3 52 4 vP03_56

private theorem pP03_52 :
    Nodes.pack ((P.drop 52).take 4) 11946 47 0 3 vP03_56 = vP03_52 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_52 (next : Nodes.pack (P.drop 63) 11946 47 0 3 0 = vP03_63) : Nodes.pack (P.drop 52) 11946 47 0 3 0 = vP03_52 :=
  Nodes.suffix (start := 52) (count := 4) (qP03_56 next) pP03_52

private noncomputable def vP03_48 : Nat :=
  fastBlock! P 11946 47 0 3 48 4 vP03_52

private theorem pP03_48 :
    Nodes.pack ((P.drop 48).take 4) 11946 47 0 3 vP03_52 = vP03_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_48 (next : Nodes.pack (P.drop 63) 11946 47 0 3 0 = vP03_63) : Nodes.pack (P.drop 48) 11946 47 0 3 0 = vP03_48 :=
  Nodes.suffix (start := 48) (count := 4) (qP03_52 next) pP03_48

private noncomputable def vP03_44 : Nat :=
  fastBlock! P 11946 47 0 3 44 4 vP03_48

private theorem pP03_44 :
    Nodes.pack ((P.drop 44).take 4) 11946 47 0 3 vP03_48 = vP03_44 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_44 (next : Nodes.pack (P.drop 63) 11946 47 0 3 0 = vP03_63) : Nodes.pack (P.drop 44) 11946 47 0 3 0 = vP03_44 :=
  Nodes.suffix (start := 44) (count := 4) (qP03_48 next) pP03_44

private noncomputable def vP03_40 : Nat :=
  fastBlock! P 11946 47 0 3 40 4 vP03_44

private theorem pP03_40 :
    Nodes.pack ((P.drop 40).take 4) 11946 47 0 3 vP03_44 = vP03_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_40 (next : Nodes.pack (P.drop 63) 11946 47 0 3 0 = vP03_63) : Nodes.pack (P.drop 40) 11946 47 0 3 0 = vP03_40 :=
  Nodes.suffix (start := 40) (count := 4) (qP03_44 next) pP03_40

private noncomputable def vP03_36 : Nat :=
  fastBlock! P 11946 47 0 3 36 4 vP03_40

private theorem pP03_36 :
    Nodes.pack ((P.drop 36).take 4) 11946 47 0 3 vP03_40 = vP03_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_36 (next : Nodes.pack (P.drop 63) 11946 47 0 3 0 = vP03_63) : Nodes.pack (P.drop 36) 11946 47 0 3 0 = vP03_36 :=
  Nodes.suffix (start := 36) (count := 4) (qP03_40 next) pP03_36

private noncomputable def vP03_32 : Nat :=
  fastBlock! P 11946 47 0 3 32 4 vP03_36

private theorem pP03_32 :
    Nodes.pack ((P.drop 32).take 4) 11946 47 0 3 vP03_36 = vP03_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_32 (next : Nodes.pack (P.drop 63) 11946 47 0 3 0 = vP03_63) : Nodes.pack (P.drop 32) 11946 47 0 3 0 = vP03_32 :=
  Nodes.suffix (start := 32) (count := 4) (qP03_36 next) pP03_32

private noncomputable def vP03_28 : Nat :=
  fastBlock! P 11946 47 0 3 28 4 vP03_32

private theorem pP03_28 :
    Nodes.pack ((P.drop 28).take 4) 11946 47 0 3 vP03_32 = vP03_28 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_28 (next : Nodes.pack (P.drop 63) 11946 47 0 3 0 = vP03_63) : Nodes.pack (P.drop 28) 11946 47 0 3 0 = vP03_28 :=
  Nodes.suffix (start := 28) (count := 4) (qP03_32 next) pP03_28

private noncomputable def vP03_24 : Nat :=
  fastBlock! P 11946 47 0 3 24 4 vP03_28

private theorem pP03_24 :
    Nodes.pack ((P.drop 24).take 4) 11946 47 0 3 vP03_28 = vP03_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_24 (next : Nodes.pack (P.drop 63) 11946 47 0 3 0 = vP03_63) : Nodes.pack (P.drop 24) 11946 47 0 3 0 = vP03_24 :=
  Nodes.suffix (start := 24) (count := 4) (qP03_28 next) pP03_24

private noncomputable def vP03_20 : Nat :=
  fastBlock! P 11946 47 0 3 20 4 vP03_24

private theorem pP03_20 :
    Nodes.pack ((P.drop 20).take 4) 11946 47 0 3 vP03_24 = vP03_20 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_20 (next : Nodes.pack (P.drop 63) 11946 47 0 3 0 = vP03_63) : Nodes.pack (P.drop 20) 11946 47 0 3 0 = vP03_20 :=
  Nodes.suffix (start := 20) (count := 4) (qP03_24 next) pP03_20

private noncomputable def vP03_16 : Nat :=
  fastBlock! P 11946 47 0 3 16 4 vP03_20

private theorem pP03_16 :
    Nodes.pack ((P.drop 16).take 4) 11946 47 0 3 vP03_20 = vP03_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_16 (next : Nodes.pack (P.drop 63) 11946 47 0 3 0 = vP03_63) : Nodes.pack (P.drop 16) 11946 47 0 3 0 = vP03_16 :=
  Nodes.suffix (start := 16) (count := 4) (qP03_20 next) pP03_16

private noncomputable def vP03_12 : Nat :=
  fastBlock! P 11946 47 0 3 12 4 vP03_16

private theorem pP03_12 :
    Nodes.pack ((P.drop 12).take 4) 11946 47 0 3 vP03_16 = vP03_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_12 (next : Nodes.pack (P.drop 63) 11946 47 0 3 0 = vP03_63) : Nodes.pack (P.drop 12) 11946 47 0 3 0 = vP03_12 :=
  Nodes.suffix (start := 12) (count := 4) (qP03_16 next) pP03_12

private noncomputable def vP03_8 : Nat :=
  fastBlock! P 11946 47 0 3 8 4 vP03_12

private theorem pP03_8 :
    Nodes.pack ((P.drop 8).take 4) 11946 47 0 3 vP03_12 = vP03_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_8 (next : Nodes.pack (P.drop 63) 11946 47 0 3 0 = vP03_63) : Nodes.pack (P.drop 8) 11946 47 0 3 0 = vP03_8 :=
  Nodes.suffix (start := 8) (count := 4) (qP03_12 next) pP03_8

private noncomputable def vP03_4 : Nat :=
  fastBlock! P 11946 47 0 3 4 4 vP03_8

private theorem pP03_4 :
    Nodes.pack ((P.drop 4).take 4) 11946 47 0 3 vP03_8 = vP03_4 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_4 (next : Nodes.pack (P.drop 63) 11946 47 0 3 0 = vP03_63) : Nodes.pack (P.drop 4) 11946 47 0 3 0 = vP03_4 :=
  Nodes.suffix (start := 4) (count := 4) (qP03_8 next) pP03_4

private theorem pP03_0 :
    Nodes.pack (P.take 4) 11946 47 0 3 vP03_4 = vP03_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP03_0 (next : Nodes.pack (P.drop 63) 11946 47 0 3 0 = vP03_63) : Nodes.pack P 11946 47 0 3 0 = vP03_0 :=
  Nodes.first (count := 4) (qP03_4 next) pP03_0

end Erdos699.Peaks.Eight.Ord0162.P188
