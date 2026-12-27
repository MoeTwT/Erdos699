module

public import Erdos699.EightOrd6210Poly142BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 3 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord6210.P142
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP30_136 : Nat :=
  sevenBlock! P 4419 36 3 0 136 7 0

private theorem qP30_136 : Dense.pack (P.drop 136) 4419 36 3 0 0 = vP30_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP30_128 : Nat :=
  sevenBlock! P 4419 36 3 0 128 8 vP30_136

private theorem pP30_128 :
    Dense.pack ((P.drop 128).take 8) 4419 36 3 0 vP30_136 = vP30_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_128 : Dense.pack (P.drop 128) 4419 36 3 0 0 = vP30_128 :=
  Dense.suffix (start := 128) (count := 8) qP30_136 pP30_128

private noncomputable def vP30_120 : Nat :=
  sevenBlock! P 4419 36 3 0 120 8 vP30_128

private theorem pP30_120 :
    Dense.pack ((P.drop 120).take 8) 4419 36 3 0 vP30_128 = vP30_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_120 : Dense.pack (P.drop 120) 4419 36 3 0 0 = vP30_120 :=
  Dense.suffix (start := 120) (count := 8) qP30_128 pP30_120

private noncomputable def vP30_112 : Nat :=
  sevenBlock! P 4419 36 3 0 112 8 vP30_120

private theorem pP30_112 :
    Dense.pack ((P.drop 112).take 8) 4419 36 3 0 vP30_120 = vP30_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_112 : Dense.pack (P.drop 112) 4419 36 3 0 0 = vP30_112 :=
  Dense.suffix (start := 112) (count := 8) qP30_120 pP30_112

private noncomputable def vP30_104 : Nat :=
  sevenBlock! P 4419 36 3 0 104 8 vP30_112

private theorem pP30_104 :
    Dense.pack ((P.drop 104).take 8) 4419 36 3 0 vP30_112 = vP30_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_104 : Dense.pack (P.drop 104) 4419 36 3 0 0 = vP30_104 :=
  Dense.suffix (start := 104) (count := 8) qP30_112 pP30_104

private noncomputable def vP30_96 : Nat :=
  sevenBlock! P 4419 36 3 0 96 8 vP30_104

private theorem pP30_96 :
    Dense.pack ((P.drop 96).take 8) 4419 36 3 0 vP30_104 = vP30_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_96 : Dense.pack (P.drop 96) 4419 36 3 0 0 = vP30_96 :=
  Dense.suffix (start := 96) (count := 8) qP30_104 pP30_96

private noncomputable def vP30_88 : Nat :=
  sevenBlock! P 4419 36 3 0 88 8 vP30_96

private theorem pP30_88 :
    Dense.pack ((P.drop 88).take 8) 4419 36 3 0 vP30_96 = vP30_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_88 : Dense.pack (P.drop 88) 4419 36 3 0 0 = vP30_88 :=
  Dense.suffix (start := 88) (count := 8) qP30_96 pP30_88

private noncomputable def vP30_80 : Nat :=
  sevenBlock! P 4419 36 3 0 80 8 vP30_88

private theorem pP30_80 :
    Dense.pack ((P.drop 80).take 8) 4419 36 3 0 vP30_88 = vP30_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_80 : Dense.pack (P.drop 80) 4419 36 3 0 0 = vP30_80 :=
  Dense.suffix (start := 80) (count := 8) qP30_88 pP30_80

private noncomputable def vP30_72 : Nat :=
  sevenBlock! P 4419 36 3 0 72 8 vP30_80

private theorem pP30_72 :
    Dense.pack ((P.drop 72).take 8) 4419 36 3 0 vP30_80 = vP30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_72 : Dense.pack (P.drop 72) 4419 36 3 0 0 = vP30_72 :=
  Dense.suffix (start := 72) (count := 8) qP30_80 pP30_72

private noncomputable def vP30_64 : Nat :=
  sevenBlock! P 4419 36 3 0 64 8 vP30_72

private theorem pP30_64 :
    Dense.pack ((P.drop 64).take 8) 4419 36 3 0 vP30_72 = vP30_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_64 : Dense.pack (P.drop 64) 4419 36 3 0 0 = vP30_64 :=
  Dense.suffix (start := 64) (count := 8) qP30_72 pP30_64

private noncomputable def vP30_56 : Nat :=
  sevenBlock! P 4419 36 3 0 56 8 vP30_64

private theorem pP30_56 :
    Dense.pack ((P.drop 56).take 8) 4419 36 3 0 vP30_64 = vP30_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_56 : Dense.pack (P.drop 56) 4419 36 3 0 0 = vP30_56 :=
  Dense.suffix (start := 56) (count := 8) qP30_64 pP30_56

private noncomputable def vP30_48 : Nat :=
  sevenBlock! P 4419 36 3 0 48 8 vP30_56

private theorem pP30_48 :
    Dense.pack ((P.drop 48).take 8) 4419 36 3 0 vP30_56 = vP30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_48 : Dense.pack (P.drop 48) 4419 36 3 0 0 = vP30_48 :=
  Dense.suffix (start := 48) (count := 8) qP30_56 pP30_48

private noncomputable def vP30_40 : Nat :=
  sevenBlock! P 4419 36 3 0 40 8 vP30_48

private theorem pP30_40 :
    Dense.pack ((P.drop 40).take 8) 4419 36 3 0 vP30_48 = vP30_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_40 : Dense.pack (P.drop 40) 4419 36 3 0 0 = vP30_40 :=
  Dense.suffix (start := 40) (count := 8) qP30_48 pP30_40

private noncomputable def vP30_32 : Nat :=
  sevenBlock! P 4419 36 3 0 32 8 vP30_40

private theorem pP30_32 :
    Dense.pack ((P.drop 32).take 8) 4419 36 3 0 vP30_40 = vP30_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_32 : Dense.pack (P.drop 32) 4419 36 3 0 0 = vP30_32 :=
  Dense.suffix (start := 32) (count := 8) qP30_40 pP30_32

private noncomputable def vP30_24 : Nat :=
  sevenBlock! P 4419 36 3 0 24 8 vP30_32

private theorem pP30_24 :
    Dense.pack ((P.drop 24).take 8) 4419 36 3 0 vP30_32 = vP30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_24 : Dense.pack (P.drop 24) 4419 36 3 0 0 = vP30_24 :=
  Dense.suffix (start := 24) (count := 8) qP30_32 pP30_24

private noncomputable def vP30_16 : Nat :=
  sevenBlock! P 4419 36 3 0 16 8 vP30_24

private theorem pP30_16 :
    Dense.pack ((P.drop 16).take 8) 4419 36 3 0 vP30_24 = vP30_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_16 : Dense.pack (P.drop 16) 4419 36 3 0 0 = vP30_16 :=
  Dense.suffix (start := 16) (count := 8) qP30_24 pP30_16

private noncomputable def vP30_8 : Nat :=
  sevenBlock! P 4419 36 3 0 8 8 vP30_16

private theorem pP30_8 :
    Dense.pack ((P.drop 8).take 8) 4419 36 3 0 vP30_16 = vP30_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_8 : Dense.pack (P.drop 8) 4419 36 3 0 0 = vP30_8 :=
  Dense.suffix (start := 8) (count := 8) qP30_16 pP30_8

private noncomputable def result30 : Nat :=
  sevenBlock! P 4419 36 3 0 0 8 vP30_8

private theorem pP30_0 :
    Dense.pack (P.take 8) 4419 36 3 0 vP30_8 = result30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_0 : Dense.pack P 4419 36 3 0 0 = result30 :=
  Dense.first (count := 8) qP30_8 pP30_0

private noncomputable def vQ30_136 : Nat :=
  sevenBlock! Q 4419 36 3 0 136 7 0

private theorem qQ30_136 : Dense.pack (Q.drop 136) 4419 36 3 0 0 = vQ30_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ30_128 : Nat :=
  sevenBlock! Q 4419 36 3 0 128 8 vQ30_136

private theorem pQ30_128 :
    Dense.pack ((Q.drop 128).take 8) 4419 36 3 0 vQ30_136 = vQ30_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_128 : Dense.pack (Q.drop 128) 4419 36 3 0 0 = vQ30_128 :=
  Dense.suffix (start := 128) (count := 8) qQ30_136 pQ30_128

private noncomputable def vQ30_120 : Nat :=
  sevenBlock! Q 4419 36 3 0 120 8 vQ30_128

private theorem pQ30_120 :
    Dense.pack ((Q.drop 120).take 8) 4419 36 3 0 vQ30_128 = vQ30_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_120 : Dense.pack (Q.drop 120) 4419 36 3 0 0 = vQ30_120 :=
  Dense.suffix (start := 120) (count := 8) qQ30_128 pQ30_120

private noncomputable def vQ30_112 : Nat :=
  sevenBlock! Q 4419 36 3 0 112 8 vQ30_120

private theorem pQ30_112 :
    Dense.pack ((Q.drop 112).take 8) 4419 36 3 0 vQ30_120 = vQ30_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_112 : Dense.pack (Q.drop 112) 4419 36 3 0 0 = vQ30_112 :=
  Dense.suffix (start := 112) (count := 8) qQ30_120 pQ30_112

private noncomputable def vQ30_104 : Nat :=
  sevenBlock! Q 4419 36 3 0 104 8 vQ30_112

private theorem pQ30_104 :
    Dense.pack ((Q.drop 104).take 8) 4419 36 3 0 vQ30_112 = vQ30_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_104 : Dense.pack (Q.drop 104) 4419 36 3 0 0 = vQ30_104 :=
  Dense.suffix (start := 104) (count := 8) qQ30_112 pQ30_104

private noncomputable def vQ30_96 : Nat :=
  sevenBlock! Q 4419 36 3 0 96 8 vQ30_104

private theorem pQ30_96 :
    Dense.pack ((Q.drop 96).take 8) 4419 36 3 0 vQ30_104 = vQ30_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_96 : Dense.pack (Q.drop 96) 4419 36 3 0 0 = vQ30_96 :=
  Dense.suffix (start := 96) (count := 8) qQ30_104 pQ30_96

private noncomputable def vQ30_88 : Nat :=
  sevenBlock! Q 4419 36 3 0 88 8 vQ30_96

private theorem pQ30_88 :
    Dense.pack ((Q.drop 88).take 8) 4419 36 3 0 vQ30_96 = vQ30_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_88 : Dense.pack (Q.drop 88) 4419 36 3 0 0 = vQ30_88 :=
  Dense.suffix (start := 88) (count := 8) qQ30_96 pQ30_88

private noncomputable def vQ30_80 : Nat :=
  sevenBlock! Q 4419 36 3 0 80 8 vQ30_88

private theorem pQ30_80 :
    Dense.pack ((Q.drop 80).take 8) 4419 36 3 0 vQ30_88 = vQ30_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_80 : Dense.pack (Q.drop 80) 4419 36 3 0 0 = vQ30_80 :=
  Dense.suffix (start := 80) (count := 8) qQ30_88 pQ30_80

private noncomputable def vQ30_72 : Nat :=
  sevenBlock! Q 4419 36 3 0 72 8 vQ30_80

private theorem pQ30_72 :
    Dense.pack ((Q.drop 72).take 8) 4419 36 3 0 vQ30_80 = vQ30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_72 : Dense.pack (Q.drop 72) 4419 36 3 0 0 = vQ30_72 :=
  Dense.suffix (start := 72) (count := 8) qQ30_80 pQ30_72

private noncomputable def vQ30_64 : Nat :=
  sevenBlock! Q 4419 36 3 0 64 8 vQ30_72

private theorem pQ30_64 :
    Dense.pack ((Q.drop 64).take 8) 4419 36 3 0 vQ30_72 = vQ30_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_64 : Dense.pack (Q.drop 64) 4419 36 3 0 0 = vQ30_64 :=
  Dense.suffix (start := 64) (count := 8) qQ30_72 pQ30_64

private noncomputable def vQ30_56 : Nat :=
  sevenBlock! Q 4419 36 3 0 56 8 vQ30_64

private theorem pQ30_56 :
    Dense.pack ((Q.drop 56).take 8) 4419 36 3 0 vQ30_64 = vQ30_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_56 : Dense.pack (Q.drop 56) 4419 36 3 0 0 = vQ30_56 :=
  Dense.suffix (start := 56) (count := 8) qQ30_64 pQ30_56

private noncomputable def vQ30_48 : Nat :=
  sevenBlock! Q 4419 36 3 0 48 8 vQ30_56

private theorem pQ30_48 :
    Dense.pack ((Q.drop 48).take 8) 4419 36 3 0 vQ30_56 = vQ30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_48 : Dense.pack (Q.drop 48) 4419 36 3 0 0 = vQ30_48 :=
  Dense.suffix (start := 48) (count := 8) qQ30_56 pQ30_48

private noncomputable def vQ30_40 : Nat :=
  sevenBlock! Q 4419 36 3 0 40 8 vQ30_48

private theorem pQ30_40 :
    Dense.pack ((Q.drop 40).take 8) 4419 36 3 0 vQ30_48 = vQ30_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_40 : Dense.pack (Q.drop 40) 4419 36 3 0 0 = vQ30_40 :=
  Dense.suffix (start := 40) (count := 8) qQ30_48 pQ30_40

private noncomputable def vQ30_32 : Nat :=
  sevenBlock! Q 4419 36 3 0 32 8 vQ30_40

private theorem pQ30_32 :
    Dense.pack ((Q.drop 32).take 8) 4419 36 3 0 vQ30_40 = vQ30_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_32 : Dense.pack (Q.drop 32) 4419 36 3 0 0 = vQ30_32 :=
  Dense.suffix (start := 32) (count := 8) qQ30_40 pQ30_32

private noncomputable def vQ30_24 : Nat :=
  sevenBlock! Q 4419 36 3 0 24 8 vQ30_32

private theorem pQ30_24 :
    Dense.pack ((Q.drop 24).take 8) 4419 36 3 0 vQ30_32 = vQ30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_24 : Dense.pack (Q.drop 24) 4419 36 3 0 0 = vQ30_24 :=
  Dense.suffix (start := 24) (count := 8) qQ30_32 pQ30_24

private noncomputable def vQ30_16 : Nat :=
  sevenBlock! Q 4419 36 3 0 16 8 vQ30_24

private theorem pQ30_16 :
    Dense.pack ((Q.drop 16).take 8) 4419 36 3 0 vQ30_24 = vQ30_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_16 : Dense.pack (Q.drop 16) 4419 36 3 0 0 = vQ30_16 :=
  Dense.suffix (start := 16) (count := 8) qQ30_24 pQ30_16

private noncomputable def vQ30_8 : Nat :=
  sevenBlock! Q 4419 36 3 0 8 8 vQ30_16

private theorem pQ30_8 :
    Dense.pack ((Q.drop 8).take 8) 4419 36 3 0 vQ30_16 = vQ30_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_8 : Dense.pack (Q.drop 8) 4419 36 3 0 0 = vQ30_8 :=
  Dense.suffix (start := 8) (count := 8) qQ30_16 pQ30_8

private theorem pQ30_0 :
    Dense.pack (Q.take 8) 4419 36 3 0 vQ30_8 = result30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_0 : Dense.pack Q 4419 36 3 0 0 = result30 :=
  Dense.first (count := 8) qQ30_8 pQ30_0

private theorem check30 : Dense.widePack P 4419 36 3 0 0 = Dense.widePack Q 4419 36 3 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP30_0,qQ30_0]

private noncomputable def vP31_136 : Nat :=
  sevenBlock! P 4419 26 3 1 136 7 0

private theorem qP31_136 : Dense.pack (P.drop 136) 4419 26 3 1 0 = vP31_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP31_128 : Nat :=
  sevenBlock! P 4419 26 3 1 128 8 vP31_136

private theorem pP31_128 :
    Dense.pack ((P.drop 128).take 8) 4419 26 3 1 vP31_136 = vP31_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_128 : Dense.pack (P.drop 128) 4419 26 3 1 0 = vP31_128 :=
  Dense.suffix (start := 128) (count := 8) qP31_136 pP31_128

private noncomputable def vP31_120 : Nat :=
  sevenBlock! P 4419 26 3 1 120 8 vP31_128

private theorem pP31_120 :
    Dense.pack ((P.drop 120).take 8) 4419 26 3 1 vP31_128 = vP31_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_120 : Dense.pack (P.drop 120) 4419 26 3 1 0 = vP31_120 :=
  Dense.suffix (start := 120) (count := 8) qP31_128 pP31_120

private noncomputable def vP31_112 : Nat :=
  sevenBlock! P 4419 26 3 1 112 8 vP31_120

private theorem pP31_112 :
    Dense.pack ((P.drop 112).take 8) 4419 26 3 1 vP31_120 = vP31_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_112 : Dense.pack (P.drop 112) 4419 26 3 1 0 = vP31_112 :=
  Dense.suffix (start := 112) (count := 8) qP31_120 pP31_112

private noncomputable def vP31_104 : Nat :=
  sevenBlock! P 4419 26 3 1 104 8 vP31_112

private theorem pP31_104 :
    Dense.pack ((P.drop 104).take 8) 4419 26 3 1 vP31_112 = vP31_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_104 : Dense.pack (P.drop 104) 4419 26 3 1 0 = vP31_104 :=
  Dense.suffix (start := 104) (count := 8) qP31_112 pP31_104

private noncomputable def vP31_96 : Nat :=
  sevenBlock! P 4419 26 3 1 96 8 vP31_104

private theorem pP31_96 :
    Dense.pack ((P.drop 96).take 8) 4419 26 3 1 vP31_104 = vP31_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_96 : Dense.pack (P.drop 96) 4419 26 3 1 0 = vP31_96 :=
  Dense.suffix (start := 96) (count := 8) qP31_104 pP31_96

private noncomputable def vP31_88 : Nat :=
  sevenBlock! P 4419 26 3 1 88 8 vP31_96

private theorem pP31_88 :
    Dense.pack ((P.drop 88).take 8) 4419 26 3 1 vP31_96 = vP31_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_88 : Dense.pack (P.drop 88) 4419 26 3 1 0 = vP31_88 :=
  Dense.suffix (start := 88) (count := 8) qP31_96 pP31_88

private noncomputable def vP31_80 : Nat :=
  sevenBlock! P 4419 26 3 1 80 8 vP31_88

private theorem pP31_80 :
    Dense.pack ((P.drop 80).take 8) 4419 26 3 1 vP31_88 = vP31_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_80 : Dense.pack (P.drop 80) 4419 26 3 1 0 = vP31_80 :=
  Dense.suffix (start := 80) (count := 8) qP31_88 pP31_80

private noncomputable def vP31_72 : Nat :=
  sevenBlock! P 4419 26 3 1 72 8 vP31_80

private theorem pP31_72 :
    Dense.pack ((P.drop 72).take 8) 4419 26 3 1 vP31_80 = vP31_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_72 : Dense.pack (P.drop 72) 4419 26 3 1 0 = vP31_72 :=
  Dense.suffix (start := 72) (count := 8) qP31_80 pP31_72

private noncomputable def vP31_64 : Nat :=
  sevenBlock! P 4419 26 3 1 64 8 vP31_72

private theorem pP31_64 :
    Dense.pack ((P.drop 64).take 8) 4419 26 3 1 vP31_72 = vP31_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_64 : Dense.pack (P.drop 64) 4419 26 3 1 0 = vP31_64 :=
  Dense.suffix (start := 64) (count := 8) qP31_72 pP31_64

private noncomputable def vP31_56 : Nat :=
  sevenBlock! P 4419 26 3 1 56 8 vP31_64

private theorem pP31_56 :
    Dense.pack ((P.drop 56).take 8) 4419 26 3 1 vP31_64 = vP31_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_56 : Dense.pack (P.drop 56) 4419 26 3 1 0 = vP31_56 :=
  Dense.suffix (start := 56) (count := 8) qP31_64 pP31_56

private noncomputable def vP31_48 : Nat :=
  sevenBlock! P 4419 26 3 1 48 8 vP31_56

private theorem pP31_48 :
    Dense.pack ((P.drop 48).take 8) 4419 26 3 1 vP31_56 = vP31_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_48 : Dense.pack (P.drop 48) 4419 26 3 1 0 = vP31_48 :=
  Dense.suffix (start := 48) (count := 8) qP31_56 pP31_48

private noncomputable def vP31_40 : Nat :=
  sevenBlock! P 4419 26 3 1 40 8 vP31_48

private theorem pP31_40 :
    Dense.pack ((P.drop 40).take 8) 4419 26 3 1 vP31_48 = vP31_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_40 : Dense.pack (P.drop 40) 4419 26 3 1 0 = vP31_40 :=
  Dense.suffix (start := 40) (count := 8) qP31_48 pP31_40

private noncomputable def vP31_32 : Nat :=
  sevenBlock! P 4419 26 3 1 32 8 vP31_40

private theorem pP31_32 :
    Dense.pack ((P.drop 32).take 8) 4419 26 3 1 vP31_40 = vP31_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_32 : Dense.pack (P.drop 32) 4419 26 3 1 0 = vP31_32 :=
  Dense.suffix (start := 32) (count := 8) qP31_40 pP31_32

private noncomputable def vP31_24 : Nat :=
  sevenBlock! P 4419 26 3 1 24 8 vP31_32

private theorem pP31_24 :
    Dense.pack ((P.drop 24).take 8) 4419 26 3 1 vP31_32 = vP31_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_24 : Dense.pack (P.drop 24) 4419 26 3 1 0 = vP31_24 :=
  Dense.suffix (start := 24) (count := 8) qP31_32 pP31_24

private noncomputable def vP31_16 : Nat :=
  sevenBlock! P 4419 26 3 1 16 8 vP31_24

private theorem pP31_16 :
    Dense.pack ((P.drop 16).take 8) 4419 26 3 1 vP31_24 = vP31_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_16 : Dense.pack (P.drop 16) 4419 26 3 1 0 = vP31_16 :=
  Dense.suffix (start := 16) (count := 8) qP31_24 pP31_16

private noncomputable def vP31_8 : Nat :=
  sevenBlock! P 4419 26 3 1 8 8 vP31_16

private theorem pP31_8 :
    Dense.pack ((P.drop 8).take 8) 4419 26 3 1 vP31_16 = vP31_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_8 : Dense.pack (P.drop 8) 4419 26 3 1 0 = vP31_8 :=
  Dense.suffix (start := 8) (count := 8) qP31_16 pP31_8

private noncomputable def result31 : Nat :=
  sevenBlock! P 4419 26 3 1 0 8 vP31_8

private theorem pP31_0 :
    Dense.pack (P.take 8) 4419 26 3 1 vP31_8 = result31 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_0 : Dense.pack P 4419 26 3 1 0 = result31 :=
  Dense.first (count := 8) qP31_8 pP31_0

private noncomputable def vQ31_136 : Nat :=
  sevenBlock! Q 4419 26 3 1 136 7 0

private theorem qQ31_136 : Dense.pack (Q.drop 136) 4419 26 3 1 0 = vQ31_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ31_128 : Nat :=
  sevenBlock! Q 4419 26 3 1 128 8 vQ31_136

private theorem pQ31_128 :
    Dense.pack ((Q.drop 128).take 8) 4419 26 3 1 vQ31_136 = vQ31_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_128 : Dense.pack (Q.drop 128) 4419 26 3 1 0 = vQ31_128 :=
  Dense.suffix (start := 128) (count := 8) qQ31_136 pQ31_128

private noncomputable def vQ31_120 : Nat :=
  sevenBlock! Q 4419 26 3 1 120 8 vQ31_128

private theorem pQ31_120 :
    Dense.pack ((Q.drop 120).take 8) 4419 26 3 1 vQ31_128 = vQ31_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_120 : Dense.pack (Q.drop 120) 4419 26 3 1 0 = vQ31_120 :=
  Dense.suffix (start := 120) (count := 8) qQ31_128 pQ31_120

private noncomputable def vQ31_112 : Nat :=
  sevenBlock! Q 4419 26 3 1 112 8 vQ31_120

private theorem pQ31_112 :
    Dense.pack ((Q.drop 112).take 8) 4419 26 3 1 vQ31_120 = vQ31_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_112 : Dense.pack (Q.drop 112) 4419 26 3 1 0 = vQ31_112 :=
  Dense.suffix (start := 112) (count := 8) qQ31_120 pQ31_112

private noncomputable def vQ31_104 : Nat :=
  sevenBlock! Q 4419 26 3 1 104 8 vQ31_112

private theorem pQ31_104 :
    Dense.pack ((Q.drop 104).take 8) 4419 26 3 1 vQ31_112 = vQ31_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_104 : Dense.pack (Q.drop 104) 4419 26 3 1 0 = vQ31_104 :=
  Dense.suffix (start := 104) (count := 8) qQ31_112 pQ31_104

private noncomputable def vQ31_96 : Nat :=
  sevenBlock! Q 4419 26 3 1 96 8 vQ31_104

private theorem pQ31_96 :
    Dense.pack ((Q.drop 96).take 8) 4419 26 3 1 vQ31_104 = vQ31_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_96 : Dense.pack (Q.drop 96) 4419 26 3 1 0 = vQ31_96 :=
  Dense.suffix (start := 96) (count := 8) qQ31_104 pQ31_96

private noncomputable def vQ31_88 : Nat :=
  sevenBlock! Q 4419 26 3 1 88 8 vQ31_96

private theorem pQ31_88 :
    Dense.pack ((Q.drop 88).take 8) 4419 26 3 1 vQ31_96 = vQ31_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_88 : Dense.pack (Q.drop 88) 4419 26 3 1 0 = vQ31_88 :=
  Dense.suffix (start := 88) (count := 8) qQ31_96 pQ31_88

private noncomputable def vQ31_80 : Nat :=
  sevenBlock! Q 4419 26 3 1 80 8 vQ31_88

private theorem pQ31_80 :
    Dense.pack ((Q.drop 80).take 8) 4419 26 3 1 vQ31_88 = vQ31_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_80 : Dense.pack (Q.drop 80) 4419 26 3 1 0 = vQ31_80 :=
  Dense.suffix (start := 80) (count := 8) qQ31_88 pQ31_80

private noncomputable def vQ31_72 : Nat :=
  sevenBlock! Q 4419 26 3 1 72 8 vQ31_80

private theorem pQ31_72 :
    Dense.pack ((Q.drop 72).take 8) 4419 26 3 1 vQ31_80 = vQ31_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_72 : Dense.pack (Q.drop 72) 4419 26 3 1 0 = vQ31_72 :=
  Dense.suffix (start := 72) (count := 8) qQ31_80 pQ31_72

private noncomputable def vQ31_64 : Nat :=
  sevenBlock! Q 4419 26 3 1 64 8 vQ31_72

private theorem pQ31_64 :
    Dense.pack ((Q.drop 64).take 8) 4419 26 3 1 vQ31_72 = vQ31_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_64 : Dense.pack (Q.drop 64) 4419 26 3 1 0 = vQ31_64 :=
  Dense.suffix (start := 64) (count := 8) qQ31_72 pQ31_64

private noncomputable def vQ31_56 : Nat :=
  sevenBlock! Q 4419 26 3 1 56 8 vQ31_64

private theorem pQ31_56 :
    Dense.pack ((Q.drop 56).take 8) 4419 26 3 1 vQ31_64 = vQ31_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_56 : Dense.pack (Q.drop 56) 4419 26 3 1 0 = vQ31_56 :=
  Dense.suffix (start := 56) (count := 8) qQ31_64 pQ31_56

private noncomputable def vQ31_48 : Nat :=
  sevenBlock! Q 4419 26 3 1 48 8 vQ31_56

private theorem pQ31_48 :
    Dense.pack ((Q.drop 48).take 8) 4419 26 3 1 vQ31_56 = vQ31_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_48 : Dense.pack (Q.drop 48) 4419 26 3 1 0 = vQ31_48 :=
  Dense.suffix (start := 48) (count := 8) qQ31_56 pQ31_48

private noncomputable def vQ31_40 : Nat :=
  sevenBlock! Q 4419 26 3 1 40 8 vQ31_48

private theorem pQ31_40 :
    Dense.pack ((Q.drop 40).take 8) 4419 26 3 1 vQ31_48 = vQ31_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_40 : Dense.pack (Q.drop 40) 4419 26 3 1 0 = vQ31_40 :=
  Dense.suffix (start := 40) (count := 8) qQ31_48 pQ31_40

private noncomputable def vQ31_32 : Nat :=
  sevenBlock! Q 4419 26 3 1 32 8 vQ31_40

private theorem pQ31_32 :
    Dense.pack ((Q.drop 32).take 8) 4419 26 3 1 vQ31_40 = vQ31_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_32 : Dense.pack (Q.drop 32) 4419 26 3 1 0 = vQ31_32 :=
  Dense.suffix (start := 32) (count := 8) qQ31_40 pQ31_32

private noncomputable def vQ31_24 : Nat :=
  sevenBlock! Q 4419 26 3 1 24 8 vQ31_32

private theorem pQ31_24 :
    Dense.pack ((Q.drop 24).take 8) 4419 26 3 1 vQ31_32 = vQ31_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_24 : Dense.pack (Q.drop 24) 4419 26 3 1 0 = vQ31_24 :=
  Dense.suffix (start := 24) (count := 8) qQ31_32 pQ31_24

private noncomputable def vQ31_16 : Nat :=
  sevenBlock! Q 4419 26 3 1 16 8 vQ31_24

private theorem pQ31_16 :
    Dense.pack ((Q.drop 16).take 8) 4419 26 3 1 vQ31_24 = vQ31_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_16 : Dense.pack (Q.drop 16) 4419 26 3 1 0 = vQ31_16 :=
  Dense.suffix (start := 16) (count := 8) qQ31_24 pQ31_16

private noncomputable def vQ31_8 : Nat :=
  sevenBlock! Q 4419 26 3 1 8 8 vQ31_16

private theorem pQ31_8 :
    Dense.pack ((Q.drop 8).take 8) 4419 26 3 1 vQ31_16 = vQ31_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_8 : Dense.pack (Q.drop 8) 4419 26 3 1 0 = vQ31_8 :=
  Dense.suffix (start := 8) (count := 8) qQ31_16 pQ31_8

private theorem pQ31_0 :
    Dense.pack (Q.take 8) 4419 26 3 1 vQ31_8 = result31 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_0 : Dense.pack Q 4419 26 3 1 0 = result31 :=
  Dense.first (count := 8) qQ31_8 pQ31_0

private theorem check31 : Dense.widePack P 4419 26 3 1 0 = Dense.widePack Q 4419 26 3 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP31_0,qQ31_0]

private noncomputable def vP32_136 : Nat :=
  sevenBlock! P 4419 27 3 2 136 7 0

private theorem qP32_136 : Dense.pack (P.drop 136) 4419 27 3 2 0 = vP32_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP32_128 : Nat :=
  sevenBlock! P 4419 27 3 2 128 8 vP32_136

private theorem pP32_128 :
    Dense.pack ((P.drop 128).take 8) 4419 27 3 2 vP32_136 = vP32_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_128 : Dense.pack (P.drop 128) 4419 27 3 2 0 = vP32_128 :=
  Dense.suffix (start := 128) (count := 8) qP32_136 pP32_128

private noncomputable def vP32_120 : Nat :=
  sevenBlock! P 4419 27 3 2 120 8 vP32_128

private theorem pP32_120 :
    Dense.pack ((P.drop 120).take 8) 4419 27 3 2 vP32_128 = vP32_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_120 : Dense.pack (P.drop 120) 4419 27 3 2 0 = vP32_120 :=
  Dense.suffix (start := 120) (count := 8) qP32_128 pP32_120

private noncomputable def vP32_112 : Nat :=
  sevenBlock! P 4419 27 3 2 112 8 vP32_120

private theorem pP32_112 :
    Dense.pack ((P.drop 112).take 8) 4419 27 3 2 vP32_120 = vP32_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_112 : Dense.pack (P.drop 112) 4419 27 3 2 0 = vP32_112 :=
  Dense.suffix (start := 112) (count := 8) qP32_120 pP32_112

private noncomputable def vP32_104 : Nat :=
  sevenBlock! P 4419 27 3 2 104 8 vP32_112

private theorem pP32_104 :
    Dense.pack ((P.drop 104).take 8) 4419 27 3 2 vP32_112 = vP32_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_104 : Dense.pack (P.drop 104) 4419 27 3 2 0 = vP32_104 :=
  Dense.suffix (start := 104) (count := 8) qP32_112 pP32_104

private noncomputable def vP32_96 : Nat :=
  sevenBlock! P 4419 27 3 2 96 8 vP32_104

private theorem pP32_96 :
    Dense.pack ((P.drop 96).take 8) 4419 27 3 2 vP32_104 = vP32_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_96 : Dense.pack (P.drop 96) 4419 27 3 2 0 = vP32_96 :=
  Dense.suffix (start := 96) (count := 8) qP32_104 pP32_96

private noncomputable def vP32_88 : Nat :=
  sevenBlock! P 4419 27 3 2 88 8 vP32_96

private theorem pP32_88 :
    Dense.pack ((P.drop 88).take 8) 4419 27 3 2 vP32_96 = vP32_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_88 : Dense.pack (P.drop 88) 4419 27 3 2 0 = vP32_88 :=
  Dense.suffix (start := 88) (count := 8) qP32_96 pP32_88

private noncomputable def vP32_80 : Nat :=
  sevenBlock! P 4419 27 3 2 80 8 vP32_88

private theorem pP32_80 :
    Dense.pack ((P.drop 80).take 8) 4419 27 3 2 vP32_88 = vP32_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_80 : Dense.pack (P.drop 80) 4419 27 3 2 0 = vP32_80 :=
  Dense.suffix (start := 80) (count := 8) qP32_88 pP32_80

private noncomputable def vP32_72 : Nat :=
  sevenBlock! P 4419 27 3 2 72 8 vP32_80

private theorem pP32_72 :
    Dense.pack ((P.drop 72).take 8) 4419 27 3 2 vP32_80 = vP32_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_72 : Dense.pack (P.drop 72) 4419 27 3 2 0 = vP32_72 :=
  Dense.suffix (start := 72) (count := 8) qP32_80 pP32_72

private noncomputable def vP32_64 : Nat :=
  sevenBlock! P 4419 27 3 2 64 8 vP32_72

private theorem pP32_64 :
    Dense.pack ((P.drop 64).take 8) 4419 27 3 2 vP32_72 = vP32_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_64 : Dense.pack (P.drop 64) 4419 27 3 2 0 = vP32_64 :=
  Dense.suffix (start := 64) (count := 8) qP32_72 pP32_64

private noncomputable def vP32_56 : Nat :=
  sevenBlock! P 4419 27 3 2 56 8 vP32_64

private theorem pP32_56 :
    Dense.pack ((P.drop 56).take 8) 4419 27 3 2 vP32_64 = vP32_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_56 : Dense.pack (P.drop 56) 4419 27 3 2 0 = vP32_56 :=
  Dense.suffix (start := 56) (count := 8) qP32_64 pP32_56

private noncomputable def vP32_48 : Nat :=
  sevenBlock! P 4419 27 3 2 48 8 vP32_56

private theorem pP32_48 :
    Dense.pack ((P.drop 48).take 8) 4419 27 3 2 vP32_56 = vP32_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_48 : Dense.pack (P.drop 48) 4419 27 3 2 0 = vP32_48 :=
  Dense.suffix (start := 48) (count := 8) qP32_56 pP32_48

private noncomputable def vP32_40 : Nat :=
  sevenBlock! P 4419 27 3 2 40 8 vP32_48

private theorem pP32_40 :
    Dense.pack ((P.drop 40).take 8) 4419 27 3 2 vP32_48 = vP32_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_40 : Dense.pack (P.drop 40) 4419 27 3 2 0 = vP32_40 :=
  Dense.suffix (start := 40) (count := 8) qP32_48 pP32_40

private noncomputable def vP32_32 : Nat :=
  sevenBlock! P 4419 27 3 2 32 8 vP32_40

private theorem pP32_32 :
    Dense.pack ((P.drop 32).take 8) 4419 27 3 2 vP32_40 = vP32_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_32 : Dense.pack (P.drop 32) 4419 27 3 2 0 = vP32_32 :=
  Dense.suffix (start := 32) (count := 8) qP32_40 pP32_32

private noncomputable def vP32_24 : Nat :=
  sevenBlock! P 4419 27 3 2 24 8 vP32_32

private theorem pP32_24 :
    Dense.pack ((P.drop 24).take 8) 4419 27 3 2 vP32_32 = vP32_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_24 : Dense.pack (P.drop 24) 4419 27 3 2 0 = vP32_24 :=
  Dense.suffix (start := 24) (count := 8) qP32_32 pP32_24

private noncomputable def vP32_16 : Nat :=
  sevenBlock! P 4419 27 3 2 16 8 vP32_24

private theorem pP32_16 :
    Dense.pack ((P.drop 16).take 8) 4419 27 3 2 vP32_24 = vP32_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_16 : Dense.pack (P.drop 16) 4419 27 3 2 0 = vP32_16 :=
  Dense.suffix (start := 16) (count := 8) qP32_24 pP32_16

private noncomputable def vP32_8 : Nat :=
  sevenBlock! P 4419 27 3 2 8 8 vP32_16

private theorem pP32_8 :
    Dense.pack ((P.drop 8).take 8) 4419 27 3 2 vP32_16 = vP32_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_8 : Dense.pack (P.drop 8) 4419 27 3 2 0 = vP32_8 :=
  Dense.suffix (start := 8) (count := 8) qP32_16 pP32_8

private noncomputable def result32 : Nat :=
  sevenBlock! P 4419 27 3 2 0 8 vP32_8

private theorem pP32_0 :
    Dense.pack (P.take 8) 4419 27 3 2 vP32_8 = result32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP32_0 : Dense.pack P 4419 27 3 2 0 = result32 :=
  Dense.first (count := 8) qP32_8 pP32_0

private noncomputable def vQ32_136 : Nat :=
  sevenBlock! Q 4419 27 3 2 136 7 0

private theorem qQ32_136 : Dense.pack (Q.drop 136) 4419 27 3 2 0 = vQ32_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ32_128 : Nat :=
  sevenBlock! Q 4419 27 3 2 128 8 vQ32_136

private theorem pQ32_128 :
    Dense.pack ((Q.drop 128).take 8) 4419 27 3 2 vQ32_136 = vQ32_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_128 : Dense.pack (Q.drop 128) 4419 27 3 2 0 = vQ32_128 :=
  Dense.suffix (start := 128) (count := 8) qQ32_136 pQ32_128

private noncomputable def vQ32_120 : Nat :=
  sevenBlock! Q 4419 27 3 2 120 8 vQ32_128

private theorem pQ32_120 :
    Dense.pack ((Q.drop 120).take 8) 4419 27 3 2 vQ32_128 = vQ32_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_120 : Dense.pack (Q.drop 120) 4419 27 3 2 0 = vQ32_120 :=
  Dense.suffix (start := 120) (count := 8) qQ32_128 pQ32_120

private noncomputable def vQ32_112 : Nat :=
  sevenBlock! Q 4419 27 3 2 112 8 vQ32_120

private theorem pQ32_112 :
    Dense.pack ((Q.drop 112).take 8) 4419 27 3 2 vQ32_120 = vQ32_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_112 : Dense.pack (Q.drop 112) 4419 27 3 2 0 = vQ32_112 :=
  Dense.suffix (start := 112) (count := 8) qQ32_120 pQ32_112

private noncomputable def vQ32_104 : Nat :=
  sevenBlock! Q 4419 27 3 2 104 8 vQ32_112

private theorem pQ32_104 :
    Dense.pack ((Q.drop 104).take 8) 4419 27 3 2 vQ32_112 = vQ32_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_104 : Dense.pack (Q.drop 104) 4419 27 3 2 0 = vQ32_104 :=
  Dense.suffix (start := 104) (count := 8) qQ32_112 pQ32_104

private noncomputable def vQ32_96 : Nat :=
  sevenBlock! Q 4419 27 3 2 96 8 vQ32_104

private theorem pQ32_96 :
    Dense.pack ((Q.drop 96).take 8) 4419 27 3 2 vQ32_104 = vQ32_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_96 : Dense.pack (Q.drop 96) 4419 27 3 2 0 = vQ32_96 :=
  Dense.suffix (start := 96) (count := 8) qQ32_104 pQ32_96

private noncomputable def vQ32_88 : Nat :=
  sevenBlock! Q 4419 27 3 2 88 8 vQ32_96

private theorem pQ32_88 :
    Dense.pack ((Q.drop 88).take 8) 4419 27 3 2 vQ32_96 = vQ32_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_88 : Dense.pack (Q.drop 88) 4419 27 3 2 0 = vQ32_88 :=
  Dense.suffix (start := 88) (count := 8) qQ32_96 pQ32_88

private noncomputable def vQ32_80 : Nat :=
  sevenBlock! Q 4419 27 3 2 80 8 vQ32_88

private theorem pQ32_80 :
    Dense.pack ((Q.drop 80).take 8) 4419 27 3 2 vQ32_88 = vQ32_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_80 : Dense.pack (Q.drop 80) 4419 27 3 2 0 = vQ32_80 :=
  Dense.suffix (start := 80) (count := 8) qQ32_88 pQ32_80

private noncomputable def vQ32_72 : Nat :=
  sevenBlock! Q 4419 27 3 2 72 8 vQ32_80

private theorem pQ32_72 :
    Dense.pack ((Q.drop 72).take 8) 4419 27 3 2 vQ32_80 = vQ32_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_72 : Dense.pack (Q.drop 72) 4419 27 3 2 0 = vQ32_72 :=
  Dense.suffix (start := 72) (count := 8) qQ32_80 pQ32_72

private noncomputable def vQ32_64 : Nat :=
  sevenBlock! Q 4419 27 3 2 64 8 vQ32_72

private theorem pQ32_64 :
    Dense.pack ((Q.drop 64).take 8) 4419 27 3 2 vQ32_72 = vQ32_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_64 : Dense.pack (Q.drop 64) 4419 27 3 2 0 = vQ32_64 :=
  Dense.suffix (start := 64) (count := 8) qQ32_72 pQ32_64

private noncomputable def vQ32_56 : Nat :=
  sevenBlock! Q 4419 27 3 2 56 8 vQ32_64

private theorem pQ32_56 :
    Dense.pack ((Q.drop 56).take 8) 4419 27 3 2 vQ32_64 = vQ32_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_56 : Dense.pack (Q.drop 56) 4419 27 3 2 0 = vQ32_56 :=
  Dense.suffix (start := 56) (count := 8) qQ32_64 pQ32_56

private noncomputable def vQ32_48 : Nat :=
  sevenBlock! Q 4419 27 3 2 48 8 vQ32_56

private theorem pQ32_48 :
    Dense.pack ((Q.drop 48).take 8) 4419 27 3 2 vQ32_56 = vQ32_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_48 : Dense.pack (Q.drop 48) 4419 27 3 2 0 = vQ32_48 :=
  Dense.suffix (start := 48) (count := 8) qQ32_56 pQ32_48

private noncomputable def vQ32_40 : Nat :=
  sevenBlock! Q 4419 27 3 2 40 8 vQ32_48

private theorem pQ32_40 :
    Dense.pack ((Q.drop 40).take 8) 4419 27 3 2 vQ32_48 = vQ32_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_40 : Dense.pack (Q.drop 40) 4419 27 3 2 0 = vQ32_40 :=
  Dense.suffix (start := 40) (count := 8) qQ32_48 pQ32_40

private noncomputable def vQ32_32 : Nat :=
  sevenBlock! Q 4419 27 3 2 32 8 vQ32_40

private theorem pQ32_32 :
    Dense.pack ((Q.drop 32).take 8) 4419 27 3 2 vQ32_40 = vQ32_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_32 : Dense.pack (Q.drop 32) 4419 27 3 2 0 = vQ32_32 :=
  Dense.suffix (start := 32) (count := 8) qQ32_40 pQ32_32

private noncomputable def vQ32_24 : Nat :=
  sevenBlock! Q 4419 27 3 2 24 8 vQ32_32

private theorem pQ32_24 :
    Dense.pack ((Q.drop 24).take 8) 4419 27 3 2 vQ32_32 = vQ32_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_24 : Dense.pack (Q.drop 24) 4419 27 3 2 0 = vQ32_24 :=
  Dense.suffix (start := 24) (count := 8) qQ32_32 pQ32_24

private noncomputable def vQ32_16 : Nat :=
  sevenBlock! Q 4419 27 3 2 16 8 vQ32_24

private theorem pQ32_16 :
    Dense.pack ((Q.drop 16).take 8) 4419 27 3 2 vQ32_24 = vQ32_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_16 : Dense.pack (Q.drop 16) 4419 27 3 2 0 = vQ32_16 :=
  Dense.suffix (start := 16) (count := 8) qQ32_24 pQ32_16

private noncomputable def vQ32_8 : Nat :=
  sevenBlock! Q 4419 27 3 2 8 8 vQ32_16

private theorem pQ32_8 :
    Dense.pack ((Q.drop 8).take 8) 4419 27 3 2 vQ32_16 = vQ32_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_8 : Dense.pack (Q.drop 8) 4419 27 3 2 0 = vQ32_8 :=
  Dense.suffix (start := 8) (count := 8) qQ32_16 pQ32_8

private theorem pQ32_0 :
    Dense.pack (Q.take 8) 4419 27 3 2 vQ32_8 = result32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ32_0 : Dense.pack Q 4419 27 3 2 0 = result32 :=
  Dense.first (count := 8) qQ32_8 pQ32_0

private theorem check32 : Dense.widePack P 4419 27 3 2 0 = Dense.widePack Q 4419 27 3 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP32_0,qQ32_0]

private noncomputable def vP33_132 : Nat :=
  sevenBlock! P 4419 15 3 3 132 11 0

private theorem qP33_132 : Dense.pack (P.drop 132) 4419 15 3 3 0 = vP33_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP33_120 : Nat :=
  sevenBlock! P 4419 15 3 3 120 12 vP33_132

private theorem pP33_120 :
    Dense.pack ((P.drop 120).take 12) 4419 15 3 3 vP33_132 = vP33_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_120 : Dense.pack (P.drop 120) 4419 15 3 3 0 = vP33_120 :=
  Dense.suffix (start := 120) (count := 12) qP33_132 pP33_120

private noncomputable def vP33_108 : Nat :=
  sevenBlock! P 4419 15 3 3 108 12 vP33_120

private theorem pP33_108 :
    Dense.pack ((P.drop 108).take 12) 4419 15 3 3 vP33_120 = vP33_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_108 : Dense.pack (P.drop 108) 4419 15 3 3 0 = vP33_108 :=
  Dense.suffix (start := 108) (count := 12) qP33_120 pP33_108

private noncomputable def vP33_96 : Nat :=
  sevenBlock! P 4419 15 3 3 96 12 vP33_108

private theorem pP33_96 :
    Dense.pack ((P.drop 96).take 12) 4419 15 3 3 vP33_108 = vP33_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_96 : Dense.pack (P.drop 96) 4419 15 3 3 0 = vP33_96 :=
  Dense.suffix (start := 96) (count := 12) qP33_108 pP33_96

private noncomputable def vP33_84 : Nat :=
  sevenBlock! P 4419 15 3 3 84 12 vP33_96

private theorem pP33_84 :
    Dense.pack ((P.drop 84).take 12) 4419 15 3 3 vP33_96 = vP33_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_84 : Dense.pack (P.drop 84) 4419 15 3 3 0 = vP33_84 :=
  Dense.suffix (start := 84) (count := 12) qP33_96 pP33_84

private noncomputable def vP33_72 : Nat :=
  sevenBlock! P 4419 15 3 3 72 12 vP33_84

private theorem pP33_72 :
    Dense.pack ((P.drop 72).take 12) 4419 15 3 3 vP33_84 = vP33_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_72 : Dense.pack (P.drop 72) 4419 15 3 3 0 = vP33_72 :=
  Dense.suffix (start := 72) (count := 12) qP33_84 pP33_72

private noncomputable def vP33_60 : Nat :=
  sevenBlock! P 4419 15 3 3 60 12 vP33_72

private theorem pP33_60 :
    Dense.pack ((P.drop 60).take 12) 4419 15 3 3 vP33_72 = vP33_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_60 : Dense.pack (P.drop 60) 4419 15 3 3 0 = vP33_60 :=
  Dense.suffix (start := 60) (count := 12) qP33_72 pP33_60

private noncomputable def vP33_48 : Nat :=
  sevenBlock! P 4419 15 3 3 48 12 vP33_60

private theorem pP33_48 :
    Dense.pack ((P.drop 48).take 12) 4419 15 3 3 vP33_60 = vP33_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_48 : Dense.pack (P.drop 48) 4419 15 3 3 0 = vP33_48 :=
  Dense.suffix (start := 48) (count := 12) qP33_60 pP33_48

private noncomputable def vP33_36 : Nat :=
  sevenBlock! P 4419 15 3 3 36 12 vP33_48

private theorem pP33_36 :
    Dense.pack ((P.drop 36).take 12) 4419 15 3 3 vP33_48 = vP33_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_36 : Dense.pack (P.drop 36) 4419 15 3 3 0 = vP33_36 :=
  Dense.suffix (start := 36) (count := 12) qP33_48 pP33_36

private noncomputable def vP33_24 : Nat :=
  sevenBlock! P 4419 15 3 3 24 12 vP33_36

private theorem pP33_24 :
    Dense.pack ((P.drop 24).take 12) 4419 15 3 3 vP33_36 = vP33_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_24 : Dense.pack (P.drop 24) 4419 15 3 3 0 = vP33_24 :=
  Dense.suffix (start := 24) (count := 12) qP33_36 pP33_24

private noncomputable def vP33_12 : Nat :=
  sevenBlock! P 4419 15 3 3 12 12 vP33_24

private theorem pP33_12 :
    Dense.pack ((P.drop 12).take 12) 4419 15 3 3 vP33_24 = vP33_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_12 : Dense.pack (P.drop 12) 4419 15 3 3 0 = vP33_12 :=
  Dense.suffix (start := 12) (count := 12) qP33_24 pP33_12

private noncomputable def result33 : Nat :=
  sevenBlock! P 4419 15 3 3 0 12 vP33_12

private theorem pP33_0 :
    Dense.pack (P.take 12) 4419 15 3 3 vP33_12 = result33 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP33_0 : Dense.pack P 4419 15 3 3 0 = result33 :=
  Dense.first (count := 12) qP33_12 pP33_0

private noncomputable def vQ33_132 : Nat :=
  sevenBlock! Q 4419 15 3 3 132 11 0

private theorem qQ33_132 : Dense.pack (Q.drop 132) 4419 15 3 3 0 = vQ33_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ33_120 : Nat :=
  sevenBlock! Q 4419 15 3 3 120 12 vQ33_132

private theorem pQ33_120 :
    Dense.pack ((Q.drop 120).take 12) 4419 15 3 3 vQ33_132 = vQ33_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_120 : Dense.pack (Q.drop 120) 4419 15 3 3 0 = vQ33_120 :=
  Dense.suffix (start := 120) (count := 12) qQ33_132 pQ33_120

private noncomputable def vQ33_108 : Nat :=
  sevenBlock! Q 4419 15 3 3 108 12 vQ33_120

private theorem pQ33_108 :
    Dense.pack ((Q.drop 108).take 12) 4419 15 3 3 vQ33_120 = vQ33_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_108 : Dense.pack (Q.drop 108) 4419 15 3 3 0 = vQ33_108 :=
  Dense.suffix (start := 108) (count := 12) qQ33_120 pQ33_108

private noncomputable def vQ33_96 : Nat :=
  sevenBlock! Q 4419 15 3 3 96 12 vQ33_108

private theorem pQ33_96 :
    Dense.pack ((Q.drop 96).take 12) 4419 15 3 3 vQ33_108 = vQ33_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_96 : Dense.pack (Q.drop 96) 4419 15 3 3 0 = vQ33_96 :=
  Dense.suffix (start := 96) (count := 12) qQ33_108 pQ33_96

private noncomputable def vQ33_84 : Nat :=
  sevenBlock! Q 4419 15 3 3 84 12 vQ33_96

private theorem pQ33_84 :
    Dense.pack ((Q.drop 84).take 12) 4419 15 3 3 vQ33_96 = vQ33_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_84 : Dense.pack (Q.drop 84) 4419 15 3 3 0 = vQ33_84 :=
  Dense.suffix (start := 84) (count := 12) qQ33_96 pQ33_84

private noncomputable def vQ33_72 : Nat :=
  sevenBlock! Q 4419 15 3 3 72 12 vQ33_84

private theorem pQ33_72 :
    Dense.pack ((Q.drop 72).take 12) 4419 15 3 3 vQ33_84 = vQ33_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_72 : Dense.pack (Q.drop 72) 4419 15 3 3 0 = vQ33_72 :=
  Dense.suffix (start := 72) (count := 12) qQ33_84 pQ33_72

private noncomputable def vQ33_60 : Nat :=
  sevenBlock! Q 4419 15 3 3 60 12 vQ33_72

private theorem pQ33_60 :
    Dense.pack ((Q.drop 60).take 12) 4419 15 3 3 vQ33_72 = vQ33_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_60 : Dense.pack (Q.drop 60) 4419 15 3 3 0 = vQ33_60 :=
  Dense.suffix (start := 60) (count := 12) qQ33_72 pQ33_60

private noncomputable def vQ33_48 : Nat :=
  sevenBlock! Q 4419 15 3 3 48 12 vQ33_60

private theorem pQ33_48 :
    Dense.pack ((Q.drop 48).take 12) 4419 15 3 3 vQ33_60 = vQ33_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_48 : Dense.pack (Q.drop 48) 4419 15 3 3 0 = vQ33_48 :=
  Dense.suffix (start := 48) (count := 12) qQ33_60 pQ33_48

private noncomputable def vQ33_36 : Nat :=
  sevenBlock! Q 4419 15 3 3 36 12 vQ33_48

private theorem pQ33_36 :
    Dense.pack ((Q.drop 36).take 12) 4419 15 3 3 vQ33_48 = vQ33_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_36 : Dense.pack (Q.drop 36) 4419 15 3 3 0 = vQ33_36 :=
  Dense.suffix (start := 36) (count := 12) qQ33_48 pQ33_36

private noncomputable def vQ33_24 : Nat :=
  sevenBlock! Q 4419 15 3 3 24 12 vQ33_36

private theorem pQ33_24 :
    Dense.pack ((Q.drop 24).take 12) 4419 15 3 3 vQ33_36 = vQ33_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_24 : Dense.pack (Q.drop 24) 4419 15 3 3 0 = vQ33_24 :=
  Dense.suffix (start := 24) (count := 12) qQ33_36 pQ33_24

private noncomputable def vQ33_12 : Nat :=
  sevenBlock! Q 4419 15 3 3 12 12 vQ33_24

private theorem pQ33_12 :
    Dense.pack ((Q.drop 12).take 12) 4419 15 3 3 vQ33_24 = vQ33_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_12 : Dense.pack (Q.drop 12) 4419 15 3 3 0 = vQ33_12 :=
  Dense.suffix (start := 12) (count := 12) qQ33_24 pQ33_12

private theorem pQ33_0 :
    Dense.pack (Q.take 12) 4419 15 3 3 vQ33_12 = result33 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ33_0 : Dense.pack Q 4419 15 3 3 0 = result33 :=
  Dense.first (count := 12) qQ33_12 pQ33_0

private theorem check33 : Dense.widePack P 4419 15 3 3 0 = Dense.widePack Q 4419 15 3 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP33_0,qQ33_0]

private noncomputable def vP34_136 : Nat :=
  sevenBlock! P 4419 37 3 4 136 7 0

private theorem qP34_136 : Dense.pack (P.drop 136) 4419 37 3 4 0 = vP34_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP34_128 : Nat :=
  sevenBlock! P 4419 37 3 4 128 8 vP34_136

private theorem pP34_128 :
    Dense.pack ((P.drop 128).take 8) 4419 37 3 4 vP34_136 = vP34_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_128 : Dense.pack (P.drop 128) 4419 37 3 4 0 = vP34_128 :=
  Dense.suffix (start := 128) (count := 8) qP34_136 pP34_128

private noncomputable def vP34_120 : Nat :=
  sevenBlock! P 4419 37 3 4 120 8 vP34_128

private theorem pP34_120 :
    Dense.pack ((P.drop 120).take 8) 4419 37 3 4 vP34_128 = vP34_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_120 : Dense.pack (P.drop 120) 4419 37 3 4 0 = vP34_120 :=
  Dense.suffix (start := 120) (count := 8) qP34_128 pP34_120

private noncomputable def vP34_112 : Nat :=
  sevenBlock! P 4419 37 3 4 112 8 vP34_120

private theorem pP34_112 :
    Dense.pack ((P.drop 112).take 8) 4419 37 3 4 vP34_120 = vP34_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_112 : Dense.pack (P.drop 112) 4419 37 3 4 0 = vP34_112 :=
  Dense.suffix (start := 112) (count := 8) qP34_120 pP34_112

private noncomputable def vP34_104 : Nat :=
  sevenBlock! P 4419 37 3 4 104 8 vP34_112

private theorem pP34_104 :
    Dense.pack ((P.drop 104).take 8) 4419 37 3 4 vP34_112 = vP34_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_104 : Dense.pack (P.drop 104) 4419 37 3 4 0 = vP34_104 :=
  Dense.suffix (start := 104) (count := 8) qP34_112 pP34_104

private noncomputable def vP34_96 : Nat :=
  sevenBlock! P 4419 37 3 4 96 8 vP34_104

private theorem pP34_96 :
    Dense.pack ((P.drop 96).take 8) 4419 37 3 4 vP34_104 = vP34_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_96 : Dense.pack (P.drop 96) 4419 37 3 4 0 = vP34_96 :=
  Dense.suffix (start := 96) (count := 8) qP34_104 pP34_96

private noncomputable def vP34_88 : Nat :=
  sevenBlock! P 4419 37 3 4 88 8 vP34_96

private theorem pP34_88 :
    Dense.pack ((P.drop 88).take 8) 4419 37 3 4 vP34_96 = vP34_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_88 : Dense.pack (P.drop 88) 4419 37 3 4 0 = vP34_88 :=
  Dense.suffix (start := 88) (count := 8) qP34_96 pP34_88

private noncomputable def vP34_80 : Nat :=
  sevenBlock! P 4419 37 3 4 80 8 vP34_88

private theorem pP34_80 :
    Dense.pack ((P.drop 80).take 8) 4419 37 3 4 vP34_88 = vP34_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_80 : Dense.pack (P.drop 80) 4419 37 3 4 0 = vP34_80 :=
  Dense.suffix (start := 80) (count := 8) qP34_88 pP34_80

private noncomputable def vP34_72 : Nat :=
  sevenBlock! P 4419 37 3 4 72 8 vP34_80

private theorem pP34_72 :
    Dense.pack ((P.drop 72).take 8) 4419 37 3 4 vP34_80 = vP34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_72 : Dense.pack (P.drop 72) 4419 37 3 4 0 = vP34_72 :=
  Dense.suffix (start := 72) (count := 8) qP34_80 pP34_72

private noncomputable def vP34_64 : Nat :=
  sevenBlock! P 4419 37 3 4 64 8 vP34_72

private theorem pP34_64 :
    Dense.pack ((P.drop 64).take 8) 4419 37 3 4 vP34_72 = vP34_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_64 : Dense.pack (P.drop 64) 4419 37 3 4 0 = vP34_64 :=
  Dense.suffix (start := 64) (count := 8) qP34_72 pP34_64

private noncomputable def vP34_56 : Nat :=
  sevenBlock! P 4419 37 3 4 56 8 vP34_64

private theorem pP34_56 :
    Dense.pack ((P.drop 56).take 8) 4419 37 3 4 vP34_64 = vP34_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_56 : Dense.pack (P.drop 56) 4419 37 3 4 0 = vP34_56 :=
  Dense.suffix (start := 56) (count := 8) qP34_64 pP34_56

private noncomputable def vP34_48 : Nat :=
  sevenBlock! P 4419 37 3 4 48 8 vP34_56

private theorem pP34_48 :
    Dense.pack ((P.drop 48).take 8) 4419 37 3 4 vP34_56 = vP34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_48 : Dense.pack (P.drop 48) 4419 37 3 4 0 = vP34_48 :=
  Dense.suffix (start := 48) (count := 8) qP34_56 pP34_48

private noncomputable def vP34_40 : Nat :=
  sevenBlock! P 4419 37 3 4 40 8 vP34_48

private theorem pP34_40 :
    Dense.pack ((P.drop 40).take 8) 4419 37 3 4 vP34_48 = vP34_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_40 : Dense.pack (P.drop 40) 4419 37 3 4 0 = vP34_40 :=
  Dense.suffix (start := 40) (count := 8) qP34_48 pP34_40

private noncomputable def vP34_32 : Nat :=
  sevenBlock! P 4419 37 3 4 32 8 vP34_40

private theorem pP34_32 :
    Dense.pack ((P.drop 32).take 8) 4419 37 3 4 vP34_40 = vP34_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_32 : Dense.pack (P.drop 32) 4419 37 3 4 0 = vP34_32 :=
  Dense.suffix (start := 32) (count := 8) qP34_40 pP34_32

private noncomputable def vP34_24 : Nat :=
  sevenBlock! P 4419 37 3 4 24 8 vP34_32

private theorem pP34_24 :
    Dense.pack ((P.drop 24).take 8) 4419 37 3 4 vP34_32 = vP34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_24 : Dense.pack (P.drop 24) 4419 37 3 4 0 = vP34_24 :=
  Dense.suffix (start := 24) (count := 8) qP34_32 pP34_24

private noncomputable def vP34_16 : Nat :=
  sevenBlock! P 4419 37 3 4 16 8 vP34_24

private theorem pP34_16 :
    Dense.pack ((P.drop 16).take 8) 4419 37 3 4 vP34_24 = vP34_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_16 : Dense.pack (P.drop 16) 4419 37 3 4 0 = vP34_16 :=
  Dense.suffix (start := 16) (count := 8) qP34_24 pP34_16

private noncomputable def vP34_8 : Nat :=
  sevenBlock! P 4419 37 3 4 8 8 vP34_16

private theorem pP34_8 :
    Dense.pack ((P.drop 8).take 8) 4419 37 3 4 vP34_16 = vP34_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_8 : Dense.pack (P.drop 8) 4419 37 3 4 0 = vP34_8 :=
  Dense.suffix (start := 8) (count := 8) qP34_16 pP34_8

private noncomputable def result34 : Nat :=
  sevenBlock! P 4419 37 3 4 0 8 vP34_8

private theorem pP34_0 :
    Dense.pack (P.take 8) 4419 37 3 4 vP34_8 = result34 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_0 : Dense.pack P 4419 37 3 4 0 = result34 :=
  Dense.first (count := 8) qP34_8 pP34_0

private noncomputable def vQ34_136 : Nat :=
  sevenBlock! Q 4419 37 3 4 136 7 0

private theorem qQ34_136 : Dense.pack (Q.drop 136) 4419 37 3 4 0 = vQ34_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ34_128 : Nat :=
  sevenBlock! Q 4419 37 3 4 128 8 vQ34_136

private theorem pQ34_128 :
    Dense.pack ((Q.drop 128).take 8) 4419 37 3 4 vQ34_136 = vQ34_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_128 : Dense.pack (Q.drop 128) 4419 37 3 4 0 = vQ34_128 :=
  Dense.suffix (start := 128) (count := 8) qQ34_136 pQ34_128

private noncomputable def vQ34_120 : Nat :=
  sevenBlock! Q 4419 37 3 4 120 8 vQ34_128

private theorem pQ34_120 :
    Dense.pack ((Q.drop 120).take 8) 4419 37 3 4 vQ34_128 = vQ34_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_120 : Dense.pack (Q.drop 120) 4419 37 3 4 0 = vQ34_120 :=
  Dense.suffix (start := 120) (count := 8) qQ34_128 pQ34_120

private noncomputable def vQ34_112 : Nat :=
  sevenBlock! Q 4419 37 3 4 112 8 vQ34_120

private theorem pQ34_112 :
    Dense.pack ((Q.drop 112).take 8) 4419 37 3 4 vQ34_120 = vQ34_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_112 : Dense.pack (Q.drop 112) 4419 37 3 4 0 = vQ34_112 :=
  Dense.suffix (start := 112) (count := 8) qQ34_120 pQ34_112

private noncomputable def vQ34_104 : Nat :=
  sevenBlock! Q 4419 37 3 4 104 8 vQ34_112

private theorem pQ34_104 :
    Dense.pack ((Q.drop 104).take 8) 4419 37 3 4 vQ34_112 = vQ34_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_104 : Dense.pack (Q.drop 104) 4419 37 3 4 0 = vQ34_104 :=
  Dense.suffix (start := 104) (count := 8) qQ34_112 pQ34_104

private noncomputable def vQ34_96 : Nat :=
  sevenBlock! Q 4419 37 3 4 96 8 vQ34_104

private theorem pQ34_96 :
    Dense.pack ((Q.drop 96).take 8) 4419 37 3 4 vQ34_104 = vQ34_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_96 : Dense.pack (Q.drop 96) 4419 37 3 4 0 = vQ34_96 :=
  Dense.suffix (start := 96) (count := 8) qQ34_104 pQ34_96

private noncomputable def vQ34_88 : Nat :=
  sevenBlock! Q 4419 37 3 4 88 8 vQ34_96

private theorem pQ34_88 :
    Dense.pack ((Q.drop 88).take 8) 4419 37 3 4 vQ34_96 = vQ34_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_88 : Dense.pack (Q.drop 88) 4419 37 3 4 0 = vQ34_88 :=
  Dense.suffix (start := 88) (count := 8) qQ34_96 pQ34_88

private noncomputable def vQ34_80 : Nat :=
  sevenBlock! Q 4419 37 3 4 80 8 vQ34_88

private theorem pQ34_80 :
    Dense.pack ((Q.drop 80).take 8) 4419 37 3 4 vQ34_88 = vQ34_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_80 : Dense.pack (Q.drop 80) 4419 37 3 4 0 = vQ34_80 :=
  Dense.suffix (start := 80) (count := 8) qQ34_88 pQ34_80

private noncomputable def vQ34_72 : Nat :=
  sevenBlock! Q 4419 37 3 4 72 8 vQ34_80

private theorem pQ34_72 :
    Dense.pack ((Q.drop 72).take 8) 4419 37 3 4 vQ34_80 = vQ34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_72 : Dense.pack (Q.drop 72) 4419 37 3 4 0 = vQ34_72 :=
  Dense.suffix (start := 72) (count := 8) qQ34_80 pQ34_72

private noncomputable def vQ34_64 : Nat :=
  sevenBlock! Q 4419 37 3 4 64 8 vQ34_72

private theorem pQ34_64 :
    Dense.pack ((Q.drop 64).take 8) 4419 37 3 4 vQ34_72 = vQ34_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_64 : Dense.pack (Q.drop 64) 4419 37 3 4 0 = vQ34_64 :=
  Dense.suffix (start := 64) (count := 8) qQ34_72 pQ34_64

private noncomputable def vQ34_56 : Nat :=
  sevenBlock! Q 4419 37 3 4 56 8 vQ34_64

private theorem pQ34_56 :
    Dense.pack ((Q.drop 56).take 8) 4419 37 3 4 vQ34_64 = vQ34_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_56 : Dense.pack (Q.drop 56) 4419 37 3 4 0 = vQ34_56 :=
  Dense.suffix (start := 56) (count := 8) qQ34_64 pQ34_56

private noncomputable def vQ34_48 : Nat :=
  sevenBlock! Q 4419 37 3 4 48 8 vQ34_56

private theorem pQ34_48 :
    Dense.pack ((Q.drop 48).take 8) 4419 37 3 4 vQ34_56 = vQ34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_48 : Dense.pack (Q.drop 48) 4419 37 3 4 0 = vQ34_48 :=
  Dense.suffix (start := 48) (count := 8) qQ34_56 pQ34_48

private noncomputable def vQ34_40 : Nat :=
  sevenBlock! Q 4419 37 3 4 40 8 vQ34_48

private theorem pQ34_40 :
    Dense.pack ((Q.drop 40).take 8) 4419 37 3 4 vQ34_48 = vQ34_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_40 : Dense.pack (Q.drop 40) 4419 37 3 4 0 = vQ34_40 :=
  Dense.suffix (start := 40) (count := 8) qQ34_48 pQ34_40

private noncomputable def vQ34_32 : Nat :=
  sevenBlock! Q 4419 37 3 4 32 8 vQ34_40

private theorem pQ34_32 :
    Dense.pack ((Q.drop 32).take 8) 4419 37 3 4 vQ34_40 = vQ34_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_32 : Dense.pack (Q.drop 32) 4419 37 3 4 0 = vQ34_32 :=
  Dense.suffix (start := 32) (count := 8) qQ34_40 pQ34_32

private noncomputable def vQ34_24 : Nat :=
  sevenBlock! Q 4419 37 3 4 24 8 vQ34_32

private theorem pQ34_24 :
    Dense.pack ((Q.drop 24).take 8) 4419 37 3 4 vQ34_32 = vQ34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_24 : Dense.pack (Q.drop 24) 4419 37 3 4 0 = vQ34_24 :=
  Dense.suffix (start := 24) (count := 8) qQ34_32 pQ34_24

private noncomputable def vQ34_16 : Nat :=
  sevenBlock! Q 4419 37 3 4 16 8 vQ34_24

private theorem pQ34_16 :
    Dense.pack ((Q.drop 16).take 8) 4419 37 3 4 vQ34_24 = vQ34_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_16 : Dense.pack (Q.drop 16) 4419 37 3 4 0 = vQ34_16 :=
  Dense.suffix (start := 16) (count := 8) qQ34_24 pQ34_16

private noncomputable def vQ34_8 : Nat :=
  sevenBlock! Q 4419 37 3 4 8 8 vQ34_16

private theorem pQ34_8 :
    Dense.pack ((Q.drop 8).take 8) 4419 37 3 4 vQ34_16 = vQ34_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_8 : Dense.pack (Q.drop 8) 4419 37 3 4 0 = vQ34_8 :=
  Dense.suffix (start := 8) (count := 8) qQ34_16 pQ34_8

private theorem pQ34_0 :
    Dense.pack (Q.take 8) 4419 37 3 4 vQ34_8 = result34 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_0 : Dense.pack Q 4419 37 3 4 0 = result34 :=
  Dense.first (count := 8) qQ34_8 pQ34_0

private theorem check34 : Dense.widePack P 4419 37 3 4 0 = Dense.widePack Q 4419 37 3 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP34_0,qQ34_0]

theorem rowB3 : Signed.testRow P Q 4419 m axis 3 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 5 := ht
  interval_cases t
  · exact Or.inr check30
  · exact Or.inr check31
  · exact Or.inr check32
  · exact Or.inr check33
  · exact Or.inr check34

end Erdos699.Peaks.Eight.Ord6210.P142
