module

public import Erdos699.EightEarlySides1602Poly136BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 4 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Sides1602.P136
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP40_136 : Nat :=
  sevenBlock! P 6395 27 4 0 136 1 0

private theorem qP40_136 : Dense.pack (P.drop 136) 6395 27 4 0 0 = vP40_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP40_128 : Nat :=
  sevenBlock! P 6395 27 4 0 128 8 vP40_136

private theorem pP40_128 :
    Dense.pack ((P.drop 128).take 8) 6395 27 4 0 vP40_136 = vP40_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_128 : Dense.pack (P.drop 128) 6395 27 4 0 0 = vP40_128 :=
  Dense.suffix (start := 128) (count := 8) qP40_136 pP40_128

private noncomputable def vP40_120 : Nat :=
  sevenBlock! P 6395 27 4 0 120 8 vP40_128

private theorem pP40_120 :
    Dense.pack ((P.drop 120).take 8) 6395 27 4 0 vP40_128 = vP40_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_120 : Dense.pack (P.drop 120) 6395 27 4 0 0 = vP40_120 :=
  Dense.suffix (start := 120) (count := 8) qP40_128 pP40_120

private noncomputable def vP40_112 : Nat :=
  sevenBlock! P 6395 27 4 0 112 8 vP40_120

private theorem pP40_112 :
    Dense.pack ((P.drop 112).take 8) 6395 27 4 0 vP40_120 = vP40_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_112 : Dense.pack (P.drop 112) 6395 27 4 0 0 = vP40_112 :=
  Dense.suffix (start := 112) (count := 8) qP40_120 pP40_112

private noncomputable def vP40_104 : Nat :=
  sevenBlock! P 6395 27 4 0 104 8 vP40_112

private theorem pP40_104 :
    Dense.pack ((P.drop 104).take 8) 6395 27 4 0 vP40_112 = vP40_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_104 : Dense.pack (P.drop 104) 6395 27 4 0 0 = vP40_104 :=
  Dense.suffix (start := 104) (count := 8) qP40_112 pP40_104

private noncomputable def vP40_96 : Nat :=
  sevenBlock! P 6395 27 4 0 96 8 vP40_104

private theorem pP40_96 :
    Dense.pack ((P.drop 96).take 8) 6395 27 4 0 vP40_104 = vP40_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_96 : Dense.pack (P.drop 96) 6395 27 4 0 0 = vP40_96 :=
  Dense.suffix (start := 96) (count := 8) qP40_104 pP40_96

private noncomputable def vP40_88 : Nat :=
  sevenBlock! P 6395 27 4 0 88 8 vP40_96

private theorem pP40_88 :
    Dense.pack ((P.drop 88).take 8) 6395 27 4 0 vP40_96 = vP40_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_88 : Dense.pack (P.drop 88) 6395 27 4 0 0 = vP40_88 :=
  Dense.suffix (start := 88) (count := 8) qP40_96 pP40_88

private noncomputable def vP40_80 : Nat :=
  sevenBlock! P 6395 27 4 0 80 8 vP40_88

private theorem pP40_80 :
    Dense.pack ((P.drop 80).take 8) 6395 27 4 0 vP40_88 = vP40_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_80 : Dense.pack (P.drop 80) 6395 27 4 0 0 = vP40_80 :=
  Dense.suffix (start := 80) (count := 8) qP40_88 pP40_80

private noncomputable def vP40_72 : Nat :=
  sevenBlock! P 6395 27 4 0 72 8 vP40_80

private theorem pP40_72 :
    Dense.pack ((P.drop 72).take 8) 6395 27 4 0 vP40_80 = vP40_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_72 : Dense.pack (P.drop 72) 6395 27 4 0 0 = vP40_72 :=
  Dense.suffix (start := 72) (count := 8) qP40_80 pP40_72

private noncomputable def vP40_64 : Nat :=
  sevenBlock! P 6395 27 4 0 64 8 vP40_72

private theorem pP40_64 :
    Dense.pack ((P.drop 64).take 8) 6395 27 4 0 vP40_72 = vP40_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_64 : Dense.pack (P.drop 64) 6395 27 4 0 0 = vP40_64 :=
  Dense.suffix (start := 64) (count := 8) qP40_72 pP40_64

private noncomputable def vP40_56 : Nat :=
  sevenBlock! P 6395 27 4 0 56 8 vP40_64

private theorem pP40_56 :
    Dense.pack ((P.drop 56).take 8) 6395 27 4 0 vP40_64 = vP40_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_56 : Dense.pack (P.drop 56) 6395 27 4 0 0 = vP40_56 :=
  Dense.suffix (start := 56) (count := 8) qP40_64 pP40_56

private noncomputable def vP40_48 : Nat :=
  sevenBlock! P 6395 27 4 0 48 8 vP40_56

private theorem pP40_48 :
    Dense.pack ((P.drop 48).take 8) 6395 27 4 0 vP40_56 = vP40_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_48 : Dense.pack (P.drop 48) 6395 27 4 0 0 = vP40_48 :=
  Dense.suffix (start := 48) (count := 8) qP40_56 pP40_48

private noncomputable def vP40_40 : Nat :=
  sevenBlock! P 6395 27 4 0 40 8 vP40_48

private theorem pP40_40 :
    Dense.pack ((P.drop 40).take 8) 6395 27 4 0 vP40_48 = vP40_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_40 : Dense.pack (P.drop 40) 6395 27 4 0 0 = vP40_40 :=
  Dense.suffix (start := 40) (count := 8) qP40_48 pP40_40

private noncomputable def vP40_32 : Nat :=
  sevenBlock! P 6395 27 4 0 32 8 vP40_40

private theorem pP40_32 :
    Dense.pack ((P.drop 32).take 8) 6395 27 4 0 vP40_40 = vP40_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_32 : Dense.pack (P.drop 32) 6395 27 4 0 0 = vP40_32 :=
  Dense.suffix (start := 32) (count := 8) qP40_40 pP40_32

private noncomputable def vP40_24 : Nat :=
  sevenBlock! P 6395 27 4 0 24 8 vP40_32

private theorem pP40_24 :
    Dense.pack ((P.drop 24).take 8) 6395 27 4 0 vP40_32 = vP40_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_24 : Dense.pack (P.drop 24) 6395 27 4 0 0 = vP40_24 :=
  Dense.suffix (start := 24) (count := 8) qP40_32 pP40_24

private noncomputable def vP40_16 : Nat :=
  sevenBlock! P 6395 27 4 0 16 8 vP40_24

private theorem pP40_16 :
    Dense.pack ((P.drop 16).take 8) 6395 27 4 0 vP40_24 = vP40_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_16 : Dense.pack (P.drop 16) 6395 27 4 0 0 = vP40_16 :=
  Dense.suffix (start := 16) (count := 8) qP40_24 pP40_16

private noncomputable def vP40_8 : Nat :=
  sevenBlock! P 6395 27 4 0 8 8 vP40_16

private theorem pP40_8 :
    Dense.pack ((P.drop 8).take 8) 6395 27 4 0 vP40_16 = vP40_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_8 : Dense.pack (P.drop 8) 6395 27 4 0 0 = vP40_8 :=
  Dense.suffix (start := 8) (count := 8) qP40_16 pP40_8

private noncomputable def result40 : Nat :=
  sevenBlock! P 6395 27 4 0 0 8 vP40_8

private theorem pP40_0 :
    Dense.pack (P.take 8) 6395 27 4 0 vP40_8 = result40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP40_0 : Dense.pack P 6395 27 4 0 0 = result40 :=
  Dense.first (count := 8) qP40_8 pP40_0

private noncomputable def vQ40_136 : Nat :=
  sevenBlock! Q 6395 27 4 0 136 1 0

private theorem qQ40_136 : Dense.pack (Q.drop 136) 6395 27 4 0 0 = vQ40_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ40_128 : Nat :=
  sevenBlock! Q 6395 27 4 0 128 8 vQ40_136

private theorem pQ40_128 :
    Dense.pack ((Q.drop 128).take 8) 6395 27 4 0 vQ40_136 = vQ40_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_128 : Dense.pack (Q.drop 128) 6395 27 4 0 0 = vQ40_128 :=
  Dense.suffix (start := 128) (count := 8) qQ40_136 pQ40_128

private noncomputable def vQ40_120 : Nat :=
  sevenBlock! Q 6395 27 4 0 120 8 vQ40_128

private theorem pQ40_120 :
    Dense.pack ((Q.drop 120).take 8) 6395 27 4 0 vQ40_128 = vQ40_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_120 : Dense.pack (Q.drop 120) 6395 27 4 0 0 = vQ40_120 :=
  Dense.suffix (start := 120) (count := 8) qQ40_128 pQ40_120

private noncomputable def vQ40_112 : Nat :=
  sevenBlock! Q 6395 27 4 0 112 8 vQ40_120

private theorem pQ40_112 :
    Dense.pack ((Q.drop 112).take 8) 6395 27 4 0 vQ40_120 = vQ40_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_112 : Dense.pack (Q.drop 112) 6395 27 4 0 0 = vQ40_112 :=
  Dense.suffix (start := 112) (count := 8) qQ40_120 pQ40_112

private noncomputable def vQ40_104 : Nat :=
  sevenBlock! Q 6395 27 4 0 104 8 vQ40_112

private theorem pQ40_104 :
    Dense.pack ((Q.drop 104).take 8) 6395 27 4 0 vQ40_112 = vQ40_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_104 : Dense.pack (Q.drop 104) 6395 27 4 0 0 = vQ40_104 :=
  Dense.suffix (start := 104) (count := 8) qQ40_112 pQ40_104

private noncomputable def vQ40_96 : Nat :=
  sevenBlock! Q 6395 27 4 0 96 8 vQ40_104

private theorem pQ40_96 :
    Dense.pack ((Q.drop 96).take 8) 6395 27 4 0 vQ40_104 = vQ40_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_96 : Dense.pack (Q.drop 96) 6395 27 4 0 0 = vQ40_96 :=
  Dense.suffix (start := 96) (count := 8) qQ40_104 pQ40_96

private noncomputable def vQ40_88 : Nat :=
  sevenBlock! Q 6395 27 4 0 88 8 vQ40_96

private theorem pQ40_88 :
    Dense.pack ((Q.drop 88).take 8) 6395 27 4 0 vQ40_96 = vQ40_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_88 : Dense.pack (Q.drop 88) 6395 27 4 0 0 = vQ40_88 :=
  Dense.suffix (start := 88) (count := 8) qQ40_96 pQ40_88

private noncomputable def vQ40_80 : Nat :=
  sevenBlock! Q 6395 27 4 0 80 8 vQ40_88

private theorem pQ40_80 :
    Dense.pack ((Q.drop 80).take 8) 6395 27 4 0 vQ40_88 = vQ40_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_80 : Dense.pack (Q.drop 80) 6395 27 4 0 0 = vQ40_80 :=
  Dense.suffix (start := 80) (count := 8) qQ40_88 pQ40_80

private noncomputable def vQ40_72 : Nat :=
  sevenBlock! Q 6395 27 4 0 72 8 vQ40_80

private theorem pQ40_72 :
    Dense.pack ((Q.drop 72).take 8) 6395 27 4 0 vQ40_80 = vQ40_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_72 : Dense.pack (Q.drop 72) 6395 27 4 0 0 = vQ40_72 :=
  Dense.suffix (start := 72) (count := 8) qQ40_80 pQ40_72

private noncomputable def vQ40_64 : Nat :=
  sevenBlock! Q 6395 27 4 0 64 8 vQ40_72

private theorem pQ40_64 :
    Dense.pack ((Q.drop 64).take 8) 6395 27 4 0 vQ40_72 = vQ40_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_64 : Dense.pack (Q.drop 64) 6395 27 4 0 0 = vQ40_64 :=
  Dense.suffix (start := 64) (count := 8) qQ40_72 pQ40_64

private noncomputable def vQ40_56 : Nat :=
  sevenBlock! Q 6395 27 4 0 56 8 vQ40_64

private theorem pQ40_56 :
    Dense.pack ((Q.drop 56).take 8) 6395 27 4 0 vQ40_64 = vQ40_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_56 : Dense.pack (Q.drop 56) 6395 27 4 0 0 = vQ40_56 :=
  Dense.suffix (start := 56) (count := 8) qQ40_64 pQ40_56

private noncomputable def vQ40_48 : Nat :=
  sevenBlock! Q 6395 27 4 0 48 8 vQ40_56

private theorem pQ40_48 :
    Dense.pack ((Q.drop 48).take 8) 6395 27 4 0 vQ40_56 = vQ40_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_48 : Dense.pack (Q.drop 48) 6395 27 4 0 0 = vQ40_48 :=
  Dense.suffix (start := 48) (count := 8) qQ40_56 pQ40_48

private noncomputable def vQ40_40 : Nat :=
  sevenBlock! Q 6395 27 4 0 40 8 vQ40_48

private theorem pQ40_40 :
    Dense.pack ((Q.drop 40).take 8) 6395 27 4 0 vQ40_48 = vQ40_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_40 : Dense.pack (Q.drop 40) 6395 27 4 0 0 = vQ40_40 :=
  Dense.suffix (start := 40) (count := 8) qQ40_48 pQ40_40

private noncomputable def vQ40_32 : Nat :=
  sevenBlock! Q 6395 27 4 0 32 8 vQ40_40

private theorem pQ40_32 :
    Dense.pack ((Q.drop 32).take 8) 6395 27 4 0 vQ40_40 = vQ40_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_32 : Dense.pack (Q.drop 32) 6395 27 4 0 0 = vQ40_32 :=
  Dense.suffix (start := 32) (count := 8) qQ40_40 pQ40_32

private noncomputable def vQ40_24 : Nat :=
  sevenBlock! Q 6395 27 4 0 24 8 vQ40_32

private theorem pQ40_24 :
    Dense.pack ((Q.drop 24).take 8) 6395 27 4 0 vQ40_32 = vQ40_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_24 : Dense.pack (Q.drop 24) 6395 27 4 0 0 = vQ40_24 :=
  Dense.suffix (start := 24) (count := 8) qQ40_32 pQ40_24

private noncomputable def vQ40_16 : Nat :=
  sevenBlock! Q 6395 27 4 0 16 8 vQ40_24

private theorem pQ40_16 :
    Dense.pack ((Q.drop 16).take 8) 6395 27 4 0 vQ40_24 = vQ40_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_16 : Dense.pack (Q.drop 16) 6395 27 4 0 0 = vQ40_16 :=
  Dense.suffix (start := 16) (count := 8) qQ40_24 pQ40_16

private noncomputable def vQ40_8 : Nat :=
  sevenBlock! Q 6395 27 4 0 8 8 vQ40_16

private theorem pQ40_8 :
    Dense.pack ((Q.drop 8).take 8) 6395 27 4 0 vQ40_16 = vQ40_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_8 : Dense.pack (Q.drop 8) 6395 27 4 0 0 = vQ40_8 :=
  Dense.suffix (start := 8) (count := 8) qQ40_16 pQ40_8

private theorem pQ40_0 :
    Dense.pack (Q.take 8) 6395 27 4 0 vQ40_8 = result40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ40_0 : Dense.pack Q 6395 27 4 0 0 = result40 :=
  Dense.first (count := 8) qQ40_8 pQ40_0

private theorem check40 : Dense.widePack P 6395 27 4 0 0 = Dense.widePack Q 6395 27 4 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP40_0,qQ40_0]

private noncomputable def vP41_136 : Nat :=
  sevenBlock! P 6395 30 4 1 136 1 0

private theorem qP41_136 : Dense.pack (P.drop 136) 6395 30 4 1 0 = vP41_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP41_128 : Nat :=
  sevenBlock! P 6395 30 4 1 128 8 vP41_136

private theorem pP41_128 :
    Dense.pack ((P.drop 128).take 8) 6395 30 4 1 vP41_136 = vP41_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_128 : Dense.pack (P.drop 128) 6395 30 4 1 0 = vP41_128 :=
  Dense.suffix (start := 128) (count := 8) qP41_136 pP41_128

private noncomputable def vP41_120 : Nat :=
  sevenBlock! P 6395 30 4 1 120 8 vP41_128

private theorem pP41_120 :
    Dense.pack ((P.drop 120).take 8) 6395 30 4 1 vP41_128 = vP41_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_120 : Dense.pack (P.drop 120) 6395 30 4 1 0 = vP41_120 :=
  Dense.suffix (start := 120) (count := 8) qP41_128 pP41_120

private noncomputable def vP41_112 : Nat :=
  sevenBlock! P 6395 30 4 1 112 8 vP41_120

private theorem pP41_112 :
    Dense.pack ((P.drop 112).take 8) 6395 30 4 1 vP41_120 = vP41_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_112 : Dense.pack (P.drop 112) 6395 30 4 1 0 = vP41_112 :=
  Dense.suffix (start := 112) (count := 8) qP41_120 pP41_112

private noncomputable def vP41_104 : Nat :=
  sevenBlock! P 6395 30 4 1 104 8 vP41_112

private theorem pP41_104 :
    Dense.pack ((P.drop 104).take 8) 6395 30 4 1 vP41_112 = vP41_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_104 : Dense.pack (P.drop 104) 6395 30 4 1 0 = vP41_104 :=
  Dense.suffix (start := 104) (count := 8) qP41_112 pP41_104

private noncomputable def vP41_96 : Nat :=
  sevenBlock! P 6395 30 4 1 96 8 vP41_104

private theorem pP41_96 :
    Dense.pack ((P.drop 96).take 8) 6395 30 4 1 vP41_104 = vP41_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_96 : Dense.pack (P.drop 96) 6395 30 4 1 0 = vP41_96 :=
  Dense.suffix (start := 96) (count := 8) qP41_104 pP41_96

private noncomputable def vP41_88 : Nat :=
  sevenBlock! P 6395 30 4 1 88 8 vP41_96

private theorem pP41_88 :
    Dense.pack ((P.drop 88).take 8) 6395 30 4 1 vP41_96 = vP41_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_88 : Dense.pack (P.drop 88) 6395 30 4 1 0 = vP41_88 :=
  Dense.suffix (start := 88) (count := 8) qP41_96 pP41_88

private noncomputable def vP41_80 : Nat :=
  sevenBlock! P 6395 30 4 1 80 8 vP41_88

private theorem pP41_80 :
    Dense.pack ((P.drop 80).take 8) 6395 30 4 1 vP41_88 = vP41_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_80 : Dense.pack (P.drop 80) 6395 30 4 1 0 = vP41_80 :=
  Dense.suffix (start := 80) (count := 8) qP41_88 pP41_80

private noncomputable def vP41_72 : Nat :=
  sevenBlock! P 6395 30 4 1 72 8 vP41_80

private theorem pP41_72 :
    Dense.pack ((P.drop 72).take 8) 6395 30 4 1 vP41_80 = vP41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_72 : Dense.pack (P.drop 72) 6395 30 4 1 0 = vP41_72 :=
  Dense.suffix (start := 72) (count := 8) qP41_80 pP41_72

private noncomputable def vP41_64 : Nat :=
  sevenBlock! P 6395 30 4 1 64 8 vP41_72

private theorem pP41_64 :
    Dense.pack ((P.drop 64).take 8) 6395 30 4 1 vP41_72 = vP41_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_64 : Dense.pack (P.drop 64) 6395 30 4 1 0 = vP41_64 :=
  Dense.suffix (start := 64) (count := 8) qP41_72 pP41_64

private noncomputable def vP41_56 : Nat :=
  sevenBlock! P 6395 30 4 1 56 8 vP41_64

private theorem pP41_56 :
    Dense.pack ((P.drop 56).take 8) 6395 30 4 1 vP41_64 = vP41_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_56 : Dense.pack (P.drop 56) 6395 30 4 1 0 = vP41_56 :=
  Dense.suffix (start := 56) (count := 8) qP41_64 pP41_56

private noncomputable def vP41_48 : Nat :=
  sevenBlock! P 6395 30 4 1 48 8 vP41_56

private theorem pP41_48 :
    Dense.pack ((P.drop 48).take 8) 6395 30 4 1 vP41_56 = vP41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_48 : Dense.pack (P.drop 48) 6395 30 4 1 0 = vP41_48 :=
  Dense.suffix (start := 48) (count := 8) qP41_56 pP41_48

private noncomputable def vP41_40 : Nat :=
  sevenBlock! P 6395 30 4 1 40 8 vP41_48

private theorem pP41_40 :
    Dense.pack ((P.drop 40).take 8) 6395 30 4 1 vP41_48 = vP41_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_40 : Dense.pack (P.drop 40) 6395 30 4 1 0 = vP41_40 :=
  Dense.suffix (start := 40) (count := 8) qP41_48 pP41_40

private noncomputable def vP41_32 : Nat :=
  sevenBlock! P 6395 30 4 1 32 8 vP41_40

private theorem pP41_32 :
    Dense.pack ((P.drop 32).take 8) 6395 30 4 1 vP41_40 = vP41_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_32 : Dense.pack (P.drop 32) 6395 30 4 1 0 = vP41_32 :=
  Dense.suffix (start := 32) (count := 8) qP41_40 pP41_32

private noncomputable def vP41_24 : Nat :=
  sevenBlock! P 6395 30 4 1 24 8 vP41_32

private theorem pP41_24 :
    Dense.pack ((P.drop 24).take 8) 6395 30 4 1 vP41_32 = vP41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_24 : Dense.pack (P.drop 24) 6395 30 4 1 0 = vP41_24 :=
  Dense.suffix (start := 24) (count := 8) qP41_32 pP41_24

private noncomputable def vP41_16 : Nat :=
  sevenBlock! P 6395 30 4 1 16 8 vP41_24

private theorem pP41_16 :
    Dense.pack ((P.drop 16).take 8) 6395 30 4 1 vP41_24 = vP41_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_16 : Dense.pack (P.drop 16) 6395 30 4 1 0 = vP41_16 :=
  Dense.suffix (start := 16) (count := 8) qP41_24 pP41_16

private noncomputable def vP41_8 : Nat :=
  sevenBlock! P 6395 30 4 1 8 8 vP41_16

private theorem pP41_8 :
    Dense.pack ((P.drop 8).take 8) 6395 30 4 1 vP41_16 = vP41_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_8 : Dense.pack (P.drop 8) 6395 30 4 1 0 = vP41_8 :=
  Dense.suffix (start := 8) (count := 8) qP41_16 pP41_8

private noncomputable def result41 : Nat :=
  sevenBlock! P 6395 30 4 1 0 8 vP41_8

private theorem pP41_0 :
    Dense.pack (P.take 8) 6395 30 4 1 vP41_8 = result41 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP41_0 : Dense.pack P 6395 30 4 1 0 = result41 :=
  Dense.first (count := 8) qP41_8 pP41_0

private noncomputable def vQ41_136 : Nat :=
  sevenBlock! Q 6395 30 4 1 136 1 0

private theorem qQ41_136 : Dense.pack (Q.drop 136) 6395 30 4 1 0 = vQ41_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ41_128 : Nat :=
  sevenBlock! Q 6395 30 4 1 128 8 vQ41_136

private theorem pQ41_128 :
    Dense.pack ((Q.drop 128).take 8) 6395 30 4 1 vQ41_136 = vQ41_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_128 : Dense.pack (Q.drop 128) 6395 30 4 1 0 = vQ41_128 :=
  Dense.suffix (start := 128) (count := 8) qQ41_136 pQ41_128

private noncomputable def vQ41_120 : Nat :=
  sevenBlock! Q 6395 30 4 1 120 8 vQ41_128

private theorem pQ41_120 :
    Dense.pack ((Q.drop 120).take 8) 6395 30 4 1 vQ41_128 = vQ41_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_120 : Dense.pack (Q.drop 120) 6395 30 4 1 0 = vQ41_120 :=
  Dense.suffix (start := 120) (count := 8) qQ41_128 pQ41_120

private noncomputable def vQ41_112 : Nat :=
  sevenBlock! Q 6395 30 4 1 112 8 vQ41_120

private theorem pQ41_112 :
    Dense.pack ((Q.drop 112).take 8) 6395 30 4 1 vQ41_120 = vQ41_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_112 : Dense.pack (Q.drop 112) 6395 30 4 1 0 = vQ41_112 :=
  Dense.suffix (start := 112) (count := 8) qQ41_120 pQ41_112

private noncomputable def vQ41_104 : Nat :=
  sevenBlock! Q 6395 30 4 1 104 8 vQ41_112

private theorem pQ41_104 :
    Dense.pack ((Q.drop 104).take 8) 6395 30 4 1 vQ41_112 = vQ41_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_104 : Dense.pack (Q.drop 104) 6395 30 4 1 0 = vQ41_104 :=
  Dense.suffix (start := 104) (count := 8) qQ41_112 pQ41_104

private noncomputable def vQ41_96 : Nat :=
  sevenBlock! Q 6395 30 4 1 96 8 vQ41_104

private theorem pQ41_96 :
    Dense.pack ((Q.drop 96).take 8) 6395 30 4 1 vQ41_104 = vQ41_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_96 : Dense.pack (Q.drop 96) 6395 30 4 1 0 = vQ41_96 :=
  Dense.suffix (start := 96) (count := 8) qQ41_104 pQ41_96

private noncomputable def vQ41_88 : Nat :=
  sevenBlock! Q 6395 30 4 1 88 8 vQ41_96

private theorem pQ41_88 :
    Dense.pack ((Q.drop 88).take 8) 6395 30 4 1 vQ41_96 = vQ41_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_88 : Dense.pack (Q.drop 88) 6395 30 4 1 0 = vQ41_88 :=
  Dense.suffix (start := 88) (count := 8) qQ41_96 pQ41_88

private noncomputable def vQ41_80 : Nat :=
  sevenBlock! Q 6395 30 4 1 80 8 vQ41_88

private theorem pQ41_80 :
    Dense.pack ((Q.drop 80).take 8) 6395 30 4 1 vQ41_88 = vQ41_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_80 : Dense.pack (Q.drop 80) 6395 30 4 1 0 = vQ41_80 :=
  Dense.suffix (start := 80) (count := 8) qQ41_88 pQ41_80

private noncomputable def vQ41_72 : Nat :=
  sevenBlock! Q 6395 30 4 1 72 8 vQ41_80

private theorem pQ41_72 :
    Dense.pack ((Q.drop 72).take 8) 6395 30 4 1 vQ41_80 = vQ41_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_72 : Dense.pack (Q.drop 72) 6395 30 4 1 0 = vQ41_72 :=
  Dense.suffix (start := 72) (count := 8) qQ41_80 pQ41_72

private noncomputable def vQ41_64 : Nat :=
  sevenBlock! Q 6395 30 4 1 64 8 vQ41_72

private theorem pQ41_64 :
    Dense.pack ((Q.drop 64).take 8) 6395 30 4 1 vQ41_72 = vQ41_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_64 : Dense.pack (Q.drop 64) 6395 30 4 1 0 = vQ41_64 :=
  Dense.suffix (start := 64) (count := 8) qQ41_72 pQ41_64

private noncomputable def vQ41_56 : Nat :=
  sevenBlock! Q 6395 30 4 1 56 8 vQ41_64

private theorem pQ41_56 :
    Dense.pack ((Q.drop 56).take 8) 6395 30 4 1 vQ41_64 = vQ41_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_56 : Dense.pack (Q.drop 56) 6395 30 4 1 0 = vQ41_56 :=
  Dense.suffix (start := 56) (count := 8) qQ41_64 pQ41_56

private noncomputable def vQ41_48 : Nat :=
  sevenBlock! Q 6395 30 4 1 48 8 vQ41_56

private theorem pQ41_48 :
    Dense.pack ((Q.drop 48).take 8) 6395 30 4 1 vQ41_56 = vQ41_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_48 : Dense.pack (Q.drop 48) 6395 30 4 1 0 = vQ41_48 :=
  Dense.suffix (start := 48) (count := 8) qQ41_56 pQ41_48

private noncomputable def vQ41_40 : Nat :=
  sevenBlock! Q 6395 30 4 1 40 8 vQ41_48

private theorem pQ41_40 :
    Dense.pack ((Q.drop 40).take 8) 6395 30 4 1 vQ41_48 = vQ41_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_40 : Dense.pack (Q.drop 40) 6395 30 4 1 0 = vQ41_40 :=
  Dense.suffix (start := 40) (count := 8) qQ41_48 pQ41_40

private noncomputable def vQ41_32 : Nat :=
  sevenBlock! Q 6395 30 4 1 32 8 vQ41_40

private theorem pQ41_32 :
    Dense.pack ((Q.drop 32).take 8) 6395 30 4 1 vQ41_40 = vQ41_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_32 : Dense.pack (Q.drop 32) 6395 30 4 1 0 = vQ41_32 :=
  Dense.suffix (start := 32) (count := 8) qQ41_40 pQ41_32

private noncomputable def vQ41_24 : Nat :=
  sevenBlock! Q 6395 30 4 1 24 8 vQ41_32

private theorem pQ41_24 :
    Dense.pack ((Q.drop 24).take 8) 6395 30 4 1 vQ41_32 = vQ41_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_24 : Dense.pack (Q.drop 24) 6395 30 4 1 0 = vQ41_24 :=
  Dense.suffix (start := 24) (count := 8) qQ41_32 pQ41_24

private noncomputable def vQ41_16 : Nat :=
  sevenBlock! Q 6395 30 4 1 16 8 vQ41_24

private theorem pQ41_16 :
    Dense.pack ((Q.drop 16).take 8) 6395 30 4 1 vQ41_24 = vQ41_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_16 : Dense.pack (Q.drop 16) 6395 30 4 1 0 = vQ41_16 :=
  Dense.suffix (start := 16) (count := 8) qQ41_24 pQ41_16

private noncomputable def vQ41_8 : Nat :=
  sevenBlock! Q 6395 30 4 1 8 8 vQ41_16

private theorem pQ41_8 :
    Dense.pack ((Q.drop 8).take 8) 6395 30 4 1 vQ41_16 = vQ41_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_8 : Dense.pack (Q.drop 8) 6395 30 4 1 0 = vQ41_8 :=
  Dense.suffix (start := 8) (count := 8) qQ41_16 pQ41_8

private theorem pQ41_0 :
    Dense.pack (Q.take 8) 6395 30 4 1 vQ41_8 = result41 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ41_0 : Dense.pack Q 6395 30 4 1 0 = result41 :=
  Dense.first (count := 8) qQ41_8 pQ41_0

private theorem check41 : Dense.widePack P 6395 30 4 1 0 = Dense.widePack Q 6395 30 4 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP41_0,qQ41_0]

private noncomputable def vP42_132 : Nat :=
  sevenBlock! P 6395 13 4 2 132 5 0

private theorem qP42_132 : Dense.pack (P.drop 132) 6395 13 4 2 0 = vP42_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP42_120 : Nat :=
  sevenBlock! P 6395 13 4 2 120 12 vP42_132

private theorem pP42_120 :
    Dense.pack ((P.drop 120).take 12) 6395 13 4 2 vP42_132 = vP42_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_120 : Dense.pack (P.drop 120) 6395 13 4 2 0 = vP42_120 :=
  Dense.suffix (start := 120) (count := 12) qP42_132 pP42_120

private noncomputable def vP42_108 : Nat :=
  sevenBlock! P 6395 13 4 2 108 12 vP42_120

private theorem pP42_108 :
    Dense.pack ((P.drop 108).take 12) 6395 13 4 2 vP42_120 = vP42_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_108 : Dense.pack (P.drop 108) 6395 13 4 2 0 = vP42_108 :=
  Dense.suffix (start := 108) (count := 12) qP42_120 pP42_108

private noncomputable def vP42_96 : Nat :=
  sevenBlock! P 6395 13 4 2 96 12 vP42_108

private theorem pP42_96 :
    Dense.pack ((P.drop 96).take 12) 6395 13 4 2 vP42_108 = vP42_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_96 : Dense.pack (P.drop 96) 6395 13 4 2 0 = vP42_96 :=
  Dense.suffix (start := 96) (count := 12) qP42_108 pP42_96

private noncomputable def vP42_84 : Nat :=
  sevenBlock! P 6395 13 4 2 84 12 vP42_96

private theorem pP42_84 :
    Dense.pack ((P.drop 84).take 12) 6395 13 4 2 vP42_96 = vP42_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_84 : Dense.pack (P.drop 84) 6395 13 4 2 0 = vP42_84 :=
  Dense.suffix (start := 84) (count := 12) qP42_96 pP42_84

private noncomputable def vP42_72 : Nat :=
  sevenBlock! P 6395 13 4 2 72 12 vP42_84

private theorem pP42_72 :
    Dense.pack ((P.drop 72).take 12) 6395 13 4 2 vP42_84 = vP42_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_72 : Dense.pack (P.drop 72) 6395 13 4 2 0 = vP42_72 :=
  Dense.suffix (start := 72) (count := 12) qP42_84 pP42_72

private noncomputable def vP42_60 : Nat :=
  sevenBlock! P 6395 13 4 2 60 12 vP42_72

private theorem pP42_60 :
    Dense.pack ((P.drop 60).take 12) 6395 13 4 2 vP42_72 = vP42_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_60 : Dense.pack (P.drop 60) 6395 13 4 2 0 = vP42_60 :=
  Dense.suffix (start := 60) (count := 12) qP42_72 pP42_60

private noncomputable def vP42_48 : Nat :=
  sevenBlock! P 6395 13 4 2 48 12 vP42_60

private theorem pP42_48 :
    Dense.pack ((P.drop 48).take 12) 6395 13 4 2 vP42_60 = vP42_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_48 : Dense.pack (P.drop 48) 6395 13 4 2 0 = vP42_48 :=
  Dense.suffix (start := 48) (count := 12) qP42_60 pP42_48

private noncomputable def vP42_36 : Nat :=
  sevenBlock! P 6395 13 4 2 36 12 vP42_48

private theorem pP42_36 :
    Dense.pack ((P.drop 36).take 12) 6395 13 4 2 vP42_48 = vP42_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_36 : Dense.pack (P.drop 36) 6395 13 4 2 0 = vP42_36 :=
  Dense.suffix (start := 36) (count := 12) qP42_48 pP42_36

private noncomputable def vP42_24 : Nat :=
  sevenBlock! P 6395 13 4 2 24 12 vP42_36

private theorem pP42_24 :
    Dense.pack ((P.drop 24).take 12) 6395 13 4 2 vP42_36 = vP42_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_24 : Dense.pack (P.drop 24) 6395 13 4 2 0 = vP42_24 :=
  Dense.suffix (start := 24) (count := 12) qP42_36 pP42_24

private noncomputable def vP42_12 : Nat :=
  sevenBlock! P 6395 13 4 2 12 12 vP42_24

private theorem pP42_12 :
    Dense.pack ((P.drop 12).take 12) 6395 13 4 2 vP42_24 = vP42_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_12 : Dense.pack (P.drop 12) 6395 13 4 2 0 = vP42_12 :=
  Dense.suffix (start := 12) (count := 12) qP42_24 pP42_12

private noncomputable def result42 : Nat :=
  sevenBlock! P 6395 13 4 2 0 12 vP42_12

private theorem pP42_0 :
    Dense.pack (P.take 12) 6395 13 4 2 vP42_12 = result42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP42_0 : Dense.pack P 6395 13 4 2 0 = result42 :=
  Dense.first (count := 12) qP42_12 pP42_0

private noncomputable def vQ42_132 : Nat :=
  sevenBlock! Q 6395 13 4 2 132 5 0

private theorem qQ42_132 : Dense.pack (Q.drop 132) 6395 13 4 2 0 = vQ42_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ42_120 : Nat :=
  sevenBlock! Q 6395 13 4 2 120 12 vQ42_132

private theorem pQ42_120 :
    Dense.pack ((Q.drop 120).take 12) 6395 13 4 2 vQ42_132 = vQ42_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_120 : Dense.pack (Q.drop 120) 6395 13 4 2 0 = vQ42_120 :=
  Dense.suffix (start := 120) (count := 12) qQ42_132 pQ42_120

private noncomputable def vQ42_108 : Nat :=
  sevenBlock! Q 6395 13 4 2 108 12 vQ42_120

private theorem pQ42_108 :
    Dense.pack ((Q.drop 108).take 12) 6395 13 4 2 vQ42_120 = vQ42_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_108 : Dense.pack (Q.drop 108) 6395 13 4 2 0 = vQ42_108 :=
  Dense.suffix (start := 108) (count := 12) qQ42_120 pQ42_108

private noncomputable def vQ42_96 : Nat :=
  sevenBlock! Q 6395 13 4 2 96 12 vQ42_108

private theorem pQ42_96 :
    Dense.pack ((Q.drop 96).take 12) 6395 13 4 2 vQ42_108 = vQ42_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_96 : Dense.pack (Q.drop 96) 6395 13 4 2 0 = vQ42_96 :=
  Dense.suffix (start := 96) (count := 12) qQ42_108 pQ42_96

private noncomputable def vQ42_84 : Nat :=
  sevenBlock! Q 6395 13 4 2 84 12 vQ42_96

private theorem pQ42_84 :
    Dense.pack ((Q.drop 84).take 12) 6395 13 4 2 vQ42_96 = vQ42_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_84 : Dense.pack (Q.drop 84) 6395 13 4 2 0 = vQ42_84 :=
  Dense.suffix (start := 84) (count := 12) qQ42_96 pQ42_84

private noncomputable def vQ42_72 : Nat :=
  sevenBlock! Q 6395 13 4 2 72 12 vQ42_84

private theorem pQ42_72 :
    Dense.pack ((Q.drop 72).take 12) 6395 13 4 2 vQ42_84 = vQ42_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_72 : Dense.pack (Q.drop 72) 6395 13 4 2 0 = vQ42_72 :=
  Dense.suffix (start := 72) (count := 12) qQ42_84 pQ42_72

private noncomputable def vQ42_60 : Nat :=
  sevenBlock! Q 6395 13 4 2 60 12 vQ42_72

private theorem pQ42_60 :
    Dense.pack ((Q.drop 60).take 12) 6395 13 4 2 vQ42_72 = vQ42_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_60 : Dense.pack (Q.drop 60) 6395 13 4 2 0 = vQ42_60 :=
  Dense.suffix (start := 60) (count := 12) qQ42_72 pQ42_60

private noncomputable def vQ42_48 : Nat :=
  sevenBlock! Q 6395 13 4 2 48 12 vQ42_60

private theorem pQ42_48 :
    Dense.pack ((Q.drop 48).take 12) 6395 13 4 2 vQ42_60 = vQ42_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_48 : Dense.pack (Q.drop 48) 6395 13 4 2 0 = vQ42_48 :=
  Dense.suffix (start := 48) (count := 12) qQ42_60 pQ42_48

private noncomputable def vQ42_36 : Nat :=
  sevenBlock! Q 6395 13 4 2 36 12 vQ42_48

private theorem pQ42_36 :
    Dense.pack ((Q.drop 36).take 12) 6395 13 4 2 vQ42_48 = vQ42_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_36 : Dense.pack (Q.drop 36) 6395 13 4 2 0 = vQ42_36 :=
  Dense.suffix (start := 36) (count := 12) qQ42_48 pQ42_36

private noncomputable def vQ42_24 : Nat :=
  sevenBlock! Q 6395 13 4 2 24 12 vQ42_36

private theorem pQ42_24 :
    Dense.pack ((Q.drop 24).take 12) 6395 13 4 2 vQ42_36 = vQ42_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_24 : Dense.pack (Q.drop 24) 6395 13 4 2 0 = vQ42_24 :=
  Dense.suffix (start := 24) (count := 12) qQ42_36 pQ42_24

private noncomputable def vQ42_12 : Nat :=
  sevenBlock! Q 6395 13 4 2 12 12 vQ42_24

private theorem pQ42_12 :
    Dense.pack ((Q.drop 12).take 12) 6395 13 4 2 vQ42_24 = vQ42_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_12 : Dense.pack (Q.drop 12) 6395 13 4 2 0 = vQ42_12 :=
  Dense.suffix (start := 12) (count := 12) qQ42_24 pQ42_12

private theorem pQ42_0 :
    Dense.pack (Q.take 12) 6395 13 4 2 vQ42_12 = result42 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ42_0 : Dense.pack Q 6395 13 4 2 0 = result42 :=
  Dense.first (count := 12) qQ42_12 pQ42_0

private theorem check42 : Dense.widePack P 6395 13 4 2 0 = Dense.widePack Q 6395 13 4 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP42_0,qQ42_0]

private noncomputable def vP43_136 : Nat :=
  sevenBlock! P 6395 37 4 3 136 1 0

private theorem qP43_136 : Dense.pack (P.drop 136) 6395 37 4 3 0 = vP43_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP43_128 : Nat :=
  sevenBlock! P 6395 37 4 3 128 8 vP43_136

private theorem pP43_128 :
    Dense.pack ((P.drop 128).take 8) 6395 37 4 3 vP43_136 = vP43_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_128 : Dense.pack (P.drop 128) 6395 37 4 3 0 = vP43_128 :=
  Dense.suffix (start := 128) (count := 8) qP43_136 pP43_128

private noncomputable def vP43_120 : Nat :=
  sevenBlock! P 6395 37 4 3 120 8 vP43_128

private theorem pP43_120 :
    Dense.pack ((P.drop 120).take 8) 6395 37 4 3 vP43_128 = vP43_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_120 : Dense.pack (P.drop 120) 6395 37 4 3 0 = vP43_120 :=
  Dense.suffix (start := 120) (count := 8) qP43_128 pP43_120

private noncomputable def vP43_112 : Nat :=
  sevenBlock! P 6395 37 4 3 112 8 vP43_120

private theorem pP43_112 :
    Dense.pack ((P.drop 112).take 8) 6395 37 4 3 vP43_120 = vP43_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_112 : Dense.pack (P.drop 112) 6395 37 4 3 0 = vP43_112 :=
  Dense.suffix (start := 112) (count := 8) qP43_120 pP43_112

private noncomputable def vP43_104 : Nat :=
  sevenBlock! P 6395 37 4 3 104 8 vP43_112

private theorem pP43_104 :
    Dense.pack ((P.drop 104).take 8) 6395 37 4 3 vP43_112 = vP43_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_104 : Dense.pack (P.drop 104) 6395 37 4 3 0 = vP43_104 :=
  Dense.suffix (start := 104) (count := 8) qP43_112 pP43_104

private noncomputable def vP43_96 : Nat :=
  sevenBlock! P 6395 37 4 3 96 8 vP43_104

private theorem pP43_96 :
    Dense.pack ((P.drop 96).take 8) 6395 37 4 3 vP43_104 = vP43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_96 : Dense.pack (P.drop 96) 6395 37 4 3 0 = vP43_96 :=
  Dense.suffix (start := 96) (count := 8) qP43_104 pP43_96

private noncomputable def vP43_88 : Nat :=
  sevenBlock! P 6395 37 4 3 88 8 vP43_96

private theorem pP43_88 :
    Dense.pack ((P.drop 88).take 8) 6395 37 4 3 vP43_96 = vP43_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_88 : Dense.pack (P.drop 88) 6395 37 4 3 0 = vP43_88 :=
  Dense.suffix (start := 88) (count := 8) qP43_96 pP43_88

private noncomputable def vP43_80 : Nat :=
  sevenBlock! P 6395 37 4 3 80 8 vP43_88

private theorem pP43_80 :
    Dense.pack ((P.drop 80).take 8) 6395 37 4 3 vP43_88 = vP43_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_80 : Dense.pack (P.drop 80) 6395 37 4 3 0 = vP43_80 :=
  Dense.suffix (start := 80) (count := 8) qP43_88 pP43_80

private noncomputable def vP43_72 : Nat :=
  sevenBlock! P 6395 37 4 3 72 8 vP43_80

private theorem pP43_72 :
    Dense.pack ((P.drop 72).take 8) 6395 37 4 3 vP43_80 = vP43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_72 : Dense.pack (P.drop 72) 6395 37 4 3 0 = vP43_72 :=
  Dense.suffix (start := 72) (count := 8) qP43_80 pP43_72

private noncomputable def vP43_64 : Nat :=
  sevenBlock! P 6395 37 4 3 64 8 vP43_72

private theorem pP43_64 :
    Dense.pack ((P.drop 64).take 8) 6395 37 4 3 vP43_72 = vP43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_64 : Dense.pack (P.drop 64) 6395 37 4 3 0 = vP43_64 :=
  Dense.suffix (start := 64) (count := 8) qP43_72 pP43_64

private noncomputable def vP43_56 : Nat :=
  sevenBlock! P 6395 37 4 3 56 8 vP43_64

private theorem pP43_56 :
    Dense.pack ((P.drop 56).take 8) 6395 37 4 3 vP43_64 = vP43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_56 : Dense.pack (P.drop 56) 6395 37 4 3 0 = vP43_56 :=
  Dense.suffix (start := 56) (count := 8) qP43_64 pP43_56

private noncomputable def vP43_48 : Nat :=
  sevenBlock! P 6395 37 4 3 48 8 vP43_56

private theorem pP43_48 :
    Dense.pack ((P.drop 48).take 8) 6395 37 4 3 vP43_56 = vP43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_48 : Dense.pack (P.drop 48) 6395 37 4 3 0 = vP43_48 :=
  Dense.suffix (start := 48) (count := 8) qP43_56 pP43_48

private noncomputable def vP43_40 : Nat :=
  sevenBlock! P 6395 37 4 3 40 8 vP43_48

private theorem pP43_40 :
    Dense.pack ((P.drop 40).take 8) 6395 37 4 3 vP43_48 = vP43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_40 : Dense.pack (P.drop 40) 6395 37 4 3 0 = vP43_40 :=
  Dense.suffix (start := 40) (count := 8) qP43_48 pP43_40

private noncomputable def vP43_32 : Nat :=
  sevenBlock! P 6395 37 4 3 32 8 vP43_40

private theorem pP43_32 :
    Dense.pack ((P.drop 32).take 8) 6395 37 4 3 vP43_40 = vP43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_32 : Dense.pack (P.drop 32) 6395 37 4 3 0 = vP43_32 :=
  Dense.suffix (start := 32) (count := 8) qP43_40 pP43_32

private noncomputable def vP43_24 : Nat :=
  sevenBlock! P 6395 37 4 3 24 8 vP43_32

private theorem pP43_24 :
    Dense.pack ((P.drop 24).take 8) 6395 37 4 3 vP43_32 = vP43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_24 : Dense.pack (P.drop 24) 6395 37 4 3 0 = vP43_24 :=
  Dense.suffix (start := 24) (count := 8) qP43_32 pP43_24

private noncomputable def vP43_16 : Nat :=
  sevenBlock! P 6395 37 4 3 16 8 vP43_24

private theorem pP43_16 :
    Dense.pack ((P.drop 16).take 8) 6395 37 4 3 vP43_24 = vP43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_16 : Dense.pack (P.drop 16) 6395 37 4 3 0 = vP43_16 :=
  Dense.suffix (start := 16) (count := 8) qP43_24 pP43_16

private noncomputable def vP43_8 : Nat :=
  sevenBlock! P 6395 37 4 3 8 8 vP43_16

private theorem pP43_8 :
    Dense.pack ((P.drop 8).take 8) 6395 37 4 3 vP43_16 = vP43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_8 : Dense.pack (P.drop 8) 6395 37 4 3 0 = vP43_8 :=
  Dense.suffix (start := 8) (count := 8) qP43_16 pP43_8

private noncomputable def result43 : Nat :=
  sevenBlock! P 6395 37 4 3 0 8 vP43_8

private theorem pP43_0 :
    Dense.pack (P.take 8) 6395 37 4 3 vP43_8 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP43_0 : Dense.pack P 6395 37 4 3 0 = result43 :=
  Dense.first (count := 8) qP43_8 pP43_0

private noncomputable def vQ43_136 : Nat :=
  sevenBlock! Q 6395 37 4 3 136 1 0

private theorem qQ43_136 : Dense.pack (Q.drop 136) 6395 37 4 3 0 = vQ43_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ43_128 : Nat :=
  sevenBlock! Q 6395 37 4 3 128 8 vQ43_136

private theorem pQ43_128 :
    Dense.pack ((Q.drop 128).take 8) 6395 37 4 3 vQ43_136 = vQ43_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_128 : Dense.pack (Q.drop 128) 6395 37 4 3 0 = vQ43_128 :=
  Dense.suffix (start := 128) (count := 8) qQ43_136 pQ43_128

private noncomputable def vQ43_120 : Nat :=
  sevenBlock! Q 6395 37 4 3 120 8 vQ43_128

private theorem pQ43_120 :
    Dense.pack ((Q.drop 120).take 8) 6395 37 4 3 vQ43_128 = vQ43_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_120 : Dense.pack (Q.drop 120) 6395 37 4 3 0 = vQ43_120 :=
  Dense.suffix (start := 120) (count := 8) qQ43_128 pQ43_120

private noncomputable def vQ43_112 : Nat :=
  sevenBlock! Q 6395 37 4 3 112 8 vQ43_120

private theorem pQ43_112 :
    Dense.pack ((Q.drop 112).take 8) 6395 37 4 3 vQ43_120 = vQ43_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_112 : Dense.pack (Q.drop 112) 6395 37 4 3 0 = vQ43_112 :=
  Dense.suffix (start := 112) (count := 8) qQ43_120 pQ43_112

private noncomputable def vQ43_104 : Nat :=
  sevenBlock! Q 6395 37 4 3 104 8 vQ43_112

private theorem pQ43_104 :
    Dense.pack ((Q.drop 104).take 8) 6395 37 4 3 vQ43_112 = vQ43_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_104 : Dense.pack (Q.drop 104) 6395 37 4 3 0 = vQ43_104 :=
  Dense.suffix (start := 104) (count := 8) qQ43_112 pQ43_104

private noncomputable def vQ43_96 : Nat :=
  sevenBlock! Q 6395 37 4 3 96 8 vQ43_104

private theorem pQ43_96 :
    Dense.pack ((Q.drop 96).take 8) 6395 37 4 3 vQ43_104 = vQ43_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_96 : Dense.pack (Q.drop 96) 6395 37 4 3 0 = vQ43_96 :=
  Dense.suffix (start := 96) (count := 8) qQ43_104 pQ43_96

private noncomputable def vQ43_88 : Nat :=
  sevenBlock! Q 6395 37 4 3 88 8 vQ43_96

private theorem pQ43_88 :
    Dense.pack ((Q.drop 88).take 8) 6395 37 4 3 vQ43_96 = vQ43_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_88 : Dense.pack (Q.drop 88) 6395 37 4 3 0 = vQ43_88 :=
  Dense.suffix (start := 88) (count := 8) qQ43_96 pQ43_88

private noncomputable def vQ43_80 : Nat :=
  sevenBlock! Q 6395 37 4 3 80 8 vQ43_88

private theorem pQ43_80 :
    Dense.pack ((Q.drop 80).take 8) 6395 37 4 3 vQ43_88 = vQ43_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_80 : Dense.pack (Q.drop 80) 6395 37 4 3 0 = vQ43_80 :=
  Dense.suffix (start := 80) (count := 8) qQ43_88 pQ43_80

private noncomputable def vQ43_72 : Nat :=
  sevenBlock! Q 6395 37 4 3 72 8 vQ43_80

private theorem pQ43_72 :
    Dense.pack ((Q.drop 72).take 8) 6395 37 4 3 vQ43_80 = vQ43_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_72 : Dense.pack (Q.drop 72) 6395 37 4 3 0 = vQ43_72 :=
  Dense.suffix (start := 72) (count := 8) qQ43_80 pQ43_72

private noncomputable def vQ43_64 : Nat :=
  sevenBlock! Q 6395 37 4 3 64 8 vQ43_72

private theorem pQ43_64 :
    Dense.pack ((Q.drop 64).take 8) 6395 37 4 3 vQ43_72 = vQ43_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_64 : Dense.pack (Q.drop 64) 6395 37 4 3 0 = vQ43_64 :=
  Dense.suffix (start := 64) (count := 8) qQ43_72 pQ43_64

private noncomputable def vQ43_56 : Nat :=
  sevenBlock! Q 6395 37 4 3 56 8 vQ43_64

private theorem pQ43_56 :
    Dense.pack ((Q.drop 56).take 8) 6395 37 4 3 vQ43_64 = vQ43_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_56 : Dense.pack (Q.drop 56) 6395 37 4 3 0 = vQ43_56 :=
  Dense.suffix (start := 56) (count := 8) qQ43_64 pQ43_56

private noncomputable def vQ43_48 : Nat :=
  sevenBlock! Q 6395 37 4 3 48 8 vQ43_56

private theorem pQ43_48 :
    Dense.pack ((Q.drop 48).take 8) 6395 37 4 3 vQ43_56 = vQ43_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_48 : Dense.pack (Q.drop 48) 6395 37 4 3 0 = vQ43_48 :=
  Dense.suffix (start := 48) (count := 8) qQ43_56 pQ43_48

private noncomputable def vQ43_40 : Nat :=
  sevenBlock! Q 6395 37 4 3 40 8 vQ43_48

private theorem pQ43_40 :
    Dense.pack ((Q.drop 40).take 8) 6395 37 4 3 vQ43_48 = vQ43_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_40 : Dense.pack (Q.drop 40) 6395 37 4 3 0 = vQ43_40 :=
  Dense.suffix (start := 40) (count := 8) qQ43_48 pQ43_40

private noncomputable def vQ43_32 : Nat :=
  sevenBlock! Q 6395 37 4 3 32 8 vQ43_40

private theorem pQ43_32 :
    Dense.pack ((Q.drop 32).take 8) 6395 37 4 3 vQ43_40 = vQ43_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_32 : Dense.pack (Q.drop 32) 6395 37 4 3 0 = vQ43_32 :=
  Dense.suffix (start := 32) (count := 8) qQ43_40 pQ43_32

private noncomputable def vQ43_24 : Nat :=
  sevenBlock! Q 6395 37 4 3 24 8 vQ43_32

private theorem pQ43_24 :
    Dense.pack ((Q.drop 24).take 8) 6395 37 4 3 vQ43_32 = vQ43_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_24 : Dense.pack (Q.drop 24) 6395 37 4 3 0 = vQ43_24 :=
  Dense.suffix (start := 24) (count := 8) qQ43_32 pQ43_24

private noncomputable def vQ43_16 : Nat :=
  sevenBlock! Q 6395 37 4 3 16 8 vQ43_24

private theorem pQ43_16 :
    Dense.pack ((Q.drop 16).take 8) 6395 37 4 3 vQ43_24 = vQ43_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_16 : Dense.pack (Q.drop 16) 6395 37 4 3 0 = vQ43_16 :=
  Dense.suffix (start := 16) (count := 8) qQ43_24 pQ43_16

private noncomputable def vQ43_8 : Nat :=
  sevenBlock! Q 6395 37 4 3 8 8 vQ43_16

private theorem pQ43_8 :
    Dense.pack ((Q.drop 8).take 8) 6395 37 4 3 vQ43_16 = vQ43_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_8 : Dense.pack (Q.drop 8) 6395 37 4 3 0 = vQ43_8 :=
  Dense.suffix (start := 8) (count := 8) qQ43_16 pQ43_8

private theorem pQ43_0 :
    Dense.pack (Q.take 8) 6395 37 4 3 vQ43_8 = result43 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ43_0 : Dense.pack Q 6395 37 4 3 0 = result43 :=
  Dense.first (count := 8) qQ43_8 pQ43_0

private theorem check43 : Dense.widePack P 6395 37 4 3 0 = Dense.widePack Q 6395 37 4 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP43_0,qQ43_0]

theorem rowB4 : Signed.testRow P Q 6395 m axis 4 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 4 := ht
  interval_cases t
  · exact Or.inr check40
  · exact Or.inr check41
  · exact Or.inr check42
  · exact Or.inr check43

end Erdos699.Peaks.Eight.Sides1602.P136
