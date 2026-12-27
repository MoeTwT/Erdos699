module

public import Erdos699.EightOrd6210Poly142BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 2 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord6210.P142
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private theorem check20 : Dense.widePack P 4419 8 2 0 0 = Dense.widePack Q 4419 8 2 0 0 := by
  decide +kernel

private noncomputable def vP21_136 : Nat :=
  sevenBlock! P 4419 35 2 1 136 7 0

private theorem qP21_136 : Dense.pack (P.drop 136) 4419 35 2 1 0 = vP21_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP21_128 : Nat :=
  sevenBlock! P 4419 35 2 1 128 8 vP21_136

private theorem pP21_128 :
    Dense.pack ((P.drop 128).take 8) 4419 35 2 1 vP21_136 = vP21_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_128 : Dense.pack (P.drop 128) 4419 35 2 1 0 = vP21_128 :=
  Dense.suffix (start := 128) (count := 8) qP21_136 pP21_128

private noncomputable def vP21_120 : Nat :=
  sevenBlock! P 4419 35 2 1 120 8 vP21_128

private theorem pP21_120 :
    Dense.pack ((P.drop 120).take 8) 4419 35 2 1 vP21_128 = vP21_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_120 : Dense.pack (P.drop 120) 4419 35 2 1 0 = vP21_120 :=
  Dense.suffix (start := 120) (count := 8) qP21_128 pP21_120

private noncomputable def vP21_112 : Nat :=
  sevenBlock! P 4419 35 2 1 112 8 vP21_120

private theorem pP21_112 :
    Dense.pack ((P.drop 112).take 8) 4419 35 2 1 vP21_120 = vP21_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_112 : Dense.pack (P.drop 112) 4419 35 2 1 0 = vP21_112 :=
  Dense.suffix (start := 112) (count := 8) qP21_120 pP21_112

private noncomputable def vP21_104 : Nat :=
  sevenBlock! P 4419 35 2 1 104 8 vP21_112

private theorem pP21_104 :
    Dense.pack ((P.drop 104).take 8) 4419 35 2 1 vP21_112 = vP21_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_104 : Dense.pack (P.drop 104) 4419 35 2 1 0 = vP21_104 :=
  Dense.suffix (start := 104) (count := 8) qP21_112 pP21_104

private noncomputable def vP21_96 : Nat :=
  sevenBlock! P 4419 35 2 1 96 8 vP21_104

private theorem pP21_96 :
    Dense.pack ((P.drop 96).take 8) 4419 35 2 1 vP21_104 = vP21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_96 : Dense.pack (P.drop 96) 4419 35 2 1 0 = vP21_96 :=
  Dense.suffix (start := 96) (count := 8) qP21_104 pP21_96

private noncomputable def vP21_88 : Nat :=
  sevenBlock! P 4419 35 2 1 88 8 vP21_96

private theorem pP21_88 :
    Dense.pack ((P.drop 88).take 8) 4419 35 2 1 vP21_96 = vP21_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_88 : Dense.pack (P.drop 88) 4419 35 2 1 0 = vP21_88 :=
  Dense.suffix (start := 88) (count := 8) qP21_96 pP21_88

private noncomputable def vP21_80 : Nat :=
  sevenBlock! P 4419 35 2 1 80 8 vP21_88

private theorem pP21_80 :
    Dense.pack ((P.drop 80).take 8) 4419 35 2 1 vP21_88 = vP21_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_80 : Dense.pack (P.drop 80) 4419 35 2 1 0 = vP21_80 :=
  Dense.suffix (start := 80) (count := 8) qP21_88 pP21_80

private noncomputable def vP21_72 : Nat :=
  sevenBlock! P 4419 35 2 1 72 8 vP21_80

private theorem pP21_72 :
    Dense.pack ((P.drop 72).take 8) 4419 35 2 1 vP21_80 = vP21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_72 : Dense.pack (P.drop 72) 4419 35 2 1 0 = vP21_72 :=
  Dense.suffix (start := 72) (count := 8) qP21_80 pP21_72

private noncomputable def vP21_64 : Nat :=
  sevenBlock! P 4419 35 2 1 64 8 vP21_72

private theorem pP21_64 :
    Dense.pack ((P.drop 64).take 8) 4419 35 2 1 vP21_72 = vP21_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_64 : Dense.pack (P.drop 64) 4419 35 2 1 0 = vP21_64 :=
  Dense.suffix (start := 64) (count := 8) qP21_72 pP21_64

private noncomputable def vP21_56 : Nat :=
  sevenBlock! P 4419 35 2 1 56 8 vP21_64

private theorem pP21_56 :
    Dense.pack ((P.drop 56).take 8) 4419 35 2 1 vP21_64 = vP21_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_56 : Dense.pack (P.drop 56) 4419 35 2 1 0 = vP21_56 :=
  Dense.suffix (start := 56) (count := 8) qP21_64 pP21_56

private noncomputable def vP21_48 : Nat :=
  sevenBlock! P 4419 35 2 1 48 8 vP21_56

private theorem pP21_48 :
    Dense.pack ((P.drop 48).take 8) 4419 35 2 1 vP21_56 = vP21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_48 : Dense.pack (P.drop 48) 4419 35 2 1 0 = vP21_48 :=
  Dense.suffix (start := 48) (count := 8) qP21_56 pP21_48

private noncomputable def vP21_40 : Nat :=
  sevenBlock! P 4419 35 2 1 40 8 vP21_48

private theorem pP21_40 :
    Dense.pack ((P.drop 40).take 8) 4419 35 2 1 vP21_48 = vP21_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_40 : Dense.pack (P.drop 40) 4419 35 2 1 0 = vP21_40 :=
  Dense.suffix (start := 40) (count := 8) qP21_48 pP21_40

private noncomputable def vP21_32 : Nat :=
  sevenBlock! P 4419 35 2 1 32 8 vP21_40

private theorem pP21_32 :
    Dense.pack ((P.drop 32).take 8) 4419 35 2 1 vP21_40 = vP21_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_32 : Dense.pack (P.drop 32) 4419 35 2 1 0 = vP21_32 :=
  Dense.suffix (start := 32) (count := 8) qP21_40 pP21_32

private noncomputable def vP21_24 : Nat :=
  sevenBlock! P 4419 35 2 1 24 8 vP21_32

private theorem pP21_24 :
    Dense.pack ((P.drop 24).take 8) 4419 35 2 1 vP21_32 = vP21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_24 : Dense.pack (P.drop 24) 4419 35 2 1 0 = vP21_24 :=
  Dense.suffix (start := 24) (count := 8) qP21_32 pP21_24

private noncomputable def vP21_16 : Nat :=
  sevenBlock! P 4419 35 2 1 16 8 vP21_24

private theorem pP21_16 :
    Dense.pack ((P.drop 16).take 8) 4419 35 2 1 vP21_24 = vP21_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_16 : Dense.pack (P.drop 16) 4419 35 2 1 0 = vP21_16 :=
  Dense.suffix (start := 16) (count := 8) qP21_24 pP21_16

private noncomputable def vP21_8 : Nat :=
  sevenBlock! P 4419 35 2 1 8 8 vP21_16

private theorem pP21_8 :
    Dense.pack ((P.drop 8).take 8) 4419 35 2 1 vP21_16 = vP21_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_8 : Dense.pack (P.drop 8) 4419 35 2 1 0 = vP21_8 :=
  Dense.suffix (start := 8) (count := 8) qP21_16 pP21_8

private noncomputable def result21 : Nat :=
  sevenBlock! P 4419 35 2 1 0 8 vP21_8

private theorem pP21_0 :
    Dense.pack (P.take 8) 4419 35 2 1 vP21_8 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_0 : Dense.pack P 4419 35 2 1 0 = result21 :=
  Dense.first (count := 8) qP21_8 pP21_0

private noncomputable def vQ21_136 : Nat :=
  sevenBlock! Q 4419 35 2 1 136 7 0

private theorem qQ21_136 : Dense.pack (Q.drop 136) 4419 35 2 1 0 = vQ21_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ21_128 : Nat :=
  sevenBlock! Q 4419 35 2 1 128 8 vQ21_136

private theorem pQ21_128 :
    Dense.pack ((Q.drop 128).take 8) 4419 35 2 1 vQ21_136 = vQ21_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_128 : Dense.pack (Q.drop 128) 4419 35 2 1 0 = vQ21_128 :=
  Dense.suffix (start := 128) (count := 8) qQ21_136 pQ21_128

private noncomputable def vQ21_120 : Nat :=
  sevenBlock! Q 4419 35 2 1 120 8 vQ21_128

private theorem pQ21_120 :
    Dense.pack ((Q.drop 120).take 8) 4419 35 2 1 vQ21_128 = vQ21_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_120 : Dense.pack (Q.drop 120) 4419 35 2 1 0 = vQ21_120 :=
  Dense.suffix (start := 120) (count := 8) qQ21_128 pQ21_120

private noncomputable def vQ21_112 : Nat :=
  sevenBlock! Q 4419 35 2 1 112 8 vQ21_120

private theorem pQ21_112 :
    Dense.pack ((Q.drop 112).take 8) 4419 35 2 1 vQ21_120 = vQ21_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_112 : Dense.pack (Q.drop 112) 4419 35 2 1 0 = vQ21_112 :=
  Dense.suffix (start := 112) (count := 8) qQ21_120 pQ21_112

private noncomputable def vQ21_104 : Nat :=
  sevenBlock! Q 4419 35 2 1 104 8 vQ21_112

private theorem pQ21_104 :
    Dense.pack ((Q.drop 104).take 8) 4419 35 2 1 vQ21_112 = vQ21_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_104 : Dense.pack (Q.drop 104) 4419 35 2 1 0 = vQ21_104 :=
  Dense.suffix (start := 104) (count := 8) qQ21_112 pQ21_104

private noncomputable def vQ21_96 : Nat :=
  sevenBlock! Q 4419 35 2 1 96 8 vQ21_104

private theorem pQ21_96 :
    Dense.pack ((Q.drop 96).take 8) 4419 35 2 1 vQ21_104 = vQ21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_96 : Dense.pack (Q.drop 96) 4419 35 2 1 0 = vQ21_96 :=
  Dense.suffix (start := 96) (count := 8) qQ21_104 pQ21_96

private noncomputable def vQ21_88 : Nat :=
  sevenBlock! Q 4419 35 2 1 88 8 vQ21_96

private theorem pQ21_88 :
    Dense.pack ((Q.drop 88).take 8) 4419 35 2 1 vQ21_96 = vQ21_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_88 : Dense.pack (Q.drop 88) 4419 35 2 1 0 = vQ21_88 :=
  Dense.suffix (start := 88) (count := 8) qQ21_96 pQ21_88

private noncomputable def vQ21_80 : Nat :=
  sevenBlock! Q 4419 35 2 1 80 8 vQ21_88

private theorem pQ21_80 :
    Dense.pack ((Q.drop 80).take 8) 4419 35 2 1 vQ21_88 = vQ21_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_80 : Dense.pack (Q.drop 80) 4419 35 2 1 0 = vQ21_80 :=
  Dense.suffix (start := 80) (count := 8) qQ21_88 pQ21_80

private noncomputable def vQ21_72 : Nat :=
  sevenBlock! Q 4419 35 2 1 72 8 vQ21_80

private theorem pQ21_72 :
    Dense.pack ((Q.drop 72).take 8) 4419 35 2 1 vQ21_80 = vQ21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_72 : Dense.pack (Q.drop 72) 4419 35 2 1 0 = vQ21_72 :=
  Dense.suffix (start := 72) (count := 8) qQ21_80 pQ21_72

private noncomputable def vQ21_64 : Nat :=
  sevenBlock! Q 4419 35 2 1 64 8 vQ21_72

private theorem pQ21_64 :
    Dense.pack ((Q.drop 64).take 8) 4419 35 2 1 vQ21_72 = vQ21_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_64 : Dense.pack (Q.drop 64) 4419 35 2 1 0 = vQ21_64 :=
  Dense.suffix (start := 64) (count := 8) qQ21_72 pQ21_64

private noncomputable def vQ21_56 : Nat :=
  sevenBlock! Q 4419 35 2 1 56 8 vQ21_64

private theorem pQ21_56 :
    Dense.pack ((Q.drop 56).take 8) 4419 35 2 1 vQ21_64 = vQ21_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_56 : Dense.pack (Q.drop 56) 4419 35 2 1 0 = vQ21_56 :=
  Dense.suffix (start := 56) (count := 8) qQ21_64 pQ21_56

private noncomputable def vQ21_48 : Nat :=
  sevenBlock! Q 4419 35 2 1 48 8 vQ21_56

private theorem pQ21_48 :
    Dense.pack ((Q.drop 48).take 8) 4419 35 2 1 vQ21_56 = vQ21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_48 : Dense.pack (Q.drop 48) 4419 35 2 1 0 = vQ21_48 :=
  Dense.suffix (start := 48) (count := 8) qQ21_56 pQ21_48

private noncomputable def vQ21_40 : Nat :=
  sevenBlock! Q 4419 35 2 1 40 8 vQ21_48

private theorem pQ21_40 :
    Dense.pack ((Q.drop 40).take 8) 4419 35 2 1 vQ21_48 = vQ21_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_40 : Dense.pack (Q.drop 40) 4419 35 2 1 0 = vQ21_40 :=
  Dense.suffix (start := 40) (count := 8) qQ21_48 pQ21_40

private noncomputable def vQ21_32 : Nat :=
  sevenBlock! Q 4419 35 2 1 32 8 vQ21_40

private theorem pQ21_32 :
    Dense.pack ((Q.drop 32).take 8) 4419 35 2 1 vQ21_40 = vQ21_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_32 : Dense.pack (Q.drop 32) 4419 35 2 1 0 = vQ21_32 :=
  Dense.suffix (start := 32) (count := 8) qQ21_40 pQ21_32

private noncomputable def vQ21_24 : Nat :=
  sevenBlock! Q 4419 35 2 1 24 8 vQ21_32

private theorem pQ21_24 :
    Dense.pack ((Q.drop 24).take 8) 4419 35 2 1 vQ21_32 = vQ21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_24 : Dense.pack (Q.drop 24) 4419 35 2 1 0 = vQ21_24 :=
  Dense.suffix (start := 24) (count := 8) qQ21_32 pQ21_24

private noncomputable def vQ21_16 : Nat :=
  sevenBlock! Q 4419 35 2 1 16 8 vQ21_24

private theorem pQ21_16 :
    Dense.pack ((Q.drop 16).take 8) 4419 35 2 1 vQ21_24 = vQ21_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_16 : Dense.pack (Q.drop 16) 4419 35 2 1 0 = vQ21_16 :=
  Dense.suffix (start := 16) (count := 8) qQ21_24 pQ21_16

private noncomputable def vQ21_8 : Nat :=
  sevenBlock! Q 4419 35 2 1 8 8 vQ21_16

private theorem pQ21_8 :
    Dense.pack ((Q.drop 8).take 8) 4419 35 2 1 vQ21_16 = vQ21_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_8 : Dense.pack (Q.drop 8) 4419 35 2 1 0 = vQ21_8 :=
  Dense.suffix (start := 8) (count := 8) qQ21_16 pQ21_8

private theorem pQ21_0 :
    Dense.pack (Q.take 8) 4419 35 2 1 vQ21_8 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_0 : Dense.pack Q 4419 35 2 1 0 = result21 :=
  Dense.first (count := 8) qQ21_8 pQ21_0

private theorem check21 : Dense.widePack P 4419 35 2 1 0 = Dense.widePack Q 4419 35 2 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP21_0,qQ21_0]

private noncomputable def vP22_136 : Nat :=
  sevenBlock! P 4419 28 2 2 136 7 0

private theorem qP22_136 : Dense.pack (P.drop 136) 4419 28 2 2 0 = vP22_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP22_128 : Nat :=
  sevenBlock! P 4419 28 2 2 128 8 vP22_136

private theorem pP22_128 :
    Dense.pack ((P.drop 128).take 8) 4419 28 2 2 vP22_136 = vP22_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_128 : Dense.pack (P.drop 128) 4419 28 2 2 0 = vP22_128 :=
  Dense.suffix (start := 128) (count := 8) qP22_136 pP22_128

private noncomputable def vP22_120 : Nat :=
  sevenBlock! P 4419 28 2 2 120 8 vP22_128

private theorem pP22_120 :
    Dense.pack ((P.drop 120).take 8) 4419 28 2 2 vP22_128 = vP22_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_120 : Dense.pack (P.drop 120) 4419 28 2 2 0 = vP22_120 :=
  Dense.suffix (start := 120) (count := 8) qP22_128 pP22_120

private noncomputable def vP22_112 : Nat :=
  sevenBlock! P 4419 28 2 2 112 8 vP22_120

private theorem pP22_112 :
    Dense.pack ((P.drop 112).take 8) 4419 28 2 2 vP22_120 = vP22_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_112 : Dense.pack (P.drop 112) 4419 28 2 2 0 = vP22_112 :=
  Dense.suffix (start := 112) (count := 8) qP22_120 pP22_112

private noncomputable def vP22_104 : Nat :=
  sevenBlock! P 4419 28 2 2 104 8 vP22_112

private theorem pP22_104 :
    Dense.pack ((P.drop 104).take 8) 4419 28 2 2 vP22_112 = vP22_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_104 : Dense.pack (P.drop 104) 4419 28 2 2 0 = vP22_104 :=
  Dense.suffix (start := 104) (count := 8) qP22_112 pP22_104

private noncomputable def vP22_96 : Nat :=
  sevenBlock! P 4419 28 2 2 96 8 vP22_104

private theorem pP22_96 :
    Dense.pack ((P.drop 96).take 8) 4419 28 2 2 vP22_104 = vP22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_96 : Dense.pack (P.drop 96) 4419 28 2 2 0 = vP22_96 :=
  Dense.suffix (start := 96) (count := 8) qP22_104 pP22_96

private noncomputable def vP22_88 : Nat :=
  sevenBlock! P 4419 28 2 2 88 8 vP22_96

private theorem pP22_88 :
    Dense.pack ((P.drop 88).take 8) 4419 28 2 2 vP22_96 = vP22_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_88 : Dense.pack (P.drop 88) 4419 28 2 2 0 = vP22_88 :=
  Dense.suffix (start := 88) (count := 8) qP22_96 pP22_88

private noncomputable def vP22_80 : Nat :=
  sevenBlock! P 4419 28 2 2 80 8 vP22_88

private theorem pP22_80 :
    Dense.pack ((P.drop 80).take 8) 4419 28 2 2 vP22_88 = vP22_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_80 : Dense.pack (P.drop 80) 4419 28 2 2 0 = vP22_80 :=
  Dense.suffix (start := 80) (count := 8) qP22_88 pP22_80

private noncomputable def vP22_72 : Nat :=
  sevenBlock! P 4419 28 2 2 72 8 vP22_80

private theorem pP22_72 :
    Dense.pack ((P.drop 72).take 8) 4419 28 2 2 vP22_80 = vP22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_72 : Dense.pack (P.drop 72) 4419 28 2 2 0 = vP22_72 :=
  Dense.suffix (start := 72) (count := 8) qP22_80 pP22_72

private noncomputable def vP22_64 : Nat :=
  sevenBlock! P 4419 28 2 2 64 8 vP22_72

private theorem pP22_64 :
    Dense.pack ((P.drop 64).take 8) 4419 28 2 2 vP22_72 = vP22_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_64 : Dense.pack (P.drop 64) 4419 28 2 2 0 = vP22_64 :=
  Dense.suffix (start := 64) (count := 8) qP22_72 pP22_64

private noncomputable def vP22_56 : Nat :=
  sevenBlock! P 4419 28 2 2 56 8 vP22_64

private theorem pP22_56 :
    Dense.pack ((P.drop 56).take 8) 4419 28 2 2 vP22_64 = vP22_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_56 : Dense.pack (P.drop 56) 4419 28 2 2 0 = vP22_56 :=
  Dense.suffix (start := 56) (count := 8) qP22_64 pP22_56

private noncomputable def vP22_48 : Nat :=
  sevenBlock! P 4419 28 2 2 48 8 vP22_56

private theorem pP22_48 :
    Dense.pack ((P.drop 48).take 8) 4419 28 2 2 vP22_56 = vP22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_48 : Dense.pack (P.drop 48) 4419 28 2 2 0 = vP22_48 :=
  Dense.suffix (start := 48) (count := 8) qP22_56 pP22_48

private noncomputable def vP22_40 : Nat :=
  sevenBlock! P 4419 28 2 2 40 8 vP22_48

private theorem pP22_40 :
    Dense.pack ((P.drop 40).take 8) 4419 28 2 2 vP22_48 = vP22_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_40 : Dense.pack (P.drop 40) 4419 28 2 2 0 = vP22_40 :=
  Dense.suffix (start := 40) (count := 8) qP22_48 pP22_40

private noncomputable def vP22_32 : Nat :=
  sevenBlock! P 4419 28 2 2 32 8 vP22_40

private theorem pP22_32 :
    Dense.pack ((P.drop 32).take 8) 4419 28 2 2 vP22_40 = vP22_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_32 : Dense.pack (P.drop 32) 4419 28 2 2 0 = vP22_32 :=
  Dense.suffix (start := 32) (count := 8) qP22_40 pP22_32

private noncomputable def vP22_24 : Nat :=
  sevenBlock! P 4419 28 2 2 24 8 vP22_32

private theorem pP22_24 :
    Dense.pack ((P.drop 24).take 8) 4419 28 2 2 vP22_32 = vP22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_24 : Dense.pack (P.drop 24) 4419 28 2 2 0 = vP22_24 :=
  Dense.suffix (start := 24) (count := 8) qP22_32 pP22_24

private noncomputable def vP22_16 : Nat :=
  sevenBlock! P 4419 28 2 2 16 8 vP22_24

private theorem pP22_16 :
    Dense.pack ((P.drop 16).take 8) 4419 28 2 2 vP22_24 = vP22_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_16 : Dense.pack (P.drop 16) 4419 28 2 2 0 = vP22_16 :=
  Dense.suffix (start := 16) (count := 8) qP22_24 pP22_16

private noncomputable def vP22_8 : Nat :=
  sevenBlock! P 4419 28 2 2 8 8 vP22_16

private theorem pP22_8 :
    Dense.pack ((P.drop 8).take 8) 4419 28 2 2 vP22_16 = vP22_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_8 : Dense.pack (P.drop 8) 4419 28 2 2 0 = vP22_8 :=
  Dense.suffix (start := 8) (count := 8) qP22_16 pP22_8

private noncomputable def result22 : Nat :=
  sevenBlock! P 4419 28 2 2 0 8 vP22_8

private theorem pP22_0 :
    Dense.pack (P.take 8) 4419 28 2 2 vP22_8 = result22 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_0 : Dense.pack P 4419 28 2 2 0 = result22 :=
  Dense.first (count := 8) qP22_8 pP22_0

private noncomputable def vQ22_136 : Nat :=
  sevenBlock! Q 4419 28 2 2 136 7 0

private theorem qQ22_136 : Dense.pack (Q.drop 136) 4419 28 2 2 0 = vQ22_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ22_128 : Nat :=
  sevenBlock! Q 4419 28 2 2 128 8 vQ22_136

private theorem pQ22_128 :
    Dense.pack ((Q.drop 128).take 8) 4419 28 2 2 vQ22_136 = vQ22_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_128 : Dense.pack (Q.drop 128) 4419 28 2 2 0 = vQ22_128 :=
  Dense.suffix (start := 128) (count := 8) qQ22_136 pQ22_128

private noncomputable def vQ22_120 : Nat :=
  sevenBlock! Q 4419 28 2 2 120 8 vQ22_128

private theorem pQ22_120 :
    Dense.pack ((Q.drop 120).take 8) 4419 28 2 2 vQ22_128 = vQ22_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_120 : Dense.pack (Q.drop 120) 4419 28 2 2 0 = vQ22_120 :=
  Dense.suffix (start := 120) (count := 8) qQ22_128 pQ22_120

private noncomputable def vQ22_112 : Nat :=
  sevenBlock! Q 4419 28 2 2 112 8 vQ22_120

private theorem pQ22_112 :
    Dense.pack ((Q.drop 112).take 8) 4419 28 2 2 vQ22_120 = vQ22_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_112 : Dense.pack (Q.drop 112) 4419 28 2 2 0 = vQ22_112 :=
  Dense.suffix (start := 112) (count := 8) qQ22_120 pQ22_112

private noncomputable def vQ22_104 : Nat :=
  sevenBlock! Q 4419 28 2 2 104 8 vQ22_112

private theorem pQ22_104 :
    Dense.pack ((Q.drop 104).take 8) 4419 28 2 2 vQ22_112 = vQ22_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_104 : Dense.pack (Q.drop 104) 4419 28 2 2 0 = vQ22_104 :=
  Dense.suffix (start := 104) (count := 8) qQ22_112 pQ22_104

private noncomputable def vQ22_96 : Nat :=
  sevenBlock! Q 4419 28 2 2 96 8 vQ22_104

private theorem pQ22_96 :
    Dense.pack ((Q.drop 96).take 8) 4419 28 2 2 vQ22_104 = vQ22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_96 : Dense.pack (Q.drop 96) 4419 28 2 2 0 = vQ22_96 :=
  Dense.suffix (start := 96) (count := 8) qQ22_104 pQ22_96

private noncomputable def vQ22_88 : Nat :=
  sevenBlock! Q 4419 28 2 2 88 8 vQ22_96

private theorem pQ22_88 :
    Dense.pack ((Q.drop 88).take 8) 4419 28 2 2 vQ22_96 = vQ22_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_88 : Dense.pack (Q.drop 88) 4419 28 2 2 0 = vQ22_88 :=
  Dense.suffix (start := 88) (count := 8) qQ22_96 pQ22_88

private noncomputable def vQ22_80 : Nat :=
  sevenBlock! Q 4419 28 2 2 80 8 vQ22_88

private theorem pQ22_80 :
    Dense.pack ((Q.drop 80).take 8) 4419 28 2 2 vQ22_88 = vQ22_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_80 : Dense.pack (Q.drop 80) 4419 28 2 2 0 = vQ22_80 :=
  Dense.suffix (start := 80) (count := 8) qQ22_88 pQ22_80

private noncomputable def vQ22_72 : Nat :=
  sevenBlock! Q 4419 28 2 2 72 8 vQ22_80

private theorem pQ22_72 :
    Dense.pack ((Q.drop 72).take 8) 4419 28 2 2 vQ22_80 = vQ22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_72 : Dense.pack (Q.drop 72) 4419 28 2 2 0 = vQ22_72 :=
  Dense.suffix (start := 72) (count := 8) qQ22_80 pQ22_72

private noncomputable def vQ22_64 : Nat :=
  sevenBlock! Q 4419 28 2 2 64 8 vQ22_72

private theorem pQ22_64 :
    Dense.pack ((Q.drop 64).take 8) 4419 28 2 2 vQ22_72 = vQ22_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_64 : Dense.pack (Q.drop 64) 4419 28 2 2 0 = vQ22_64 :=
  Dense.suffix (start := 64) (count := 8) qQ22_72 pQ22_64

private noncomputable def vQ22_56 : Nat :=
  sevenBlock! Q 4419 28 2 2 56 8 vQ22_64

private theorem pQ22_56 :
    Dense.pack ((Q.drop 56).take 8) 4419 28 2 2 vQ22_64 = vQ22_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_56 : Dense.pack (Q.drop 56) 4419 28 2 2 0 = vQ22_56 :=
  Dense.suffix (start := 56) (count := 8) qQ22_64 pQ22_56

private noncomputable def vQ22_48 : Nat :=
  sevenBlock! Q 4419 28 2 2 48 8 vQ22_56

private theorem pQ22_48 :
    Dense.pack ((Q.drop 48).take 8) 4419 28 2 2 vQ22_56 = vQ22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_48 : Dense.pack (Q.drop 48) 4419 28 2 2 0 = vQ22_48 :=
  Dense.suffix (start := 48) (count := 8) qQ22_56 pQ22_48

private noncomputable def vQ22_40 : Nat :=
  sevenBlock! Q 4419 28 2 2 40 8 vQ22_48

private theorem pQ22_40 :
    Dense.pack ((Q.drop 40).take 8) 4419 28 2 2 vQ22_48 = vQ22_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_40 : Dense.pack (Q.drop 40) 4419 28 2 2 0 = vQ22_40 :=
  Dense.suffix (start := 40) (count := 8) qQ22_48 pQ22_40

private noncomputable def vQ22_32 : Nat :=
  sevenBlock! Q 4419 28 2 2 32 8 vQ22_40

private theorem pQ22_32 :
    Dense.pack ((Q.drop 32).take 8) 4419 28 2 2 vQ22_40 = vQ22_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_32 : Dense.pack (Q.drop 32) 4419 28 2 2 0 = vQ22_32 :=
  Dense.suffix (start := 32) (count := 8) qQ22_40 pQ22_32

private noncomputable def vQ22_24 : Nat :=
  sevenBlock! Q 4419 28 2 2 24 8 vQ22_32

private theorem pQ22_24 :
    Dense.pack ((Q.drop 24).take 8) 4419 28 2 2 vQ22_32 = vQ22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_24 : Dense.pack (Q.drop 24) 4419 28 2 2 0 = vQ22_24 :=
  Dense.suffix (start := 24) (count := 8) qQ22_32 pQ22_24

private noncomputable def vQ22_16 : Nat :=
  sevenBlock! Q 4419 28 2 2 16 8 vQ22_24

private theorem pQ22_16 :
    Dense.pack ((Q.drop 16).take 8) 4419 28 2 2 vQ22_24 = vQ22_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_16 : Dense.pack (Q.drop 16) 4419 28 2 2 0 = vQ22_16 :=
  Dense.suffix (start := 16) (count := 8) qQ22_24 pQ22_16

private noncomputable def vQ22_8 : Nat :=
  sevenBlock! Q 4419 28 2 2 8 8 vQ22_16

private theorem pQ22_8 :
    Dense.pack ((Q.drop 8).take 8) 4419 28 2 2 vQ22_16 = vQ22_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_8 : Dense.pack (Q.drop 8) 4419 28 2 2 0 = vQ22_8 :=
  Dense.suffix (start := 8) (count := 8) qQ22_16 pQ22_8

private theorem pQ22_0 :
    Dense.pack (Q.take 8) 4419 28 2 2 vQ22_8 = result22 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_0 : Dense.pack Q 4419 28 2 2 0 = result22 :=
  Dense.first (count := 8) qQ22_8 pQ22_0

private theorem check22 : Dense.widePack P 4419 28 2 2 0 = Dense.widePack Q 4419 28 2 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP22_0,qQ22_0]

private noncomputable def vP23_136 : Nat :=
  sevenBlock! P 4419 27 2 3 136 7 0

private theorem qP23_136 : Dense.pack (P.drop 136) 4419 27 2 3 0 = vP23_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP23_128 : Nat :=
  sevenBlock! P 4419 27 2 3 128 8 vP23_136

private theorem pP23_128 :
    Dense.pack ((P.drop 128).take 8) 4419 27 2 3 vP23_136 = vP23_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_128 : Dense.pack (P.drop 128) 4419 27 2 3 0 = vP23_128 :=
  Dense.suffix (start := 128) (count := 8) qP23_136 pP23_128

private noncomputable def vP23_120 : Nat :=
  sevenBlock! P 4419 27 2 3 120 8 vP23_128

private theorem pP23_120 :
    Dense.pack ((P.drop 120).take 8) 4419 27 2 3 vP23_128 = vP23_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_120 : Dense.pack (P.drop 120) 4419 27 2 3 0 = vP23_120 :=
  Dense.suffix (start := 120) (count := 8) qP23_128 pP23_120

private noncomputable def vP23_112 : Nat :=
  sevenBlock! P 4419 27 2 3 112 8 vP23_120

private theorem pP23_112 :
    Dense.pack ((P.drop 112).take 8) 4419 27 2 3 vP23_120 = vP23_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_112 : Dense.pack (P.drop 112) 4419 27 2 3 0 = vP23_112 :=
  Dense.suffix (start := 112) (count := 8) qP23_120 pP23_112

private noncomputable def vP23_104 : Nat :=
  sevenBlock! P 4419 27 2 3 104 8 vP23_112

private theorem pP23_104 :
    Dense.pack ((P.drop 104).take 8) 4419 27 2 3 vP23_112 = vP23_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_104 : Dense.pack (P.drop 104) 4419 27 2 3 0 = vP23_104 :=
  Dense.suffix (start := 104) (count := 8) qP23_112 pP23_104

private noncomputable def vP23_96 : Nat :=
  sevenBlock! P 4419 27 2 3 96 8 vP23_104

private theorem pP23_96 :
    Dense.pack ((P.drop 96).take 8) 4419 27 2 3 vP23_104 = vP23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_96 : Dense.pack (P.drop 96) 4419 27 2 3 0 = vP23_96 :=
  Dense.suffix (start := 96) (count := 8) qP23_104 pP23_96

private noncomputable def vP23_88 : Nat :=
  sevenBlock! P 4419 27 2 3 88 8 vP23_96

private theorem pP23_88 :
    Dense.pack ((P.drop 88).take 8) 4419 27 2 3 vP23_96 = vP23_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_88 : Dense.pack (P.drop 88) 4419 27 2 3 0 = vP23_88 :=
  Dense.suffix (start := 88) (count := 8) qP23_96 pP23_88

private noncomputable def vP23_80 : Nat :=
  sevenBlock! P 4419 27 2 3 80 8 vP23_88

private theorem pP23_80 :
    Dense.pack ((P.drop 80).take 8) 4419 27 2 3 vP23_88 = vP23_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_80 : Dense.pack (P.drop 80) 4419 27 2 3 0 = vP23_80 :=
  Dense.suffix (start := 80) (count := 8) qP23_88 pP23_80

private noncomputable def vP23_72 : Nat :=
  sevenBlock! P 4419 27 2 3 72 8 vP23_80

private theorem pP23_72 :
    Dense.pack ((P.drop 72).take 8) 4419 27 2 3 vP23_80 = vP23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_72 : Dense.pack (P.drop 72) 4419 27 2 3 0 = vP23_72 :=
  Dense.suffix (start := 72) (count := 8) qP23_80 pP23_72

private noncomputable def vP23_64 : Nat :=
  sevenBlock! P 4419 27 2 3 64 8 vP23_72

private theorem pP23_64 :
    Dense.pack ((P.drop 64).take 8) 4419 27 2 3 vP23_72 = vP23_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_64 : Dense.pack (P.drop 64) 4419 27 2 3 0 = vP23_64 :=
  Dense.suffix (start := 64) (count := 8) qP23_72 pP23_64

private noncomputable def vP23_56 : Nat :=
  sevenBlock! P 4419 27 2 3 56 8 vP23_64

private theorem pP23_56 :
    Dense.pack ((P.drop 56).take 8) 4419 27 2 3 vP23_64 = vP23_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_56 : Dense.pack (P.drop 56) 4419 27 2 3 0 = vP23_56 :=
  Dense.suffix (start := 56) (count := 8) qP23_64 pP23_56

private noncomputable def vP23_48 : Nat :=
  sevenBlock! P 4419 27 2 3 48 8 vP23_56

private theorem pP23_48 :
    Dense.pack ((P.drop 48).take 8) 4419 27 2 3 vP23_56 = vP23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_48 : Dense.pack (P.drop 48) 4419 27 2 3 0 = vP23_48 :=
  Dense.suffix (start := 48) (count := 8) qP23_56 pP23_48

private noncomputable def vP23_40 : Nat :=
  sevenBlock! P 4419 27 2 3 40 8 vP23_48

private theorem pP23_40 :
    Dense.pack ((P.drop 40).take 8) 4419 27 2 3 vP23_48 = vP23_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_40 : Dense.pack (P.drop 40) 4419 27 2 3 0 = vP23_40 :=
  Dense.suffix (start := 40) (count := 8) qP23_48 pP23_40

private noncomputable def vP23_32 : Nat :=
  sevenBlock! P 4419 27 2 3 32 8 vP23_40

private theorem pP23_32 :
    Dense.pack ((P.drop 32).take 8) 4419 27 2 3 vP23_40 = vP23_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_32 : Dense.pack (P.drop 32) 4419 27 2 3 0 = vP23_32 :=
  Dense.suffix (start := 32) (count := 8) qP23_40 pP23_32

private noncomputable def vP23_24 : Nat :=
  sevenBlock! P 4419 27 2 3 24 8 vP23_32

private theorem pP23_24 :
    Dense.pack ((P.drop 24).take 8) 4419 27 2 3 vP23_32 = vP23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_24 : Dense.pack (P.drop 24) 4419 27 2 3 0 = vP23_24 :=
  Dense.suffix (start := 24) (count := 8) qP23_32 pP23_24

private noncomputable def vP23_16 : Nat :=
  sevenBlock! P 4419 27 2 3 16 8 vP23_24

private theorem pP23_16 :
    Dense.pack ((P.drop 16).take 8) 4419 27 2 3 vP23_24 = vP23_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_16 : Dense.pack (P.drop 16) 4419 27 2 3 0 = vP23_16 :=
  Dense.suffix (start := 16) (count := 8) qP23_24 pP23_16

private noncomputable def vP23_8 : Nat :=
  sevenBlock! P 4419 27 2 3 8 8 vP23_16

private theorem pP23_8 :
    Dense.pack ((P.drop 8).take 8) 4419 27 2 3 vP23_16 = vP23_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_8 : Dense.pack (P.drop 8) 4419 27 2 3 0 = vP23_8 :=
  Dense.suffix (start := 8) (count := 8) qP23_16 pP23_8

private noncomputable def result23 : Nat :=
  sevenBlock! P 4419 27 2 3 0 8 vP23_8

private theorem pP23_0 :
    Dense.pack (P.take 8) 4419 27 2 3 vP23_8 = result23 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_0 : Dense.pack P 4419 27 2 3 0 = result23 :=
  Dense.first (count := 8) qP23_8 pP23_0

private noncomputable def vQ23_136 : Nat :=
  sevenBlock! Q 4419 27 2 3 136 7 0

private theorem qQ23_136 : Dense.pack (Q.drop 136) 4419 27 2 3 0 = vQ23_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ23_128 : Nat :=
  sevenBlock! Q 4419 27 2 3 128 8 vQ23_136

private theorem pQ23_128 :
    Dense.pack ((Q.drop 128).take 8) 4419 27 2 3 vQ23_136 = vQ23_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_128 : Dense.pack (Q.drop 128) 4419 27 2 3 0 = vQ23_128 :=
  Dense.suffix (start := 128) (count := 8) qQ23_136 pQ23_128

private noncomputable def vQ23_120 : Nat :=
  sevenBlock! Q 4419 27 2 3 120 8 vQ23_128

private theorem pQ23_120 :
    Dense.pack ((Q.drop 120).take 8) 4419 27 2 3 vQ23_128 = vQ23_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_120 : Dense.pack (Q.drop 120) 4419 27 2 3 0 = vQ23_120 :=
  Dense.suffix (start := 120) (count := 8) qQ23_128 pQ23_120

private noncomputable def vQ23_112 : Nat :=
  sevenBlock! Q 4419 27 2 3 112 8 vQ23_120

private theorem pQ23_112 :
    Dense.pack ((Q.drop 112).take 8) 4419 27 2 3 vQ23_120 = vQ23_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_112 : Dense.pack (Q.drop 112) 4419 27 2 3 0 = vQ23_112 :=
  Dense.suffix (start := 112) (count := 8) qQ23_120 pQ23_112

private noncomputable def vQ23_104 : Nat :=
  sevenBlock! Q 4419 27 2 3 104 8 vQ23_112

private theorem pQ23_104 :
    Dense.pack ((Q.drop 104).take 8) 4419 27 2 3 vQ23_112 = vQ23_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_104 : Dense.pack (Q.drop 104) 4419 27 2 3 0 = vQ23_104 :=
  Dense.suffix (start := 104) (count := 8) qQ23_112 pQ23_104

private noncomputable def vQ23_96 : Nat :=
  sevenBlock! Q 4419 27 2 3 96 8 vQ23_104

private theorem pQ23_96 :
    Dense.pack ((Q.drop 96).take 8) 4419 27 2 3 vQ23_104 = vQ23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_96 : Dense.pack (Q.drop 96) 4419 27 2 3 0 = vQ23_96 :=
  Dense.suffix (start := 96) (count := 8) qQ23_104 pQ23_96

private noncomputable def vQ23_88 : Nat :=
  sevenBlock! Q 4419 27 2 3 88 8 vQ23_96

private theorem pQ23_88 :
    Dense.pack ((Q.drop 88).take 8) 4419 27 2 3 vQ23_96 = vQ23_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_88 : Dense.pack (Q.drop 88) 4419 27 2 3 0 = vQ23_88 :=
  Dense.suffix (start := 88) (count := 8) qQ23_96 pQ23_88

private noncomputable def vQ23_80 : Nat :=
  sevenBlock! Q 4419 27 2 3 80 8 vQ23_88

private theorem pQ23_80 :
    Dense.pack ((Q.drop 80).take 8) 4419 27 2 3 vQ23_88 = vQ23_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_80 : Dense.pack (Q.drop 80) 4419 27 2 3 0 = vQ23_80 :=
  Dense.suffix (start := 80) (count := 8) qQ23_88 pQ23_80

private noncomputable def vQ23_72 : Nat :=
  sevenBlock! Q 4419 27 2 3 72 8 vQ23_80

private theorem pQ23_72 :
    Dense.pack ((Q.drop 72).take 8) 4419 27 2 3 vQ23_80 = vQ23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_72 : Dense.pack (Q.drop 72) 4419 27 2 3 0 = vQ23_72 :=
  Dense.suffix (start := 72) (count := 8) qQ23_80 pQ23_72

private noncomputable def vQ23_64 : Nat :=
  sevenBlock! Q 4419 27 2 3 64 8 vQ23_72

private theorem pQ23_64 :
    Dense.pack ((Q.drop 64).take 8) 4419 27 2 3 vQ23_72 = vQ23_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_64 : Dense.pack (Q.drop 64) 4419 27 2 3 0 = vQ23_64 :=
  Dense.suffix (start := 64) (count := 8) qQ23_72 pQ23_64

private noncomputable def vQ23_56 : Nat :=
  sevenBlock! Q 4419 27 2 3 56 8 vQ23_64

private theorem pQ23_56 :
    Dense.pack ((Q.drop 56).take 8) 4419 27 2 3 vQ23_64 = vQ23_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_56 : Dense.pack (Q.drop 56) 4419 27 2 3 0 = vQ23_56 :=
  Dense.suffix (start := 56) (count := 8) qQ23_64 pQ23_56

private noncomputable def vQ23_48 : Nat :=
  sevenBlock! Q 4419 27 2 3 48 8 vQ23_56

private theorem pQ23_48 :
    Dense.pack ((Q.drop 48).take 8) 4419 27 2 3 vQ23_56 = vQ23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_48 : Dense.pack (Q.drop 48) 4419 27 2 3 0 = vQ23_48 :=
  Dense.suffix (start := 48) (count := 8) qQ23_56 pQ23_48

private noncomputable def vQ23_40 : Nat :=
  sevenBlock! Q 4419 27 2 3 40 8 vQ23_48

private theorem pQ23_40 :
    Dense.pack ((Q.drop 40).take 8) 4419 27 2 3 vQ23_48 = vQ23_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_40 : Dense.pack (Q.drop 40) 4419 27 2 3 0 = vQ23_40 :=
  Dense.suffix (start := 40) (count := 8) qQ23_48 pQ23_40

private noncomputable def vQ23_32 : Nat :=
  sevenBlock! Q 4419 27 2 3 32 8 vQ23_40

private theorem pQ23_32 :
    Dense.pack ((Q.drop 32).take 8) 4419 27 2 3 vQ23_40 = vQ23_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_32 : Dense.pack (Q.drop 32) 4419 27 2 3 0 = vQ23_32 :=
  Dense.suffix (start := 32) (count := 8) qQ23_40 pQ23_32

private noncomputable def vQ23_24 : Nat :=
  sevenBlock! Q 4419 27 2 3 24 8 vQ23_32

private theorem pQ23_24 :
    Dense.pack ((Q.drop 24).take 8) 4419 27 2 3 vQ23_32 = vQ23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_24 : Dense.pack (Q.drop 24) 4419 27 2 3 0 = vQ23_24 :=
  Dense.suffix (start := 24) (count := 8) qQ23_32 pQ23_24

private noncomputable def vQ23_16 : Nat :=
  sevenBlock! Q 4419 27 2 3 16 8 vQ23_24

private theorem pQ23_16 :
    Dense.pack ((Q.drop 16).take 8) 4419 27 2 3 vQ23_24 = vQ23_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_16 : Dense.pack (Q.drop 16) 4419 27 2 3 0 = vQ23_16 :=
  Dense.suffix (start := 16) (count := 8) qQ23_24 pQ23_16

private noncomputable def vQ23_8 : Nat :=
  sevenBlock! Q 4419 27 2 3 8 8 vQ23_16

private theorem pQ23_8 :
    Dense.pack ((Q.drop 8).take 8) 4419 27 2 3 vQ23_16 = vQ23_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_8 : Dense.pack (Q.drop 8) 4419 27 2 3 0 = vQ23_8 :=
  Dense.suffix (start := 8) (count := 8) qQ23_16 pQ23_8

private theorem pQ23_0 :
    Dense.pack (Q.take 8) 4419 27 2 3 vQ23_8 = result23 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_0 : Dense.pack Q 4419 27 2 3 0 = result23 :=
  Dense.first (count := 8) qQ23_8 pQ23_0

private theorem check23 : Dense.widePack P 4419 27 2 3 0 = Dense.widePack Q 4419 27 2 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP23_0,qQ23_0]

private noncomputable def vP24_132 : Nat :=
  sevenBlock! P 4419 18 2 4 132 11 0

private theorem qP24_132 : Dense.pack (P.drop 132) 4419 18 2 4 0 = vP24_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP24_120 : Nat :=
  sevenBlock! P 4419 18 2 4 120 12 vP24_132

private theorem pP24_120 :
    Dense.pack ((P.drop 120).take 12) 4419 18 2 4 vP24_132 = vP24_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_120 : Dense.pack (P.drop 120) 4419 18 2 4 0 = vP24_120 :=
  Dense.suffix (start := 120) (count := 12) qP24_132 pP24_120

private noncomputable def vP24_108 : Nat :=
  sevenBlock! P 4419 18 2 4 108 12 vP24_120

private theorem pP24_108 :
    Dense.pack ((P.drop 108).take 12) 4419 18 2 4 vP24_120 = vP24_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_108 : Dense.pack (P.drop 108) 4419 18 2 4 0 = vP24_108 :=
  Dense.suffix (start := 108) (count := 12) qP24_120 pP24_108

private noncomputable def vP24_96 : Nat :=
  sevenBlock! P 4419 18 2 4 96 12 vP24_108

private theorem pP24_96 :
    Dense.pack ((P.drop 96).take 12) 4419 18 2 4 vP24_108 = vP24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_96 : Dense.pack (P.drop 96) 4419 18 2 4 0 = vP24_96 :=
  Dense.suffix (start := 96) (count := 12) qP24_108 pP24_96

private noncomputable def vP24_84 : Nat :=
  sevenBlock! P 4419 18 2 4 84 12 vP24_96

private theorem pP24_84 :
    Dense.pack ((P.drop 84).take 12) 4419 18 2 4 vP24_96 = vP24_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_84 : Dense.pack (P.drop 84) 4419 18 2 4 0 = vP24_84 :=
  Dense.suffix (start := 84) (count := 12) qP24_96 pP24_84

private noncomputable def vP24_72 : Nat :=
  sevenBlock! P 4419 18 2 4 72 12 vP24_84

private theorem pP24_72 :
    Dense.pack ((P.drop 72).take 12) 4419 18 2 4 vP24_84 = vP24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_72 : Dense.pack (P.drop 72) 4419 18 2 4 0 = vP24_72 :=
  Dense.suffix (start := 72) (count := 12) qP24_84 pP24_72

private noncomputable def vP24_60 : Nat :=
  sevenBlock! P 4419 18 2 4 60 12 vP24_72

private theorem pP24_60 :
    Dense.pack ((P.drop 60).take 12) 4419 18 2 4 vP24_72 = vP24_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_60 : Dense.pack (P.drop 60) 4419 18 2 4 0 = vP24_60 :=
  Dense.suffix (start := 60) (count := 12) qP24_72 pP24_60

private noncomputable def vP24_48 : Nat :=
  sevenBlock! P 4419 18 2 4 48 12 vP24_60

private theorem pP24_48 :
    Dense.pack ((P.drop 48).take 12) 4419 18 2 4 vP24_60 = vP24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_48 : Dense.pack (P.drop 48) 4419 18 2 4 0 = vP24_48 :=
  Dense.suffix (start := 48) (count := 12) qP24_60 pP24_48

private noncomputable def vP24_36 : Nat :=
  sevenBlock! P 4419 18 2 4 36 12 vP24_48

private theorem pP24_36 :
    Dense.pack ((P.drop 36).take 12) 4419 18 2 4 vP24_48 = vP24_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_36 : Dense.pack (P.drop 36) 4419 18 2 4 0 = vP24_36 :=
  Dense.suffix (start := 36) (count := 12) qP24_48 pP24_36

private noncomputable def vP24_24 : Nat :=
  sevenBlock! P 4419 18 2 4 24 12 vP24_36

private theorem pP24_24 :
    Dense.pack ((P.drop 24).take 12) 4419 18 2 4 vP24_36 = vP24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_24 : Dense.pack (P.drop 24) 4419 18 2 4 0 = vP24_24 :=
  Dense.suffix (start := 24) (count := 12) qP24_36 pP24_24

private noncomputable def vP24_12 : Nat :=
  sevenBlock! P 4419 18 2 4 12 12 vP24_24

private theorem pP24_12 :
    Dense.pack ((P.drop 12).take 12) 4419 18 2 4 vP24_24 = vP24_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_12 : Dense.pack (P.drop 12) 4419 18 2 4 0 = vP24_12 :=
  Dense.suffix (start := 12) (count := 12) qP24_24 pP24_12

private noncomputable def result24 : Nat :=
  sevenBlock! P 4419 18 2 4 0 12 vP24_12

private theorem pP24_0 :
    Dense.pack (P.take 12) 4419 18 2 4 vP24_12 = result24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_0 : Dense.pack P 4419 18 2 4 0 = result24 :=
  Dense.first (count := 12) qP24_12 pP24_0

private noncomputable def vQ24_132 : Nat :=
  sevenBlock! Q 4419 18 2 4 132 11 0

private theorem qQ24_132 : Dense.pack (Q.drop 132) 4419 18 2 4 0 = vQ24_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ24_120 : Nat :=
  sevenBlock! Q 4419 18 2 4 120 12 vQ24_132

private theorem pQ24_120 :
    Dense.pack ((Q.drop 120).take 12) 4419 18 2 4 vQ24_132 = vQ24_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_120 : Dense.pack (Q.drop 120) 4419 18 2 4 0 = vQ24_120 :=
  Dense.suffix (start := 120) (count := 12) qQ24_132 pQ24_120

private noncomputable def vQ24_108 : Nat :=
  sevenBlock! Q 4419 18 2 4 108 12 vQ24_120

private theorem pQ24_108 :
    Dense.pack ((Q.drop 108).take 12) 4419 18 2 4 vQ24_120 = vQ24_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_108 : Dense.pack (Q.drop 108) 4419 18 2 4 0 = vQ24_108 :=
  Dense.suffix (start := 108) (count := 12) qQ24_120 pQ24_108

private noncomputable def vQ24_96 : Nat :=
  sevenBlock! Q 4419 18 2 4 96 12 vQ24_108

private theorem pQ24_96 :
    Dense.pack ((Q.drop 96).take 12) 4419 18 2 4 vQ24_108 = vQ24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_96 : Dense.pack (Q.drop 96) 4419 18 2 4 0 = vQ24_96 :=
  Dense.suffix (start := 96) (count := 12) qQ24_108 pQ24_96

private noncomputable def vQ24_84 : Nat :=
  sevenBlock! Q 4419 18 2 4 84 12 vQ24_96

private theorem pQ24_84 :
    Dense.pack ((Q.drop 84).take 12) 4419 18 2 4 vQ24_96 = vQ24_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_84 : Dense.pack (Q.drop 84) 4419 18 2 4 0 = vQ24_84 :=
  Dense.suffix (start := 84) (count := 12) qQ24_96 pQ24_84

private noncomputable def vQ24_72 : Nat :=
  sevenBlock! Q 4419 18 2 4 72 12 vQ24_84

private theorem pQ24_72 :
    Dense.pack ((Q.drop 72).take 12) 4419 18 2 4 vQ24_84 = vQ24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_72 : Dense.pack (Q.drop 72) 4419 18 2 4 0 = vQ24_72 :=
  Dense.suffix (start := 72) (count := 12) qQ24_84 pQ24_72

private noncomputable def vQ24_60 : Nat :=
  sevenBlock! Q 4419 18 2 4 60 12 vQ24_72

private theorem pQ24_60 :
    Dense.pack ((Q.drop 60).take 12) 4419 18 2 4 vQ24_72 = vQ24_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_60 : Dense.pack (Q.drop 60) 4419 18 2 4 0 = vQ24_60 :=
  Dense.suffix (start := 60) (count := 12) qQ24_72 pQ24_60

private noncomputable def vQ24_48 : Nat :=
  sevenBlock! Q 4419 18 2 4 48 12 vQ24_60

private theorem pQ24_48 :
    Dense.pack ((Q.drop 48).take 12) 4419 18 2 4 vQ24_60 = vQ24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_48 : Dense.pack (Q.drop 48) 4419 18 2 4 0 = vQ24_48 :=
  Dense.suffix (start := 48) (count := 12) qQ24_60 pQ24_48

private noncomputable def vQ24_36 : Nat :=
  sevenBlock! Q 4419 18 2 4 36 12 vQ24_48

private theorem pQ24_36 :
    Dense.pack ((Q.drop 36).take 12) 4419 18 2 4 vQ24_48 = vQ24_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_36 : Dense.pack (Q.drop 36) 4419 18 2 4 0 = vQ24_36 :=
  Dense.suffix (start := 36) (count := 12) qQ24_48 pQ24_36

private noncomputable def vQ24_24 : Nat :=
  sevenBlock! Q 4419 18 2 4 24 12 vQ24_36

private theorem pQ24_24 :
    Dense.pack ((Q.drop 24).take 12) 4419 18 2 4 vQ24_36 = vQ24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_24 : Dense.pack (Q.drop 24) 4419 18 2 4 0 = vQ24_24 :=
  Dense.suffix (start := 24) (count := 12) qQ24_36 pQ24_24

private noncomputable def vQ24_12 : Nat :=
  sevenBlock! Q 4419 18 2 4 12 12 vQ24_24

private theorem pQ24_12 :
    Dense.pack ((Q.drop 12).take 12) 4419 18 2 4 vQ24_24 = vQ24_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_12 : Dense.pack (Q.drop 12) 4419 18 2 4 0 = vQ24_12 :=
  Dense.suffix (start := 12) (count := 12) qQ24_24 pQ24_12

private theorem pQ24_0 :
    Dense.pack (Q.take 12) 4419 18 2 4 vQ24_12 = result24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_0 : Dense.pack Q 4419 18 2 4 0 = result24 :=
  Dense.first (count := 12) qQ24_12 pQ24_0

private theorem check24 : Dense.widePack P 4419 18 2 4 0 = Dense.widePack Q 4419 18 2 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP24_0,qQ24_0]

private noncomputable def vP25_136 : Nat :=
  sevenBlock! P 4419 24 2 5 136 7 0

private theorem qP25_136 : Dense.pack (P.drop 136) 4419 24 2 5 0 = vP25_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP25_128 : Nat :=
  sevenBlock! P 4419 24 2 5 128 8 vP25_136

private theorem pP25_128 :
    Dense.pack ((P.drop 128).take 8) 4419 24 2 5 vP25_136 = vP25_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_128 : Dense.pack (P.drop 128) 4419 24 2 5 0 = vP25_128 :=
  Dense.suffix (start := 128) (count := 8) qP25_136 pP25_128

private noncomputable def vP25_120 : Nat :=
  sevenBlock! P 4419 24 2 5 120 8 vP25_128

private theorem pP25_120 :
    Dense.pack ((P.drop 120).take 8) 4419 24 2 5 vP25_128 = vP25_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_120 : Dense.pack (P.drop 120) 4419 24 2 5 0 = vP25_120 :=
  Dense.suffix (start := 120) (count := 8) qP25_128 pP25_120

private noncomputable def vP25_112 : Nat :=
  sevenBlock! P 4419 24 2 5 112 8 vP25_120

private theorem pP25_112 :
    Dense.pack ((P.drop 112).take 8) 4419 24 2 5 vP25_120 = vP25_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_112 : Dense.pack (P.drop 112) 4419 24 2 5 0 = vP25_112 :=
  Dense.suffix (start := 112) (count := 8) qP25_120 pP25_112

private noncomputable def vP25_104 : Nat :=
  sevenBlock! P 4419 24 2 5 104 8 vP25_112

private theorem pP25_104 :
    Dense.pack ((P.drop 104).take 8) 4419 24 2 5 vP25_112 = vP25_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_104 : Dense.pack (P.drop 104) 4419 24 2 5 0 = vP25_104 :=
  Dense.suffix (start := 104) (count := 8) qP25_112 pP25_104

private noncomputable def vP25_96 : Nat :=
  sevenBlock! P 4419 24 2 5 96 8 vP25_104

private theorem pP25_96 :
    Dense.pack ((P.drop 96).take 8) 4419 24 2 5 vP25_104 = vP25_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_96 : Dense.pack (P.drop 96) 4419 24 2 5 0 = vP25_96 :=
  Dense.suffix (start := 96) (count := 8) qP25_104 pP25_96

private noncomputable def vP25_88 : Nat :=
  sevenBlock! P 4419 24 2 5 88 8 vP25_96

private theorem pP25_88 :
    Dense.pack ((P.drop 88).take 8) 4419 24 2 5 vP25_96 = vP25_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_88 : Dense.pack (P.drop 88) 4419 24 2 5 0 = vP25_88 :=
  Dense.suffix (start := 88) (count := 8) qP25_96 pP25_88

private noncomputable def vP25_80 : Nat :=
  sevenBlock! P 4419 24 2 5 80 8 vP25_88

private theorem pP25_80 :
    Dense.pack ((P.drop 80).take 8) 4419 24 2 5 vP25_88 = vP25_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_80 : Dense.pack (P.drop 80) 4419 24 2 5 0 = vP25_80 :=
  Dense.suffix (start := 80) (count := 8) qP25_88 pP25_80

private noncomputable def vP25_72 : Nat :=
  sevenBlock! P 4419 24 2 5 72 8 vP25_80

private theorem pP25_72 :
    Dense.pack ((P.drop 72).take 8) 4419 24 2 5 vP25_80 = vP25_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_72 : Dense.pack (P.drop 72) 4419 24 2 5 0 = vP25_72 :=
  Dense.suffix (start := 72) (count := 8) qP25_80 pP25_72

private noncomputable def vP25_64 : Nat :=
  sevenBlock! P 4419 24 2 5 64 8 vP25_72

private theorem pP25_64 :
    Dense.pack ((P.drop 64).take 8) 4419 24 2 5 vP25_72 = vP25_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_64 : Dense.pack (P.drop 64) 4419 24 2 5 0 = vP25_64 :=
  Dense.suffix (start := 64) (count := 8) qP25_72 pP25_64

private noncomputable def vP25_56 : Nat :=
  sevenBlock! P 4419 24 2 5 56 8 vP25_64

private theorem pP25_56 :
    Dense.pack ((P.drop 56).take 8) 4419 24 2 5 vP25_64 = vP25_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_56 : Dense.pack (P.drop 56) 4419 24 2 5 0 = vP25_56 :=
  Dense.suffix (start := 56) (count := 8) qP25_64 pP25_56

private noncomputable def vP25_48 : Nat :=
  sevenBlock! P 4419 24 2 5 48 8 vP25_56

private theorem pP25_48 :
    Dense.pack ((P.drop 48).take 8) 4419 24 2 5 vP25_56 = vP25_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_48 : Dense.pack (P.drop 48) 4419 24 2 5 0 = vP25_48 :=
  Dense.suffix (start := 48) (count := 8) qP25_56 pP25_48

private noncomputable def vP25_40 : Nat :=
  sevenBlock! P 4419 24 2 5 40 8 vP25_48

private theorem pP25_40 :
    Dense.pack ((P.drop 40).take 8) 4419 24 2 5 vP25_48 = vP25_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_40 : Dense.pack (P.drop 40) 4419 24 2 5 0 = vP25_40 :=
  Dense.suffix (start := 40) (count := 8) qP25_48 pP25_40

private noncomputable def vP25_32 : Nat :=
  sevenBlock! P 4419 24 2 5 32 8 vP25_40

private theorem pP25_32 :
    Dense.pack ((P.drop 32).take 8) 4419 24 2 5 vP25_40 = vP25_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_32 : Dense.pack (P.drop 32) 4419 24 2 5 0 = vP25_32 :=
  Dense.suffix (start := 32) (count := 8) qP25_40 pP25_32

private noncomputable def vP25_24 : Nat :=
  sevenBlock! P 4419 24 2 5 24 8 vP25_32

private theorem pP25_24 :
    Dense.pack ((P.drop 24).take 8) 4419 24 2 5 vP25_32 = vP25_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_24 : Dense.pack (P.drop 24) 4419 24 2 5 0 = vP25_24 :=
  Dense.suffix (start := 24) (count := 8) qP25_32 pP25_24

private noncomputable def vP25_16 : Nat :=
  sevenBlock! P 4419 24 2 5 16 8 vP25_24

private theorem pP25_16 :
    Dense.pack ((P.drop 16).take 8) 4419 24 2 5 vP25_24 = vP25_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_16 : Dense.pack (P.drop 16) 4419 24 2 5 0 = vP25_16 :=
  Dense.suffix (start := 16) (count := 8) qP25_24 pP25_16

private noncomputable def vP25_8 : Nat :=
  sevenBlock! P 4419 24 2 5 8 8 vP25_16

private theorem pP25_8 :
    Dense.pack ((P.drop 8).take 8) 4419 24 2 5 vP25_16 = vP25_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_8 : Dense.pack (P.drop 8) 4419 24 2 5 0 = vP25_8 :=
  Dense.suffix (start := 8) (count := 8) qP25_16 pP25_8

private noncomputable def result25 : Nat :=
  sevenBlock! P 4419 24 2 5 0 8 vP25_8

private theorem pP25_0 :
    Dense.pack (P.take 8) 4419 24 2 5 vP25_8 = result25 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP25_0 : Dense.pack P 4419 24 2 5 0 = result25 :=
  Dense.first (count := 8) qP25_8 pP25_0

private noncomputable def vQ25_136 : Nat :=
  sevenBlock! Q 4419 24 2 5 136 7 0

private theorem qQ25_136 : Dense.pack (Q.drop 136) 4419 24 2 5 0 = vQ25_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ25_128 : Nat :=
  sevenBlock! Q 4419 24 2 5 128 8 vQ25_136

private theorem pQ25_128 :
    Dense.pack ((Q.drop 128).take 8) 4419 24 2 5 vQ25_136 = vQ25_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_128 : Dense.pack (Q.drop 128) 4419 24 2 5 0 = vQ25_128 :=
  Dense.suffix (start := 128) (count := 8) qQ25_136 pQ25_128

private noncomputable def vQ25_120 : Nat :=
  sevenBlock! Q 4419 24 2 5 120 8 vQ25_128

private theorem pQ25_120 :
    Dense.pack ((Q.drop 120).take 8) 4419 24 2 5 vQ25_128 = vQ25_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_120 : Dense.pack (Q.drop 120) 4419 24 2 5 0 = vQ25_120 :=
  Dense.suffix (start := 120) (count := 8) qQ25_128 pQ25_120

private noncomputable def vQ25_112 : Nat :=
  sevenBlock! Q 4419 24 2 5 112 8 vQ25_120

private theorem pQ25_112 :
    Dense.pack ((Q.drop 112).take 8) 4419 24 2 5 vQ25_120 = vQ25_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_112 : Dense.pack (Q.drop 112) 4419 24 2 5 0 = vQ25_112 :=
  Dense.suffix (start := 112) (count := 8) qQ25_120 pQ25_112

private noncomputable def vQ25_104 : Nat :=
  sevenBlock! Q 4419 24 2 5 104 8 vQ25_112

private theorem pQ25_104 :
    Dense.pack ((Q.drop 104).take 8) 4419 24 2 5 vQ25_112 = vQ25_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_104 : Dense.pack (Q.drop 104) 4419 24 2 5 0 = vQ25_104 :=
  Dense.suffix (start := 104) (count := 8) qQ25_112 pQ25_104

private noncomputable def vQ25_96 : Nat :=
  sevenBlock! Q 4419 24 2 5 96 8 vQ25_104

private theorem pQ25_96 :
    Dense.pack ((Q.drop 96).take 8) 4419 24 2 5 vQ25_104 = vQ25_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_96 : Dense.pack (Q.drop 96) 4419 24 2 5 0 = vQ25_96 :=
  Dense.suffix (start := 96) (count := 8) qQ25_104 pQ25_96

private noncomputable def vQ25_88 : Nat :=
  sevenBlock! Q 4419 24 2 5 88 8 vQ25_96

private theorem pQ25_88 :
    Dense.pack ((Q.drop 88).take 8) 4419 24 2 5 vQ25_96 = vQ25_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_88 : Dense.pack (Q.drop 88) 4419 24 2 5 0 = vQ25_88 :=
  Dense.suffix (start := 88) (count := 8) qQ25_96 pQ25_88

private noncomputable def vQ25_80 : Nat :=
  sevenBlock! Q 4419 24 2 5 80 8 vQ25_88

private theorem pQ25_80 :
    Dense.pack ((Q.drop 80).take 8) 4419 24 2 5 vQ25_88 = vQ25_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_80 : Dense.pack (Q.drop 80) 4419 24 2 5 0 = vQ25_80 :=
  Dense.suffix (start := 80) (count := 8) qQ25_88 pQ25_80

private noncomputable def vQ25_72 : Nat :=
  sevenBlock! Q 4419 24 2 5 72 8 vQ25_80

private theorem pQ25_72 :
    Dense.pack ((Q.drop 72).take 8) 4419 24 2 5 vQ25_80 = vQ25_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_72 : Dense.pack (Q.drop 72) 4419 24 2 5 0 = vQ25_72 :=
  Dense.suffix (start := 72) (count := 8) qQ25_80 pQ25_72

private noncomputable def vQ25_64 : Nat :=
  sevenBlock! Q 4419 24 2 5 64 8 vQ25_72

private theorem pQ25_64 :
    Dense.pack ((Q.drop 64).take 8) 4419 24 2 5 vQ25_72 = vQ25_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_64 : Dense.pack (Q.drop 64) 4419 24 2 5 0 = vQ25_64 :=
  Dense.suffix (start := 64) (count := 8) qQ25_72 pQ25_64

private noncomputable def vQ25_56 : Nat :=
  sevenBlock! Q 4419 24 2 5 56 8 vQ25_64

private theorem pQ25_56 :
    Dense.pack ((Q.drop 56).take 8) 4419 24 2 5 vQ25_64 = vQ25_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_56 : Dense.pack (Q.drop 56) 4419 24 2 5 0 = vQ25_56 :=
  Dense.suffix (start := 56) (count := 8) qQ25_64 pQ25_56

private noncomputable def vQ25_48 : Nat :=
  sevenBlock! Q 4419 24 2 5 48 8 vQ25_56

private theorem pQ25_48 :
    Dense.pack ((Q.drop 48).take 8) 4419 24 2 5 vQ25_56 = vQ25_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_48 : Dense.pack (Q.drop 48) 4419 24 2 5 0 = vQ25_48 :=
  Dense.suffix (start := 48) (count := 8) qQ25_56 pQ25_48

private noncomputable def vQ25_40 : Nat :=
  sevenBlock! Q 4419 24 2 5 40 8 vQ25_48

private theorem pQ25_40 :
    Dense.pack ((Q.drop 40).take 8) 4419 24 2 5 vQ25_48 = vQ25_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_40 : Dense.pack (Q.drop 40) 4419 24 2 5 0 = vQ25_40 :=
  Dense.suffix (start := 40) (count := 8) qQ25_48 pQ25_40

private noncomputable def vQ25_32 : Nat :=
  sevenBlock! Q 4419 24 2 5 32 8 vQ25_40

private theorem pQ25_32 :
    Dense.pack ((Q.drop 32).take 8) 4419 24 2 5 vQ25_40 = vQ25_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_32 : Dense.pack (Q.drop 32) 4419 24 2 5 0 = vQ25_32 :=
  Dense.suffix (start := 32) (count := 8) qQ25_40 pQ25_32

private noncomputable def vQ25_24 : Nat :=
  sevenBlock! Q 4419 24 2 5 24 8 vQ25_32

private theorem pQ25_24 :
    Dense.pack ((Q.drop 24).take 8) 4419 24 2 5 vQ25_32 = vQ25_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_24 : Dense.pack (Q.drop 24) 4419 24 2 5 0 = vQ25_24 :=
  Dense.suffix (start := 24) (count := 8) qQ25_32 pQ25_24

private noncomputable def vQ25_16 : Nat :=
  sevenBlock! Q 4419 24 2 5 16 8 vQ25_24

private theorem pQ25_16 :
    Dense.pack ((Q.drop 16).take 8) 4419 24 2 5 vQ25_24 = vQ25_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_16 : Dense.pack (Q.drop 16) 4419 24 2 5 0 = vQ25_16 :=
  Dense.suffix (start := 16) (count := 8) qQ25_24 pQ25_16

private noncomputable def vQ25_8 : Nat :=
  sevenBlock! Q 4419 24 2 5 8 8 vQ25_16

private theorem pQ25_8 :
    Dense.pack ((Q.drop 8).take 8) 4419 24 2 5 vQ25_16 = vQ25_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_8 : Dense.pack (Q.drop 8) 4419 24 2 5 0 = vQ25_8 :=
  Dense.suffix (start := 8) (count := 8) qQ25_16 pQ25_8

private theorem pQ25_0 :
    Dense.pack (Q.take 8) 4419 24 2 5 vQ25_8 = result25 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ25_0 : Dense.pack Q 4419 24 2 5 0 = result25 :=
  Dense.first (count := 8) qQ25_8 pQ25_0

private theorem check25 : Dense.widePack P 4419 24 2 5 0 = Dense.widePack Q 4419 24 2 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP25_0,qQ25_0]

theorem rowB2 : Signed.testRow P Q 4419 m axis 2 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 6 := ht
  interval_cases t
  · exact Or.inr check20
  · exact Or.inr check21
  · exact Or.inr check22
  · exact Or.inr check23
  · exact Or.inr check24
  · exact Or.inr check25

end Erdos699.Peaks.Eight.Ord6210.P142
