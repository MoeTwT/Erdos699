module

public import Erdos699.EightSix2061Poly132BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 0 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Six2061.P132
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP00_132 : Nat :=
  sevenBlock! P 2230 13 0 0 132 1 0

private theorem qP00_132 : Dense.pack (P.drop 132) 2230 13 0 0 0 = vP00_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP00_120 : Nat :=
  sevenBlock! P 2230 13 0 0 120 12 vP00_132

private theorem pP00_120 :
    Dense.pack ((P.drop 120).take 12) 2230 13 0 0 vP00_132 = vP00_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_120 : Dense.pack (P.drop 120) 2230 13 0 0 0 = vP00_120 :=
  Dense.suffix (start := 120) (count := 12) qP00_132 pP00_120

private noncomputable def vP00_108 : Nat :=
  sevenBlock! P 2230 13 0 0 108 12 vP00_120

private theorem pP00_108 :
    Dense.pack ((P.drop 108).take 12) 2230 13 0 0 vP00_120 = vP00_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_108 : Dense.pack (P.drop 108) 2230 13 0 0 0 = vP00_108 :=
  Dense.suffix (start := 108) (count := 12) qP00_120 pP00_108

private noncomputable def vP00_96 : Nat :=
  sevenBlock! P 2230 13 0 0 96 12 vP00_108

private theorem pP00_96 :
    Dense.pack ((P.drop 96).take 12) 2230 13 0 0 vP00_108 = vP00_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_96 : Dense.pack (P.drop 96) 2230 13 0 0 0 = vP00_96 :=
  Dense.suffix (start := 96) (count := 12) qP00_108 pP00_96

private noncomputable def vP00_84 : Nat :=
  sevenBlock! P 2230 13 0 0 84 12 vP00_96

private theorem pP00_84 :
    Dense.pack ((P.drop 84).take 12) 2230 13 0 0 vP00_96 = vP00_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_84 : Dense.pack (P.drop 84) 2230 13 0 0 0 = vP00_84 :=
  Dense.suffix (start := 84) (count := 12) qP00_96 pP00_84

private noncomputable def vP00_72 : Nat :=
  sevenBlock! P 2230 13 0 0 72 12 vP00_84

private theorem pP00_72 :
    Dense.pack ((P.drop 72).take 12) 2230 13 0 0 vP00_84 = vP00_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_72 : Dense.pack (P.drop 72) 2230 13 0 0 0 = vP00_72 :=
  Dense.suffix (start := 72) (count := 12) qP00_84 pP00_72

private noncomputable def vP00_60 : Nat :=
  sevenBlock! P 2230 13 0 0 60 12 vP00_72

private theorem pP00_60 :
    Dense.pack ((P.drop 60).take 12) 2230 13 0 0 vP00_72 = vP00_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_60 : Dense.pack (P.drop 60) 2230 13 0 0 0 = vP00_60 :=
  Dense.suffix (start := 60) (count := 12) qP00_72 pP00_60

private noncomputable def vP00_48 : Nat :=
  sevenBlock! P 2230 13 0 0 48 12 vP00_60

private theorem pP00_48 :
    Dense.pack ((P.drop 48).take 12) 2230 13 0 0 vP00_60 = vP00_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_48 : Dense.pack (P.drop 48) 2230 13 0 0 0 = vP00_48 :=
  Dense.suffix (start := 48) (count := 12) qP00_60 pP00_48

private noncomputable def vP00_36 : Nat :=
  sevenBlock! P 2230 13 0 0 36 12 vP00_48

private theorem pP00_36 :
    Dense.pack ((P.drop 36).take 12) 2230 13 0 0 vP00_48 = vP00_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_36 : Dense.pack (P.drop 36) 2230 13 0 0 0 = vP00_36 :=
  Dense.suffix (start := 36) (count := 12) qP00_48 pP00_36

private noncomputable def vP00_24 : Nat :=
  sevenBlock! P 2230 13 0 0 24 12 vP00_36

private theorem pP00_24 :
    Dense.pack ((P.drop 24).take 12) 2230 13 0 0 vP00_36 = vP00_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_24 : Dense.pack (P.drop 24) 2230 13 0 0 0 = vP00_24 :=
  Dense.suffix (start := 24) (count := 12) qP00_36 pP00_24

private noncomputable def vP00_12 : Nat :=
  sevenBlock! P 2230 13 0 0 12 12 vP00_24

private theorem pP00_12 :
    Dense.pack ((P.drop 12).take 12) 2230 13 0 0 vP00_24 = vP00_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_12 : Dense.pack (P.drop 12) 2230 13 0 0 0 = vP00_12 :=
  Dense.suffix (start := 12) (count := 12) qP00_24 pP00_12

private noncomputable def result00 : Nat :=
  sevenBlock! P 2230 13 0 0 0 12 vP00_12

private theorem pP00_0 :
    Dense.pack (P.take 12) 2230 13 0 0 vP00_12 = result00 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_0 : Dense.pack P 2230 13 0 0 0 = result00 :=
  Dense.first (count := 12) qP00_12 pP00_0

private noncomputable def vQ00_132 : Nat :=
  sevenBlock! Q 2230 13 0 0 132 1 0

private theorem qQ00_132 : Dense.pack (Q.drop 132) 2230 13 0 0 0 = vQ00_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ00_120 : Nat :=
  sevenBlock! Q 2230 13 0 0 120 12 vQ00_132

private theorem pQ00_120 :
    Dense.pack ((Q.drop 120).take 12) 2230 13 0 0 vQ00_132 = vQ00_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_120 : Dense.pack (Q.drop 120) 2230 13 0 0 0 = vQ00_120 :=
  Dense.suffix (start := 120) (count := 12) qQ00_132 pQ00_120

private noncomputable def vQ00_108 : Nat :=
  sevenBlock! Q 2230 13 0 0 108 12 vQ00_120

private theorem pQ00_108 :
    Dense.pack ((Q.drop 108).take 12) 2230 13 0 0 vQ00_120 = vQ00_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_108 : Dense.pack (Q.drop 108) 2230 13 0 0 0 = vQ00_108 :=
  Dense.suffix (start := 108) (count := 12) qQ00_120 pQ00_108

private noncomputable def vQ00_96 : Nat :=
  sevenBlock! Q 2230 13 0 0 96 12 vQ00_108

private theorem pQ00_96 :
    Dense.pack ((Q.drop 96).take 12) 2230 13 0 0 vQ00_108 = vQ00_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_96 : Dense.pack (Q.drop 96) 2230 13 0 0 0 = vQ00_96 :=
  Dense.suffix (start := 96) (count := 12) qQ00_108 pQ00_96

private noncomputable def vQ00_84 : Nat :=
  sevenBlock! Q 2230 13 0 0 84 12 vQ00_96

private theorem pQ00_84 :
    Dense.pack ((Q.drop 84).take 12) 2230 13 0 0 vQ00_96 = vQ00_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_84 : Dense.pack (Q.drop 84) 2230 13 0 0 0 = vQ00_84 :=
  Dense.suffix (start := 84) (count := 12) qQ00_96 pQ00_84

private noncomputable def vQ00_72 : Nat :=
  sevenBlock! Q 2230 13 0 0 72 12 vQ00_84

private theorem pQ00_72 :
    Dense.pack ((Q.drop 72).take 12) 2230 13 0 0 vQ00_84 = vQ00_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_72 : Dense.pack (Q.drop 72) 2230 13 0 0 0 = vQ00_72 :=
  Dense.suffix (start := 72) (count := 12) qQ00_84 pQ00_72

private noncomputable def vQ00_60 : Nat :=
  sevenBlock! Q 2230 13 0 0 60 12 vQ00_72

private theorem pQ00_60 :
    Dense.pack ((Q.drop 60).take 12) 2230 13 0 0 vQ00_72 = vQ00_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_60 : Dense.pack (Q.drop 60) 2230 13 0 0 0 = vQ00_60 :=
  Dense.suffix (start := 60) (count := 12) qQ00_72 pQ00_60

private noncomputable def vQ00_48 : Nat :=
  sevenBlock! Q 2230 13 0 0 48 12 vQ00_60

private theorem pQ00_48 :
    Dense.pack ((Q.drop 48).take 12) 2230 13 0 0 vQ00_60 = vQ00_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_48 : Dense.pack (Q.drop 48) 2230 13 0 0 0 = vQ00_48 :=
  Dense.suffix (start := 48) (count := 12) qQ00_60 pQ00_48

private noncomputable def vQ00_36 : Nat :=
  sevenBlock! Q 2230 13 0 0 36 12 vQ00_48

private theorem pQ00_36 :
    Dense.pack ((Q.drop 36).take 12) 2230 13 0 0 vQ00_48 = vQ00_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_36 : Dense.pack (Q.drop 36) 2230 13 0 0 0 = vQ00_36 :=
  Dense.suffix (start := 36) (count := 12) qQ00_48 pQ00_36

private noncomputable def vQ00_24 : Nat :=
  sevenBlock! Q 2230 13 0 0 24 12 vQ00_36

private theorem pQ00_24 :
    Dense.pack ((Q.drop 24).take 12) 2230 13 0 0 vQ00_36 = vQ00_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_24 : Dense.pack (Q.drop 24) 2230 13 0 0 0 = vQ00_24 :=
  Dense.suffix (start := 24) (count := 12) qQ00_36 pQ00_24

private noncomputable def vQ00_12 : Nat :=
  sevenBlock! Q 2230 13 0 0 12 12 vQ00_24

private theorem pQ00_12 :
    Dense.pack ((Q.drop 12).take 12) 2230 13 0 0 vQ00_24 = vQ00_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_12 : Dense.pack (Q.drop 12) 2230 13 0 0 0 = vQ00_12 :=
  Dense.suffix (start := 12) (count := 12) qQ00_24 pQ00_12

private theorem pQ00_0 :
    Dense.pack (Q.take 12) 2230 13 0 0 vQ00_12 = result00 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_0 : Dense.pack Q 2230 13 0 0 0 = result00 :=
  Dense.first (count := 12) qQ00_12 pQ00_0

private theorem check00 : Dense.widePack P 2230 13 0 0 0 = Dense.widePack Q 2230 13 0 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP00_0,qQ00_0]

private theorem check01 : Dense.widePack P 2230 8 0 1 0 = Dense.widePack Q 2230 8 0 1 0 := by
  decide +kernel

private noncomputable def vP02_128 : Nat :=
  sevenBlock! P 2230 23 0 2 128 5 0

private theorem qP02_128 : Dense.pack (P.drop 128) 2230 23 0 2 0 = vP02_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP02_120 : Nat :=
  sevenBlock! P 2230 23 0 2 120 8 vP02_128

private theorem pP02_120 :
    Dense.pack ((P.drop 120).take 8) 2230 23 0 2 vP02_128 = vP02_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_120 : Dense.pack (P.drop 120) 2230 23 0 2 0 = vP02_120 :=
  Dense.suffix (start := 120) (count := 8) qP02_128 pP02_120

private noncomputable def vP02_112 : Nat :=
  sevenBlock! P 2230 23 0 2 112 8 vP02_120

private theorem pP02_112 :
    Dense.pack ((P.drop 112).take 8) 2230 23 0 2 vP02_120 = vP02_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_112 : Dense.pack (P.drop 112) 2230 23 0 2 0 = vP02_112 :=
  Dense.suffix (start := 112) (count := 8) qP02_120 pP02_112

private noncomputable def vP02_104 : Nat :=
  sevenBlock! P 2230 23 0 2 104 8 vP02_112

private theorem pP02_104 :
    Dense.pack ((P.drop 104).take 8) 2230 23 0 2 vP02_112 = vP02_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_104 : Dense.pack (P.drop 104) 2230 23 0 2 0 = vP02_104 :=
  Dense.suffix (start := 104) (count := 8) qP02_112 pP02_104

private noncomputable def vP02_96 : Nat :=
  sevenBlock! P 2230 23 0 2 96 8 vP02_104

private theorem pP02_96 :
    Dense.pack ((P.drop 96).take 8) 2230 23 0 2 vP02_104 = vP02_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_96 : Dense.pack (P.drop 96) 2230 23 0 2 0 = vP02_96 :=
  Dense.suffix (start := 96) (count := 8) qP02_104 pP02_96

private noncomputable def vP02_88 : Nat :=
  sevenBlock! P 2230 23 0 2 88 8 vP02_96

private theorem pP02_88 :
    Dense.pack ((P.drop 88).take 8) 2230 23 0 2 vP02_96 = vP02_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_88 : Dense.pack (P.drop 88) 2230 23 0 2 0 = vP02_88 :=
  Dense.suffix (start := 88) (count := 8) qP02_96 pP02_88

private noncomputable def vP02_80 : Nat :=
  sevenBlock! P 2230 23 0 2 80 8 vP02_88

private theorem pP02_80 :
    Dense.pack ((P.drop 80).take 8) 2230 23 0 2 vP02_88 = vP02_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_80 : Dense.pack (P.drop 80) 2230 23 0 2 0 = vP02_80 :=
  Dense.suffix (start := 80) (count := 8) qP02_88 pP02_80

private noncomputable def vP02_72 : Nat :=
  sevenBlock! P 2230 23 0 2 72 8 vP02_80

private theorem pP02_72 :
    Dense.pack ((P.drop 72).take 8) 2230 23 0 2 vP02_80 = vP02_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_72 : Dense.pack (P.drop 72) 2230 23 0 2 0 = vP02_72 :=
  Dense.suffix (start := 72) (count := 8) qP02_80 pP02_72

private noncomputable def vP02_64 : Nat :=
  sevenBlock! P 2230 23 0 2 64 8 vP02_72

private theorem pP02_64 :
    Dense.pack ((P.drop 64).take 8) 2230 23 0 2 vP02_72 = vP02_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_64 : Dense.pack (P.drop 64) 2230 23 0 2 0 = vP02_64 :=
  Dense.suffix (start := 64) (count := 8) qP02_72 pP02_64

private noncomputable def vP02_56 : Nat :=
  sevenBlock! P 2230 23 0 2 56 8 vP02_64

private theorem pP02_56 :
    Dense.pack ((P.drop 56).take 8) 2230 23 0 2 vP02_64 = vP02_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_56 : Dense.pack (P.drop 56) 2230 23 0 2 0 = vP02_56 :=
  Dense.suffix (start := 56) (count := 8) qP02_64 pP02_56

private noncomputable def vP02_48 : Nat :=
  sevenBlock! P 2230 23 0 2 48 8 vP02_56

private theorem pP02_48 :
    Dense.pack ((P.drop 48).take 8) 2230 23 0 2 vP02_56 = vP02_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_48 : Dense.pack (P.drop 48) 2230 23 0 2 0 = vP02_48 :=
  Dense.suffix (start := 48) (count := 8) qP02_56 pP02_48

private noncomputable def vP02_40 : Nat :=
  sevenBlock! P 2230 23 0 2 40 8 vP02_48

private theorem pP02_40 :
    Dense.pack ((P.drop 40).take 8) 2230 23 0 2 vP02_48 = vP02_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_40 : Dense.pack (P.drop 40) 2230 23 0 2 0 = vP02_40 :=
  Dense.suffix (start := 40) (count := 8) qP02_48 pP02_40

private noncomputable def vP02_32 : Nat :=
  sevenBlock! P 2230 23 0 2 32 8 vP02_40

private theorem pP02_32 :
    Dense.pack ((P.drop 32).take 8) 2230 23 0 2 vP02_40 = vP02_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_32 : Dense.pack (P.drop 32) 2230 23 0 2 0 = vP02_32 :=
  Dense.suffix (start := 32) (count := 8) qP02_40 pP02_32

private noncomputable def vP02_24 : Nat :=
  sevenBlock! P 2230 23 0 2 24 8 vP02_32

private theorem pP02_24 :
    Dense.pack ((P.drop 24).take 8) 2230 23 0 2 vP02_32 = vP02_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_24 : Dense.pack (P.drop 24) 2230 23 0 2 0 = vP02_24 :=
  Dense.suffix (start := 24) (count := 8) qP02_32 pP02_24

private noncomputable def vP02_16 : Nat :=
  sevenBlock! P 2230 23 0 2 16 8 vP02_24

private theorem pP02_16 :
    Dense.pack ((P.drop 16).take 8) 2230 23 0 2 vP02_24 = vP02_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_16 : Dense.pack (P.drop 16) 2230 23 0 2 0 = vP02_16 :=
  Dense.suffix (start := 16) (count := 8) qP02_24 pP02_16

private noncomputable def vP02_8 : Nat :=
  sevenBlock! P 2230 23 0 2 8 8 vP02_16

private theorem pP02_8 :
    Dense.pack ((P.drop 8).take 8) 2230 23 0 2 vP02_16 = vP02_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_8 : Dense.pack (P.drop 8) 2230 23 0 2 0 = vP02_8 :=
  Dense.suffix (start := 8) (count := 8) qP02_16 pP02_8

private noncomputable def result02 : Nat :=
  sevenBlock! P 2230 23 0 2 0 8 vP02_8

private theorem pP02_0 :
    Dense.pack (P.take 8) 2230 23 0 2 vP02_8 = result02 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_0 : Dense.pack P 2230 23 0 2 0 = result02 :=
  Dense.first (count := 8) qP02_8 pP02_0

private noncomputable def vQ02_128 : Nat :=
  sevenBlock! Q 2230 23 0 2 128 5 0

private theorem qQ02_128 : Dense.pack (Q.drop 128) 2230 23 0 2 0 = vQ02_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ02_120 : Nat :=
  sevenBlock! Q 2230 23 0 2 120 8 vQ02_128

private theorem pQ02_120 :
    Dense.pack ((Q.drop 120).take 8) 2230 23 0 2 vQ02_128 = vQ02_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_120 : Dense.pack (Q.drop 120) 2230 23 0 2 0 = vQ02_120 :=
  Dense.suffix (start := 120) (count := 8) qQ02_128 pQ02_120

private noncomputable def vQ02_112 : Nat :=
  sevenBlock! Q 2230 23 0 2 112 8 vQ02_120

private theorem pQ02_112 :
    Dense.pack ((Q.drop 112).take 8) 2230 23 0 2 vQ02_120 = vQ02_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_112 : Dense.pack (Q.drop 112) 2230 23 0 2 0 = vQ02_112 :=
  Dense.suffix (start := 112) (count := 8) qQ02_120 pQ02_112

private noncomputable def vQ02_104 : Nat :=
  sevenBlock! Q 2230 23 0 2 104 8 vQ02_112

private theorem pQ02_104 :
    Dense.pack ((Q.drop 104).take 8) 2230 23 0 2 vQ02_112 = vQ02_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_104 : Dense.pack (Q.drop 104) 2230 23 0 2 0 = vQ02_104 :=
  Dense.suffix (start := 104) (count := 8) qQ02_112 pQ02_104

private noncomputable def vQ02_96 : Nat :=
  sevenBlock! Q 2230 23 0 2 96 8 vQ02_104

private theorem pQ02_96 :
    Dense.pack ((Q.drop 96).take 8) 2230 23 0 2 vQ02_104 = vQ02_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_96 : Dense.pack (Q.drop 96) 2230 23 0 2 0 = vQ02_96 :=
  Dense.suffix (start := 96) (count := 8) qQ02_104 pQ02_96

private noncomputable def vQ02_88 : Nat :=
  sevenBlock! Q 2230 23 0 2 88 8 vQ02_96

private theorem pQ02_88 :
    Dense.pack ((Q.drop 88).take 8) 2230 23 0 2 vQ02_96 = vQ02_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_88 : Dense.pack (Q.drop 88) 2230 23 0 2 0 = vQ02_88 :=
  Dense.suffix (start := 88) (count := 8) qQ02_96 pQ02_88

private noncomputable def vQ02_80 : Nat :=
  sevenBlock! Q 2230 23 0 2 80 8 vQ02_88

private theorem pQ02_80 :
    Dense.pack ((Q.drop 80).take 8) 2230 23 0 2 vQ02_88 = vQ02_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_80 : Dense.pack (Q.drop 80) 2230 23 0 2 0 = vQ02_80 :=
  Dense.suffix (start := 80) (count := 8) qQ02_88 pQ02_80

private noncomputable def vQ02_72 : Nat :=
  sevenBlock! Q 2230 23 0 2 72 8 vQ02_80

private theorem pQ02_72 :
    Dense.pack ((Q.drop 72).take 8) 2230 23 0 2 vQ02_80 = vQ02_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_72 : Dense.pack (Q.drop 72) 2230 23 0 2 0 = vQ02_72 :=
  Dense.suffix (start := 72) (count := 8) qQ02_80 pQ02_72

private noncomputable def vQ02_64 : Nat :=
  sevenBlock! Q 2230 23 0 2 64 8 vQ02_72

private theorem pQ02_64 :
    Dense.pack ((Q.drop 64).take 8) 2230 23 0 2 vQ02_72 = vQ02_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_64 : Dense.pack (Q.drop 64) 2230 23 0 2 0 = vQ02_64 :=
  Dense.suffix (start := 64) (count := 8) qQ02_72 pQ02_64

private noncomputable def vQ02_56 : Nat :=
  sevenBlock! Q 2230 23 0 2 56 8 vQ02_64

private theorem pQ02_56 :
    Dense.pack ((Q.drop 56).take 8) 2230 23 0 2 vQ02_64 = vQ02_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_56 : Dense.pack (Q.drop 56) 2230 23 0 2 0 = vQ02_56 :=
  Dense.suffix (start := 56) (count := 8) qQ02_64 pQ02_56

private noncomputable def vQ02_48 : Nat :=
  sevenBlock! Q 2230 23 0 2 48 8 vQ02_56

private theorem pQ02_48 :
    Dense.pack ((Q.drop 48).take 8) 2230 23 0 2 vQ02_56 = vQ02_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_48 : Dense.pack (Q.drop 48) 2230 23 0 2 0 = vQ02_48 :=
  Dense.suffix (start := 48) (count := 8) qQ02_56 pQ02_48

private noncomputable def vQ02_40 : Nat :=
  sevenBlock! Q 2230 23 0 2 40 8 vQ02_48

private theorem pQ02_40 :
    Dense.pack ((Q.drop 40).take 8) 2230 23 0 2 vQ02_48 = vQ02_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_40 : Dense.pack (Q.drop 40) 2230 23 0 2 0 = vQ02_40 :=
  Dense.suffix (start := 40) (count := 8) qQ02_48 pQ02_40

private noncomputable def vQ02_32 : Nat :=
  sevenBlock! Q 2230 23 0 2 32 8 vQ02_40

private theorem pQ02_32 :
    Dense.pack ((Q.drop 32).take 8) 2230 23 0 2 vQ02_40 = vQ02_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_32 : Dense.pack (Q.drop 32) 2230 23 0 2 0 = vQ02_32 :=
  Dense.suffix (start := 32) (count := 8) qQ02_40 pQ02_32

private noncomputable def vQ02_24 : Nat :=
  sevenBlock! Q 2230 23 0 2 24 8 vQ02_32

private theorem pQ02_24 :
    Dense.pack ((Q.drop 24).take 8) 2230 23 0 2 vQ02_32 = vQ02_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_24 : Dense.pack (Q.drop 24) 2230 23 0 2 0 = vQ02_24 :=
  Dense.suffix (start := 24) (count := 8) qQ02_32 pQ02_24

private noncomputable def vQ02_16 : Nat :=
  sevenBlock! Q 2230 23 0 2 16 8 vQ02_24

private theorem pQ02_16 :
    Dense.pack ((Q.drop 16).take 8) 2230 23 0 2 vQ02_24 = vQ02_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_16 : Dense.pack (Q.drop 16) 2230 23 0 2 0 = vQ02_16 :=
  Dense.suffix (start := 16) (count := 8) qQ02_24 pQ02_16

private noncomputable def vQ02_8 : Nat :=
  sevenBlock! Q 2230 23 0 2 8 8 vQ02_16

private theorem pQ02_8 :
    Dense.pack ((Q.drop 8).take 8) 2230 23 0 2 vQ02_16 = vQ02_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_8 : Dense.pack (Q.drop 8) 2230 23 0 2 0 = vQ02_8 :=
  Dense.suffix (start := 8) (count := 8) qQ02_16 pQ02_8

private theorem pQ02_0 :
    Dense.pack (Q.take 8) 2230 23 0 2 vQ02_8 = result02 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_0 : Dense.pack Q 2230 23 0 2 0 = result02 :=
  Dense.first (count := 8) qQ02_8 pQ02_0

private theorem check02 : Dense.widePack P 2230 23 0 2 0 = Dense.widePack Q 2230 23 0 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP02_0,qQ02_0]

private noncomputable def vP03_128 : Nat :=
  sevenBlock! P 2230 36 0 3 128 5 0

private theorem qP03_128 : Dense.pack (P.drop 128) 2230 36 0 3 0 = vP03_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP03_120 : Nat :=
  sevenBlock! P 2230 36 0 3 120 8 vP03_128

private theorem pP03_120 :
    Dense.pack ((P.drop 120).take 8) 2230 36 0 3 vP03_128 = vP03_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_120 : Dense.pack (P.drop 120) 2230 36 0 3 0 = vP03_120 :=
  Dense.suffix (start := 120) (count := 8) qP03_128 pP03_120

private noncomputable def vP03_112 : Nat :=
  sevenBlock! P 2230 36 0 3 112 8 vP03_120

private theorem pP03_112 :
    Dense.pack ((P.drop 112).take 8) 2230 36 0 3 vP03_120 = vP03_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_112 : Dense.pack (P.drop 112) 2230 36 0 3 0 = vP03_112 :=
  Dense.suffix (start := 112) (count := 8) qP03_120 pP03_112

private noncomputable def vP03_104 : Nat :=
  sevenBlock! P 2230 36 0 3 104 8 vP03_112

private theorem pP03_104 :
    Dense.pack ((P.drop 104).take 8) 2230 36 0 3 vP03_112 = vP03_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_104 : Dense.pack (P.drop 104) 2230 36 0 3 0 = vP03_104 :=
  Dense.suffix (start := 104) (count := 8) qP03_112 pP03_104

private noncomputable def vP03_96 : Nat :=
  sevenBlock! P 2230 36 0 3 96 8 vP03_104

private theorem pP03_96 :
    Dense.pack ((P.drop 96).take 8) 2230 36 0 3 vP03_104 = vP03_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_96 : Dense.pack (P.drop 96) 2230 36 0 3 0 = vP03_96 :=
  Dense.suffix (start := 96) (count := 8) qP03_104 pP03_96

private noncomputable def vP03_88 : Nat :=
  sevenBlock! P 2230 36 0 3 88 8 vP03_96

private theorem pP03_88 :
    Dense.pack ((P.drop 88).take 8) 2230 36 0 3 vP03_96 = vP03_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_88 : Dense.pack (P.drop 88) 2230 36 0 3 0 = vP03_88 :=
  Dense.suffix (start := 88) (count := 8) qP03_96 pP03_88

private noncomputable def vP03_80 : Nat :=
  sevenBlock! P 2230 36 0 3 80 8 vP03_88

private theorem pP03_80 :
    Dense.pack ((P.drop 80).take 8) 2230 36 0 3 vP03_88 = vP03_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_80 : Dense.pack (P.drop 80) 2230 36 0 3 0 = vP03_80 :=
  Dense.suffix (start := 80) (count := 8) qP03_88 pP03_80

private noncomputable def vP03_72 : Nat :=
  sevenBlock! P 2230 36 0 3 72 8 vP03_80

private theorem pP03_72 :
    Dense.pack ((P.drop 72).take 8) 2230 36 0 3 vP03_80 = vP03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_72 : Dense.pack (P.drop 72) 2230 36 0 3 0 = vP03_72 :=
  Dense.suffix (start := 72) (count := 8) qP03_80 pP03_72

private noncomputable def vP03_64 : Nat :=
  sevenBlock! P 2230 36 0 3 64 8 vP03_72

private theorem pP03_64 :
    Dense.pack ((P.drop 64).take 8) 2230 36 0 3 vP03_72 = vP03_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_64 : Dense.pack (P.drop 64) 2230 36 0 3 0 = vP03_64 :=
  Dense.suffix (start := 64) (count := 8) qP03_72 pP03_64

private noncomputable def vP03_56 : Nat :=
  sevenBlock! P 2230 36 0 3 56 8 vP03_64

private theorem pP03_56 :
    Dense.pack ((P.drop 56).take 8) 2230 36 0 3 vP03_64 = vP03_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_56 : Dense.pack (P.drop 56) 2230 36 0 3 0 = vP03_56 :=
  Dense.suffix (start := 56) (count := 8) qP03_64 pP03_56

private noncomputable def vP03_48 : Nat :=
  sevenBlock! P 2230 36 0 3 48 8 vP03_56

private theorem pP03_48 :
    Dense.pack ((P.drop 48).take 8) 2230 36 0 3 vP03_56 = vP03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_48 : Dense.pack (P.drop 48) 2230 36 0 3 0 = vP03_48 :=
  Dense.suffix (start := 48) (count := 8) qP03_56 pP03_48

private noncomputable def vP03_40 : Nat :=
  sevenBlock! P 2230 36 0 3 40 8 vP03_48

private theorem pP03_40 :
    Dense.pack ((P.drop 40).take 8) 2230 36 0 3 vP03_48 = vP03_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_40 : Dense.pack (P.drop 40) 2230 36 0 3 0 = vP03_40 :=
  Dense.suffix (start := 40) (count := 8) qP03_48 pP03_40

private noncomputable def vP03_32 : Nat :=
  sevenBlock! P 2230 36 0 3 32 8 vP03_40

private theorem pP03_32 :
    Dense.pack ((P.drop 32).take 8) 2230 36 0 3 vP03_40 = vP03_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_32 : Dense.pack (P.drop 32) 2230 36 0 3 0 = vP03_32 :=
  Dense.suffix (start := 32) (count := 8) qP03_40 pP03_32

private noncomputable def vP03_24 : Nat :=
  sevenBlock! P 2230 36 0 3 24 8 vP03_32

private theorem pP03_24 :
    Dense.pack ((P.drop 24).take 8) 2230 36 0 3 vP03_32 = vP03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_24 : Dense.pack (P.drop 24) 2230 36 0 3 0 = vP03_24 :=
  Dense.suffix (start := 24) (count := 8) qP03_32 pP03_24

private noncomputable def vP03_16 : Nat :=
  sevenBlock! P 2230 36 0 3 16 8 vP03_24

private theorem pP03_16 :
    Dense.pack ((P.drop 16).take 8) 2230 36 0 3 vP03_24 = vP03_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_16 : Dense.pack (P.drop 16) 2230 36 0 3 0 = vP03_16 :=
  Dense.suffix (start := 16) (count := 8) qP03_24 pP03_16

private noncomputable def vP03_8 : Nat :=
  sevenBlock! P 2230 36 0 3 8 8 vP03_16

private theorem pP03_8 :
    Dense.pack ((P.drop 8).take 8) 2230 36 0 3 vP03_16 = vP03_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_8 : Dense.pack (P.drop 8) 2230 36 0 3 0 = vP03_8 :=
  Dense.suffix (start := 8) (count := 8) qP03_16 pP03_8

private noncomputable def result03 : Nat :=
  sevenBlock! P 2230 36 0 3 0 8 vP03_8

private theorem pP03_0 :
    Dense.pack (P.take 8) 2230 36 0 3 vP03_8 = result03 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_0 : Dense.pack P 2230 36 0 3 0 = result03 :=
  Dense.first (count := 8) qP03_8 pP03_0

private noncomputable def vQ03_128 : Nat :=
  sevenBlock! Q 2230 36 0 3 128 5 0

private theorem qQ03_128 : Dense.pack (Q.drop 128) 2230 36 0 3 0 = vQ03_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ03_120 : Nat :=
  sevenBlock! Q 2230 36 0 3 120 8 vQ03_128

private theorem pQ03_120 :
    Dense.pack ((Q.drop 120).take 8) 2230 36 0 3 vQ03_128 = vQ03_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_120 : Dense.pack (Q.drop 120) 2230 36 0 3 0 = vQ03_120 :=
  Dense.suffix (start := 120) (count := 8) qQ03_128 pQ03_120

private noncomputable def vQ03_112 : Nat :=
  sevenBlock! Q 2230 36 0 3 112 8 vQ03_120

private theorem pQ03_112 :
    Dense.pack ((Q.drop 112).take 8) 2230 36 0 3 vQ03_120 = vQ03_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_112 : Dense.pack (Q.drop 112) 2230 36 0 3 0 = vQ03_112 :=
  Dense.suffix (start := 112) (count := 8) qQ03_120 pQ03_112

private noncomputable def vQ03_104 : Nat :=
  sevenBlock! Q 2230 36 0 3 104 8 vQ03_112

private theorem pQ03_104 :
    Dense.pack ((Q.drop 104).take 8) 2230 36 0 3 vQ03_112 = vQ03_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_104 : Dense.pack (Q.drop 104) 2230 36 0 3 0 = vQ03_104 :=
  Dense.suffix (start := 104) (count := 8) qQ03_112 pQ03_104

private noncomputable def vQ03_96 : Nat :=
  sevenBlock! Q 2230 36 0 3 96 8 vQ03_104

private theorem pQ03_96 :
    Dense.pack ((Q.drop 96).take 8) 2230 36 0 3 vQ03_104 = vQ03_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_96 : Dense.pack (Q.drop 96) 2230 36 0 3 0 = vQ03_96 :=
  Dense.suffix (start := 96) (count := 8) qQ03_104 pQ03_96

private noncomputable def vQ03_88 : Nat :=
  sevenBlock! Q 2230 36 0 3 88 8 vQ03_96

private theorem pQ03_88 :
    Dense.pack ((Q.drop 88).take 8) 2230 36 0 3 vQ03_96 = vQ03_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_88 : Dense.pack (Q.drop 88) 2230 36 0 3 0 = vQ03_88 :=
  Dense.suffix (start := 88) (count := 8) qQ03_96 pQ03_88

private noncomputable def vQ03_80 : Nat :=
  sevenBlock! Q 2230 36 0 3 80 8 vQ03_88

private theorem pQ03_80 :
    Dense.pack ((Q.drop 80).take 8) 2230 36 0 3 vQ03_88 = vQ03_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_80 : Dense.pack (Q.drop 80) 2230 36 0 3 0 = vQ03_80 :=
  Dense.suffix (start := 80) (count := 8) qQ03_88 pQ03_80

private noncomputable def vQ03_72 : Nat :=
  sevenBlock! Q 2230 36 0 3 72 8 vQ03_80

private theorem pQ03_72 :
    Dense.pack ((Q.drop 72).take 8) 2230 36 0 3 vQ03_80 = vQ03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_72 : Dense.pack (Q.drop 72) 2230 36 0 3 0 = vQ03_72 :=
  Dense.suffix (start := 72) (count := 8) qQ03_80 pQ03_72

private noncomputable def vQ03_64 : Nat :=
  sevenBlock! Q 2230 36 0 3 64 8 vQ03_72

private theorem pQ03_64 :
    Dense.pack ((Q.drop 64).take 8) 2230 36 0 3 vQ03_72 = vQ03_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_64 : Dense.pack (Q.drop 64) 2230 36 0 3 0 = vQ03_64 :=
  Dense.suffix (start := 64) (count := 8) qQ03_72 pQ03_64

private noncomputable def vQ03_56 : Nat :=
  sevenBlock! Q 2230 36 0 3 56 8 vQ03_64

private theorem pQ03_56 :
    Dense.pack ((Q.drop 56).take 8) 2230 36 0 3 vQ03_64 = vQ03_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_56 : Dense.pack (Q.drop 56) 2230 36 0 3 0 = vQ03_56 :=
  Dense.suffix (start := 56) (count := 8) qQ03_64 pQ03_56

private noncomputable def vQ03_48 : Nat :=
  sevenBlock! Q 2230 36 0 3 48 8 vQ03_56

private theorem pQ03_48 :
    Dense.pack ((Q.drop 48).take 8) 2230 36 0 3 vQ03_56 = vQ03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_48 : Dense.pack (Q.drop 48) 2230 36 0 3 0 = vQ03_48 :=
  Dense.suffix (start := 48) (count := 8) qQ03_56 pQ03_48

private noncomputable def vQ03_40 : Nat :=
  sevenBlock! Q 2230 36 0 3 40 8 vQ03_48

private theorem pQ03_40 :
    Dense.pack ((Q.drop 40).take 8) 2230 36 0 3 vQ03_48 = vQ03_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_40 : Dense.pack (Q.drop 40) 2230 36 0 3 0 = vQ03_40 :=
  Dense.suffix (start := 40) (count := 8) qQ03_48 pQ03_40

private noncomputable def vQ03_32 : Nat :=
  sevenBlock! Q 2230 36 0 3 32 8 vQ03_40

private theorem pQ03_32 :
    Dense.pack ((Q.drop 32).take 8) 2230 36 0 3 vQ03_40 = vQ03_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_32 : Dense.pack (Q.drop 32) 2230 36 0 3 0 = vQ03_32 :=
  Dense.suffix (start := 32) (count := 8) qQ03_40 pQ03_32

private noncomputable def vQ03_24 : Nat :=
  sevenBlock! Q 2230 36 0 3 24 8 vQ03_32

private theorem pQ03_24 :
    Dense.pack ((Q.drop 24).take 8) 2230 36 0 3 vQ03_32 = vQ03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_24 : Dense.pack (Q.drop 24) 2230 36 0 3 0 = vQ03_24 :=
  Dense.suffix (start := 24) (count := 8) qQ03_32 pQ03_24

private noncomputable def vQ03_16 : Nat :=
  sevenBlock! Q 2230 36 0 3 16 8 vQ03_24

private theorem pQ03_16 :
    Dense.pack ((Q.drop 16).take 8) 2230 36 0 3 vQ03_24 = vQ03_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_16 : Dense.pack (Q.drop 16) 2230 36 0 3 0 = vQ03_16 :=
  Dense.suffix (start := 16) (count := 8) qQ03_24 pQ03_16

private noncomputable def vQ03_8 : Nat :=
  sevenBlock! Q 2230 36 0 3 8 8 vQ03_16

private theorem pQ03_8 :
    Dense.pack ((Q.drop 8).take 8) 2230 36 0 3 vQ03_16 = vQ03_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_8 : Dense.pack (Q.drop 8) 2230 36 0 3 0 = vQ03_8 :=
  Dense.suffix (start := 8) (count := 8) qQ03_16 pQ03_8

private theorem pQ03_0 :
    Dense.pack (Q.take 8) 2230 36 0 3 vQ03_8 = result03 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_0 : Dense.pack Q 2230 36 0 3 0 = result03 :=
  Dense.first (count := 8) qQ03_8 pQ03_0

private theorem check03 : Dense.widePack P 2230 36 0 3 0 = Dense.widePack Q 2230 36 0 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP03_0,qQ03_0]

private noncomputable def vP04_128 : Nat :=
  sevenBlock! P 2230 32 0 4 128 5 0

private theorem qP04_128 : Dense.pack (P.drop 128) 2230 32 0 4 0 = vP04_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP04_120 : Nat :=
  sevenBlock! P 2230 32 0 4 120 8 vP04_128

private theorem pP04_120 :
    Dense.pack ((P.drop 120).take 8) 2230 32 0 4 vP04_128 = vP04_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_120 : Dense.pack (P.drop 120) 2230 32 0 4 0 = vP04_120 :=
  Dense.suffix (start := 120) (count := 8) qP04_128 pP04_120

private noncomputable def vP04_112 : Nat :=
  sevenBlock! P 2230 32 0 4 112 8 vP04_120

private theorem pP04_112 :
    Dense.pack ((P.drop 112).take 8) 2230 32 0 4 vP04_120 = vP04_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_112 : Dense.pack (P.drop 112) 2230 32 0 4 0 = vP04_112 :=
  Dense.suffix (start := 112) (count := 8) qP04_120 pP04_112

private noncomputable def vP04_104 : Nat :=
  sevenBlock! P 2230 32 0 4 104 8 vP04_112

private theorem pP04_104 :
    Dense.pack ((P.drop 104).take 8) 2230 32 0 4 vP04_112 = vP04_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_104 : Dense.pack (P.drop 104) 2230 32 0 4 0 = vP04_104 :=
  Dense.suffix (start := 104) (count := 8) qP04_112 pP04_104

private noncomputable def vP04_96 : Nat :=
  sevenBlock! P 2230 32 0 4 96 8 vP04_104

private theorem pP04_96 :
    Dense.pack ((P.drop 96).take 8) 2230 32 0 4 vP04_104 = vP04_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_96 : Dense.pack (P.drop 96) 2230 32 0 4 0 = vP04_96 :=
  Dense.suffix (start := 96) (count := 8) qP04_104 pP04_96

private noncomputable def vP04_88 : Nat :=
  sevenBlock! P 2230 32 0 4 88 8 vP04_96

private theorem pP04_88 :
    Dense.pack ((P.drop 88).take 8) 2230 32 0 4 vP04_96 = vP04_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_88 : Dense.pack (P.drop 88) 2230 32 0 4 0 = vP04_88 :=
  Dense.suffix (start := 88) (count := 8) qP04_96 pP04_88

private noncomputable def vP04_80 : Nat :=
  sevenBlock! P 2230 32 0 4 80 8 vP04_88

private theorem pP04_80 :
    Dense.pack ((P.drop 80).take 8) 2230 32 0 4 vP04_88 = vP04_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_80 : Dense.pack (P.drop 80) 2230 32 0 4 0 = vP04_80 :=
  Dense.suffix (start := 80) (count := 8) qP04_88 pP04_80

private noncomputable def vP04_72 : Nat :=
  sevenBlock! P 2230 32 0 4 72 8 vP04_80

private theorem pP04_72 :
    Dense.pack ((P.drop 72).take 8) 2230 32 0 4 vP04_80 = vP04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_72 : Dense.pack (P.drop 72) 2230 32 0 4 0 = vP04_72 :=
  Dense.suffix (start := 72) (count := 8) qP04_80 pP04_72

private noncomputable def vP04_64 : Nat :=
  sevenBlock! P 2230 32 0 4 64 8 vP04_72

private theorem pP04_64 :
    Dense.pack ((P.drop 64).take 8) 2230 32 0 4 vP04_72 = vP04_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_64 : Dense.pack (P.drop 64) 2230 32 0 4 0 = vP04_64 :=
  Dense.suffix (start := 64) (count := 8) qP04_72 pP04_64

private noncomputable def vP04_56 : Nat :=
  sevenBlock! P 2230 32 0 4 56 8 vP04_64

private theorem pP04_56 :
    Dense.pack ((P.drop 56).take 8) 2230 32 0 4 vP04_64 = vP04_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_56 : Dense.pack (P.drop 56) 2230 32 0 4 0 = vP04_56 :=
  Dense.suffix (start := 56) (count := 8) qP04_64 pP04_56

private noncomputable def vP04_48 : Nat :=
  sevenBlock! P 2230 32 0 4 48 8 vP04_56

private theorem pP04_48 :
    Dense.pack ((P.drop 48).take 8) 2230 32 0 4 vP04_56 = vP04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_48 : Dense.pack (P.drop 48) 2230 32 0 4 0 = vP04_48 :=
  Dense.suffix (start := 48) (count := 8) qP04_56 pP04_48

private noncomputable def vP04_40 : Nat :=
  sevenBlock! P 2230 32 0 4 40 8 vP04_48

private theorem pP04_40 :
    Dense.pack ((P.drop 40).take 8) 2230 32 0 4 vP04_48 = vP04_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_40 : Dense.pack (P.drop 40) 2230 32 0 4 0 = vP04_40 :=
  Dense.suffix (start := 40) (count := 8) qP04_48 pP04_40

private noncomputable def vP04_32 : Nat :=
  sevenBlock! P 2230 32 0 4 32 8 vP04_40

private theorem pP04_32 :
    Dense.pack ((P.drop 32).take 8) 2230 32 0 4 vP04_40 = vP04_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_32 : Dense.pack (P.drop 32) 2230 32 0 4 0 = vP04_32 :=
  Dense.suffix (start := 32) (count := 8) qP04_40 pP04_32

private noncomputable def vP04_24 : Nat :=
  sevenBlock! P 2230 32 0 4 24 8 vP04_32

private theorem pP04_24 :
    Dense.pack ((P.drop 24).take 8) 2230 32 0 4 vP04_32 = vP04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_24 : Dense.pack (P.drop 24) 2230 32 0 4 0 = vP04_24 :=
  Dense.suffix (start := 24) (count := 8) qP04_32 pP04_24

private noncomputable def vP04_16 : Nat :=
  sevenBlock! P 2230 32 0 4 16 8 vP04_24

private theorem pP04_16 :
    Dense.pack ((P.drop 16).take 8) 2230 32 0 4 vP04_24 = vP04_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_16 : Dense.pack (P.drop 16) 2230 32 0 4 0 = vP04_16 :=
  Dense.suffix (start := 16) (count := 8) qP04_24 pP04_16

private noncomputable def vP04_8 : Nat :=
  sevenBlock! P 2230 32 0 4 8 8 vP04_16

private theorem pP04_8 :
    Dense.pack ((P.drop 8).take 8) 2230 32 0 4 vP04_16 = vP04_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_8 : Dense.pack (P.drop 8) 2230 32 0 4 0 = vP04_8 :=
  Dense.suffix (start := 8) (count := 8) qP04_16 pP04_8

private noncomputable def result04 : Nat :=
  sevenBlock! P 2230 32 0 4 0 8 vP04_8

private theorem pP04_0 :
    Dense.pack (P.take 8) 2230 32 0 4 vP04_8 = result04 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_0 : Dense.pack P 2230 32 0 4 0 = result04 :=
  Dense.first (count := 8) qP04_8 pP04_0

private noncomputable def vQ04_128 : Nat :=
  sevenBlock! Q 2230 32 0 4 128 5 0

private theorem qQ04_128 : Dense.pack (Q.drop 128) 2230 32 0 4 0 = vQ04_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ04_120 : Nat :=
  sevenBlock! Q 2230 32 0 4 120 8 vQ04_128

private theorem pQ04_120 :
    Dense.pack ((Q.drop 120).take 8) 2230 32 0 4 vQ04_128 = vQ04_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_120 : Dense.pack (Q.drop 120) 2230 32 0 4 0 = vQ04_120 :=
  Dense.suffix (start := 120) (count := 8) qQ04_128 pQ04_120

private noncomputable def vQ04_112 : Nat :=
  sevenBlock! Q 2230 32 0 4 112 8 vQ04_120

private theorem pQ04_112 :
    Dense.pack ((Q.drop 112).take 8) 2230 32 0 4 vQ04_120 = vQ04_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_112 : Dense.pack (Q.drop 112) 2230 32 0 4 0 = vQ04_112 :=
  Dense.suffix (start := 112) (count := 8) qQ04_120 pQ04_112

private noncomputable def vQ04_104 : Nat :=
  sevenBlock! Q 2230 32 0 4 104 8 vQ04_112

private theorem pQ04_104 :
    Dense.pack ((Q.drop 104).take 8) 2230 32 0 4 vQ04_112 = vQ04_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_104 : Dense.pack (Q.drop 104) 2230 32 0 4 0 = vQ04_104 :=
  Dense.suffix (start := 104) (count := 8) qQ04_112 pQ04_104

private noncomputable def vQ04_96 : Nat :=
  sevenBlock! Q 2230 32 0 4 96 8 vQ04_104

private theorem pQ04_96 :
    Dense.pack ((Q.drop 96).take 8) 2230 32 0 4 vQ04_104 = vQ04_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_96 : Dense.pack (Q.drop 96) 2230 32 0 4 0 = vQ04_96 :=
  Dense.suffix (start := 96) (count := 8) qQ04_104 pQ04_96

private noncomputable def vQ04_88 : Nat :=
  sevenBlock! Q 2230 32 0 4 88 8 vQ04_96

private theorem pQ04_88 :
    Dense.pack ((Q.drop 88).take 8) 2230 32 0 4 vQ04_96 = vQ04_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_88 : Dense.pack (Q.drop 88) 2230 32 0 4 0 = vQ04_88 :=
  Dense.suffix (start := 88) (count := 8) qQ04_96 pQ04_88

private noncomputable def vQ04_80 : Nat :=
  sevenBlock! Q 2230 32 0 4 80 8 vQ04_88

private theorem pQ04_80 :
    Dense.pack ((Q.drop 80).take 8) 2230 32 0 4 vQ04_88 = vQ04_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_80 : Dense.pack (Q.drop 80) 2230 32 0 4 0 = vQ04_80 :=
  Dense.suffix (start := 80) (count := 8) qQ04_88 pQ04_80

private noncomputable def vQ04_72 : Nat :=
  sevenBlock! Q 2230 32 0 4 72 8 vQ04_80

private theorem pQ04_72 :
    Dense.pack ((Q.drop 72).take 8) 2230 32 0 4 vQ04_80 = vQ04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_72 : Dense.pack (Q.drop 72) 2230 32 0 4 0 = vQ04_72 :=
  Dense.suffix (start := 72) (count := 8) qQ04_80 pQ04_72

private noncomputable def vQ04_64 : Nat :=
  sevenBlock! Q 2230 32 0 4 64 8 vQ04_72

private theorem pQ04_64 :
    Dense.pack ((Q.drop 64).take 8) 2230 32 0 4 vQ04_72 = vQ04_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_64 : Dense.pack (Q.drop 64) 2230 32 0 4 0 = vQ04_64 :=
  Dense.suffix (start := 64) (count := 8) qQ04_72 pQ04_64

private noncomputable def vQ04_56 : Nat :=
  sevenBlock! Q 2230 32 0 4 56 8 vQ04_64

private theorem pQ04_56 :
    Dense.pack ((Q.drop 56).take 8) 2230 32 0 4 vQ04_64 = vQ04_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_56 : Dense.pack (Q.drop 56) 2230 32 0 4 0 = vQ04_56 :=
  Dense.suffix (start := 56) (count := 8) qQ04_64 pQ04_56

private noncomputable def vQ04_48 : Nat :=
  sevenBlock! Q 2230 32 0 4 48 8 vQ04_56

private theorem pQ04_48 :
    Dense.pack ((Q.drop 48).take 8) 2230 32 0 4 vQ04_56 = vQ04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_48 : Dense.pack (Q.drop 48) 2230 32 0 4 0 = vQ04_48 :=
  Dense.suffix (start := 48) (count := 8) qQ04_56 pQ04_48

private noncomputable def vQ04_40 : Nat :=
  sevenBlock! Q 2230 32 0 4 40 8 vQ04_48

private theorem pQ04_40 :
    Dense.pack ((Q.drop 40).take 8) 2230 32 0 4 vQ04_48 = vQ04_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_40 : Dense.pack (Q.drop 40) 2230 32 0 4 0 = vQ04_40 :=
  Dense.suffix (start := 40) (count := 8) qQ04_48 pQ04_40

private noncomputable def vQ04_32 : Nat :=
  sevenBlock! Q 2230 32 0 4 32 8 vQ04_40

private theorem pQ04_32 :
    Dense.pack ((Q.drop 32).take 8) 2230 32 0 4 vQ04_40 = vQ04_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_32 : Dense.pack (Q.drop 32) 2230 32 0 4 0 = vQ04_32 :=
  Dense.suffix (start := 32) (count := 8) qQ04_40 pQ04_32

private noncomputable def vQ04_24 : Nat :=
  sevenBlock! Q 2230 32 0 4 24 8 vQ04_32

private theorem pQ04_24 :
    Dense.pack ((Q.drop 24).take 8) 2230 32 0 4 vQ04_32 = vQ04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_24 : Dense.pack (Q.drop 24) 2230 32 0 4 0 = vQ04_24 :=
  Dense.suffix (start := 24) (count := 8) qQ04_32 pQ04_24

private noncomputable def vQ04_16 : Nat :=
  sevenBlock! Q 2230 32 0 4 16 8 vQ04_24

private theorem pQ04_16 :
    Dense.pack ((Q.drop 16).take 8) 2230 32 0 4 vQ04_24 = vQ04_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_16 : Dense.pack (Q.drop 16) 2230 32 0 4 0 = vQ04_16 :=
  Dense.suffix (start := 16) (count := 8) qQ04_24 pQ04_16

private noncomputable def vQ04_8 : Nat :=
  sevenBlock! Q 2230 32 0 4 8 8 vQ04_16

private theorem pQ04_8 :
    Dense.pack ((Q.drop 8).take 8) 2230 32 0 4 vQ04_16 = vQ04_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_8 : Dense.pack (Q.drop 8) 2230 32 0 4 0 = vQ04_8 :=
  Dense.suffix (start := 8) (count := 8) qQ04_16 pQ04_8

private theorem pQ04_0 :
    Dense.pack (Q.take 8) 2230 32 0 4 vQ04_8 = result04 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_0 : Dense.pack Q 2230 32 0 4 0 = result04 :=
  Dense.first (count := 8) qQ04_8 pQ04_0

private theorem check04 : Dense.widePack P 2230 32 0 4 0 = Dense.widePack Q 2230 32 0 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP04_0,qQ04_0]

private noncomputable def vP05_132 : Nat :=
  sevenBlock! P 2230 18 0 5 132 1 0

private theorem qP05_132 : Dense.pack (P.drop 132) 2230 18 0 5 0 = vP05_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP05_120 : Nat :=
  sevenBlock! P 2230 18 0 5 120 12 vP05_132

private theorem pP05_120 :
    Dense.pack ((P.drop 120).take 12) 2230 18 0 5 vP05_132 = vP05_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_120 : Dense.pack (P.drop 120) 2230 18 0 5 0 = vP05_120 :=
  Dense.suffix (start := 120) (count := 12) qP05_132 pP05_120

private noncomputable def vP05_108 : Nat :=
  sevenBlock! P 2230 18 0 5 108 12 vP05_120

private theorem pP05_108 :
    Dense.pack ((P.drop 108).take 12) 2230 18 0 5 vP05_120 = vP05_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_108 : Dense.pack (P.drop 108) 2230 18 0 5 0 = vP05_108 :=
  Dense.suffix (start := 108) (count := 12) qP05_120 pP05_108

private noncomputable def vP05_96 : Nat :=
  sevenBlock! P 2230 18 0 5 96 12 vP05_108

private theorem pP05_96 :
    Dense.pack ((P.drop 96).take 12) 2230 18 0 5 vP05_108 = vP05_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_96 : Dense.pack (P.drop 96) 2230 18 0 5 0 = vP05_96 :=
  Dense.suffix (start := 96) (count := 12) qP05_108 pP05_96

private noncomputable def vP05_84 : Nat :=
  sevenBlock! P 2230 18 0 5 84 12 vP05_96

private theorem pP05_84 :
    Dense.pack ((P.drop 84).take 12) 2230 18 0 5 vP05_96 = vP05_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_84 : Dense.pack (P.drop 84) 2230 18 0 5 0 = vP05_84 :=
  Dense.suffix (start := 84) (count := 12) qP05_96 pP05_84

private noncomputable def vP05_72 : Nat :=
  sevenBlock! P 2230 18 0 5 72 12 vP05_84

private theorem pP05_72 :
    Dense.pack ((P.drop 72).take 12) 2230 18 0 5 vP05_84 = vP05_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_72 : Dense.pack (P.drop 72) 2230 18 0 5 0 = vP05_72 :=
  Dense.suffix (start := 72) (count := 12) qP05_84 pP05_72

private noncomputable def vP05_60 : Nat :=
  sevenBlock! P 2230 18 0 5 60 12 vP05_72

private theorem pP05_60 :
    Dense.pack ((P.drop 60).take 12) 2230 18 0 5 vP05_72 = vP05_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_60 : Dense.pack (P.drop 60) 2230 18 0 5 0 = vP05_60 :=
  Dense.suffix (start := 60) (count := 12) qP05_72 pP05_60

private noncomputable def vP05_48 : Nat :=
  sevenBlock! P 2230 18 0 5 48 12 vP05_60

private theorem pP05_48 :
    Dense.pack ((P.drop 48).take 12) 2230 18 0 5 vP05_60 = vP05_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_48 : Dense.pack (P.drop 48) 2230 18 0 5 0 = vP05_48 :=
  Dense.suffix (start := 48) (count := 12) qP05_60 pP05_48

private noncomputable def vP05_36 : Nat :=
  sevenBlock! P 2230 18 0 5 36 12 vP05_48

private theorem pP05_36 :
    Dense.pack ((P.drop 36).take 12) 2230 18 0 5 vP05_48 = vP05_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_36 : Dense.pack (P.drop 36) 2230 18 0 5 0 = vP05_36 :=
  Dense.suffix (start := 36) (count := 12) qP05_48 pP05_36

private noncomputable def vP05_24 : Nat :=
  sevenBlock! P 2230 18 0 5 24 12 vP05_36

private theorem pP05_24 :
    Dense.pack ((P.drop 24).take 12) 2230 18 0 5 vP05_36 = vP05_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_24 : Dense.pack (P.drop 24) 2230 18 0 5 0 = vP05_24 :=
  Dense.suffix (start := 24) (count := 12) qP05_36 pP05_24

private noncomputable def vP05_12 : Nat :=
  sevenBlock! P 2230 18 0 5 12 12 vP05_24

private theorem pP05_12 :
    Dense.pack ((P.drop 12).take 12) 2230 18 0 5 vP05_24 = vP05_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_12 : Dense.pack (P.drop 12) 2230 18 0 5 0 = vP05_12 :=
  Dense.suffix (start := 12) (count := 12) qP05_24 pP05_12

private noncomputable def result05 : Nat :=
  sevenBlock! P 2230 18 0 5 0 12 vP05_12

private theorem pP05_0 :
    Dense.pack (P.take 12) 2230 18 0 5 vP05_12 = result05 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_0 : Dense.pack P 2230 18 0 5 0 = result05 :=
  Dense.first (count := 12) qP05_12 pP05_0

private noncomputable def vQ05_132 : Nat :=
  sevenBlock! Q 2230 18 0 5 132 1 0

private theorem qQ05_132 : Dense.pack (Q.drop 132) 2230 18 0 5 0 = vQ05_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ05_120 : Nat :=
  sevenBlock! Q 2230 18 0 5 120 12 vQ05_132

private theorem pQ05_120 :
    Dense.pack ((Q.drop 120).take 12) 2230 18 0 5 vQ05_132 = vQ05_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_120 : Dense.pack (Q.drop 120) 2230 18 0 5 0 = vQ05_120 :=
  Dense.suffix (start := 120) (count := 12) qQ05_132 pQ05_120

private noncomputable def vQ05_108 : Nat :=
  sevenBlock! Q 2230 18 0 5 108 12 vQ05_120

private theorem pQ05_108 :
    Dense.pack ((Q.drop 108).take 12) 2230 18 0 5 vQ05_120 = vQ05_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_108 : Dense.pack (Q.drop 108) 2230 18 0 5 0 = vQ05_108 :=
  Dense.suffix (start := 108) (count := 12) qQ05_120 pQ05_108

private noncomputable def vQ05_96 : Nat :=
  sevenBlock! Q 2230 18 0 5 96 12 vQ05_108

private theorem pQ05_96 :
    Dense.pack ((Q.drop 96).take 12) 2230 18 0 5 vQ05_108 = vQ05_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_96 : Dense.pack (Q.drop 96) 2230 18 0 5 0 = vQ05_96 :=
  Dense.suffix (start := 96) (count := 12) qQ05_108 pQ05_96

private noncomputable def vQ05_84 : Nat :=
  sevenBlock! Q 2230 18 0 5 84 12 vQ05_96

private theorem pQ05_84 :
    Dense.pack ((Q.drop 84).take 12) 2230 18 0 5 vQ05_96 = vQ05_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_84 : Dense.pack (Q.drop 84) 2230 18 0 5 0 = vQ05_84 :=
  Dense.suffix (start := 84) (count := 12) qQ05_96 pQ05_84

private noncomputable def vQ05_72 : Nat :=
  sevenBlock! Q 2230 18 0 5 72 12 vQ05_84

private theorem pQ05_72 :
    Dense.pack ((Q.drop 72).take 12) 2230 18 0 5 vQ05_84 = vQ05_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_72 : Dense.pack (Q.drop 72) 2230 18 0 5 0 = vQ05_72 :=
  Dense.suffix (start := 72) (count := 12) qQ05_84 pQ05_72

private noncomputable def vQ05_60 : Nat :=
  sevenBlock! Q 2230 18 0 5 60 12 vQ05_72

private theorem pQ05_60 :
    Dense.pack ((Q.drop 60).take 12) 2230 18 0 5 vQ05_72 = vQ05_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_60 : Dense.pack (Q.drop 60) 2230 18 0 5 0 = vQ05_60 :=
  Dense.suffix (start := 60) (count := 12) qQ05_72 pQ05_60

private noncomputable def vQ05_48 : Nat :=
  sevenBlock! Q 2230 18 0 5 48 12 vQ05_60

private theorem pQ05_48 :
    Dense.pack ((Q.drop 48).take 12) 2230 18 0 5 vQ05_60 = vQ05_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_48 : Dense.pack (Q.drop 48) 2230 18 0 5 0 = vQ05_48 :=
  Dense.suffix (start := 48) (count := 12) qQ05_60 pQ05_48

private noncomputable def vQ05_36 : Nat :=
  sevenBlock! Q 2230 18 0 5 36 12 vQ05_48

private theorem pQ05_36 :
    Dense.pack ((Q.drop 36).take 12) 2230 18 0 5 vQ05_48 = vQ05_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_36 : Dense.pack (Q.drop 36) 2230 18 0 5 0 = vQ05_36 :=
  Dense.suffix (start := 36) (count := 12) qQ05_48 pQ05_36

private noncomputable def vQ05_24 : Nat :=
  sevenBlock! Q 2230 18 0 5 24 12 vQ05_36

private theorem pQ05_24 :
    Dense.pack ((Q.drop 24).take 12) 2230 18 0 5 vQ05_36 = vQ05_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_24 : Dense.pack (Q.drop 24) 2230 18 0 5 0 = vQ05_24 :=
  Dense.suffix (start := 24) (count := 12) qQ05_36 pQ05_24

private noncomputable def vQ05_12 : Nat :=
  sevenBlock! Q 2230 18 0 5 12 12 vQ05_24

private theorem pQ05_12 :
    Dense.pack ((Q.drop 12).take 12) 2230 18 0 5 vQ05_24 = vQ05_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_12 : Dense.pack (Q.drop 12) 2230 18 0 5 0 = vQ05_12 :=
  Dense.suffix (start := 12) (count := 12) qQ05_24 pQ05_12

private theorem pQ05_0 :
    Dense.pack (Q.take 12) 2230 18 0 5 vQ05_12 = result05 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_0 : Dense.pack Q 2230 18 0 5 0 = result05 :=
  Dense.first (count := 12) qQ05_12 pQ05_0

private theorem check05 : Dense.widePack P 2230 18 0 5 0 = Dense.widePack Q 2230 18 0 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP05_0,qQ05_0]

theorem rowB0 : Signed.testRow P Q 2230 m axis 0 = true := by
  simp only [Signed.testRow, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro t ht
  have h : t < 8 := ht
  interval_cases t
  · exact Or.inr check00
  · exact Or.inr check01
  · exact Or.inr check02
  · exact Or.inr check03
  · exact Or.inr check04
  · exact Or.inr check05
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)

end Erdos699.Peaks.Eight.Six2061.P132
