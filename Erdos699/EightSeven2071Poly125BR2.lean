module

public import Erdos699.EightSeven2071Poly125BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 2 for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Seven2071.P125
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP20_120 : Nat :=
  sevenBlock! P 2116 15 2 0 120 6 0

private theorem qP20_120 : Dense.pack (P.drop 120) 2116 15 2 0 0 = vP20_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP20_108 : Nat :=
  sevenBlock! P 2116 15 2 0 108 12 vP20_120

private theorem pP20_108 :
    Dense.pack ((P.drop 108).take 12) 2116 15 2 0 vP20_120 = vP20_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_108 : Dense.pack (P.drop 108) 2116 15 2 0 0 = vP20_108 :=
  Dense.suffix (start := 108) (count := 12) qP20_120 pP20_108

private noncomputable def vP20_96 : Nat :=
  sevenBlock! P 2116 15 2 0 96 12 vP20_108

private theorem pP20_96 :
    Dense.pack ((P.drop 96).take 12) 2116 15 2 0 vP20_108 = vP20_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_96 : Dense.pack (P.drop 96) 2116 15 2 0 0 = vP20_96 :=
  Dense.suffix (start := 96) (count := 12) qP20_108 pP20_96

private noncomputable def vP20_84 : Nat :=
  sevenBlock! P 2116 15 2 0 84 12 vP20_96

private theorem pP20_84 :
    Dense.pack ((P.drop 84).take 12) 2116 15 2 0 vP20_96 = vP20_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_84 : Dense.pack (P.drop 84) 2116 15 2 0 0 = vP20_84 :=
  Dense.suffix (start := 84) (count := 12) qP20_96 pP20_84

private noncomputable def vP20_72 : Nat :=
  sevenBlock! P 2116 15 2 0 72 12 vP20_84

private theorem pP20_72 :
    Dense.pack ((P.drop 72).take 12) 2116 15 2 0 vP20_84 = vP20_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_72 : Dense.pack (P.drop 72) 2116 15 2 0 0 = vP20_72 :=
  Dense.suffix (start := 72) (count := 12) qP20_84 pP20_72

private noncomputable def vP20_60 : Nat :=
  sevenBlock! P 2116 15 2 0 60 12 vP20_72

private theorem pP20_60 :
    Dense.pack ((P.drop 60).take 12) 2116 15 2 0 vP20_72 = vP20_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_60 : Dense.pack (P.drop 60) 2116 15 2 0 0 = vP20_60 :=
  Dense.suffix (start := 60) (count := 12) qP20_72 pP20_60

private noncomputable def vP20_48 : Nat :=
  sevenBlock! P 2116 15 2 0 48 12 vP20_60

private theorem pP20_48 :
    Dense.pack ((P.drop 48).take 12) 2116 15 2 0 vP20_60 = vP20_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_48 : Dense.pack (P.drop 48) 2116 15 2 0 0 = vP20_48 :=
  Dense.suffix (start := 48) (count := 12) qP20_60 pP20_48

private noncomputable def vP20_36 : Nat :=
  sevenBlock! P 2116 15 2 0 36 12 vP20_48

private theorem pP20_36 :
    Dense.pack ((P.drop 36).take 12) 2116 15 2 0 vP20_48 = vP20_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_36 : Dense.pack (P.drop 36) 2116 15 2 0 0 = vP20_36 :=
  Dense.suffix (start := 36) (count := 12) qP20_48 pP20_36

private noncomputable def vP20_24 : Nat :=
  sevenBlock! P 2116 15 2 0 24 12 vP20_36

private theorem pP20_24 :
    Dense.pack ((P.drop 24).take 12) 2116 15 2 0 vP20_36 = vP20_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_24 : Dense.pack (P.drop 24) 2116 15 2 0 0 = vP20_24 :=
  Dense.suffix (start := 24) (count := 12) qP20_36 pP20_24

private noncomputable def vP20_12 : Nat :=
  sevenBlock! P 2116 15 2 0 12 12 vP20_24

private theorem pP20_12 :
    Dense.pack ((P.drop 12).take 12) 2116 15 2 0 vP20_24 = vP20_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_12 : Dense.pack (P.drop 12) 2116 15 2 0 0 = vP20_12 :=
  Dense.suffix (start := 12) (count := 12) qP20_24 pP20_12

private noncomputable def result20 : Nat :=
  sevenBlock! P 2116 15 2 0 0 12 vP20_12

private theorem pP20_0 :
    Dense.pack (P.take 12) 2116 15 2 0 vP20_12 = result20 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP20_0 : Dense.pack P 2116 15 2 0 0 = result20 :=
  Dense.first (count := 12) qP20_12 pP20_0

private noncomputable def vQ20_120 : Nat :=
  sevenBlock! Q 2116 15 2 0 120 6 0

private theorem qQ20_120 : Dense.pack (Q.drop 120) 2116 15 2 0 0 = vQ20_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ20_108 : Nat :=
  sevenBlock! Q 2116 15 2 0 108 12 vQ20_120

private theorem pQ20_108 :
    Dense.pack ((Q.drop 108).take 12) 2116 15 2 0 vQ20_120 = vQ20_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_108 : Dense.pack (Q.drop 108) 2116 15 2 0 0 = vQ20_108 :=
  Dense.suffix (start := 108) (count := 12) qQ20_120 pQ20_108

private noncomputable def vQ20_96 : Nat :=
  sevenBlock! Q 2116 15 2 0 96 12 vQ20_108

private theorem pQ20_96 :
    Dense.pack ((Q.drop 96).take 12) 2116 15 2 0 vQ20_108 = vQ20_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_96 : Dense.pack (Q.drop 96) 2116 15 2 0 0 = vQ20_96 :=
  Dense.suffix (start := 96) (count := 12) qQ20_108 pQ20_96

private noncomputable def vQ20_84 : Nat :=
  sevenBlock! Q 2116 15 2 0 84 12 vQ20_96

private theorem pQ20_84 :
    Dense.pack ((Q.drop 84).take 12) 2116 15 2 0 vQ20_96 = vQ20_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_84 : Dense.pack (Q.drop 84) 2116 15 2 0 0 = vQ20_84 :=
  Dense.suffix (start := 84) (count := 12) qQ20_96 pQ20_84

private noncomputable def vQ20_72 : Nat :=
  sevenBlock! Q 2116 15 2 0 72 12 vQ20_84

private theorem pQ20_72 :
    Dense.pack ((Q.drop 72).take 12) 2116 15 2 0 vQ20_84 = vQ20_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_72 : Dense.pack (Q.drop 72) 2116 15 2 0 0 = vQ20_72 :=
  Dense.suffix (start := 72) (count := 12) qQ20_84 pQ20_72

private noncomputable def vQ20_60 : Nat :=
  sevenBlock! Q 2116 15 2 0 60 12 vQ20_72

private theorem pQ20_60 :
    Dense.pack ((Q.drop 60).take 12) 2116 15 2 0 vQ20_72 = vQ20_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_60 : Dense.pack (Q.drop 60) 2116 15 2 0 0 = vQ20_60 :=
  Dense.suffix (start := 60) (count := 12) qQ20_72 pQ20_60

private noncomputable def vQ20_48 : Nat :=
  sevenBlock! Q 2116 15 2 0 48 12 vQ20_60

private theorem pQ20_48 :
    Dense.pack ((Q.drop 48).take 12) 2116 15 2 0 vQ20_60 = vQ20_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_48 : Dense.pack (Q.drop 48) 2116 15 2 0 0 = vQ20_48 :=
  Dense.suffix (start := 48) (count := 12) qQ20_60 pQ20_48

private noncomputable def vQ20_36 : Nat :=
  sevenBlock! Q 2116 15 2 0 36 12 vQ20_48

private theorem pQ20_36 :
    Dense.pack ((Q.drop 36).take 12) 2116 15 2 0 vQ20_48 = vQ20_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_36 : Dense.pack (Q.drop 36) 2116 15 2 0 0 = vQ20_36 :=
  Dense.suffix (start := 36) (count := 12) qQ20_48 pQ20_36

private noncomputable def vQ20_24 : Nat :=
  sevenBlock! Q 2116 15 2 0 24 12 vQ20_36

private theorem pQ20_24 :
    Dense.pack ((Q.drop 24).take 12) 2116 15 2 0 vQ20_36 = vQ20_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_24 : Dense.pack (Q.drop 24) 2116 15 2 0 0 = vQ20_24 :=
  Dense.suffix (start := 24) (count := 12) qQ20_36 pQ20_24

private noncomputable def vQ20_12 : Nat :=
  sevenBlock! Q 2116 15 2 0 12 12 vQ20_24

private theorem pQ20_12 :
    Dense.pack ((Q.drop 12).take 12) 2116 15 2 0 vQ20_24 = vQ20_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_12 : Dense.pack (Q.drop 12) 2116 15 2 0 0 = vQ20_12 :=
  Dense.suffix (start := 12) (count := 12) qQ20_24 pQ20_12

private theorem pQ20_0 :
    Dense.pack (Q.take 12) 2116 15 2 0 vQ20_12 = result20 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ20_0 : Dense.pack Q 2116 15 2 0 0 = result20 :=
  Dense.first (count := 12) qQ20_12 pQ20_0

private theorem check20 : Dense.widePack P 2116 15 2 0 0 = Dense.widePack Q 2116 15 2 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP20_0,qQ20_0]

private noncomputable def vP21_120 : Nat :=
  sevenBlock! P 2116 30 2 1 120 6 0

private theorem qP21_120 : Dense.pack (P.drop 120) 2116 30 2 1 0 = vP21_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP21_112 : Nat :=
  sevenBlock! P 2116 30 2 1 112 8 vP21_120

private theorem pP21_112 :
    Dense.pack ((P.drop 112).take 8) 2116 30 2 1 vP21_120 = vP21_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_112 : Dense.pack (P.drop 112) 2116 30 2 1 0 = vP21_112 :=
  Dense.suffix (start := 112) (count := 8) qP21_120 pP21_112

private noncomputable def vP21_104 : Nat :=
  sevenBlock! P 2116 30 2 1 104 8 vP21_112

private theorem pP21_104 :
    Dense.pack ((P.drop 104).take 8) 2116 30 2 1 vP21_112 = vP21_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_104 : Dense.pack (P.drop 104) 2116 30 2 1 0 = vP21_104 :=
  Dense.suffix (start := 104) (count := 8) qP21_112 pP21_104

private noncomputable def vP21_96 : Nat :=
  sevenBlock! P 2116 30 2 1 96 8 vP21_104

private theorem pP21_96 :
    Dense.pack ((P.drop 96).take 8) 2116 30 2 1 vP21_104 = vP21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_96 : Dense.pack (P.drop 96) 2116 30 2 1 0 = vP21_96 :=
  Dense.suffix (start := 96) (count := 8) qP21_104 pP21_96

private noncomputable def vP21_88 : Nat :=
  sevenBlock! P 2116 30 2 1 88 8 vP21_96

private theorem pP21_88 :
    Dense.pack ((P.drop 88).take 8) 2116 30 2 1 vP21_96 = vP21_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_88 : Dense.pack (P.drop 88) 2116 30 2 1 0 = vP21_88 :=
  Dense.suffix (start := 88) (count := 8) qP21_96 pP21_88

private noncomputable def vP21_80 : Nat :=
  sevenBlock! P 2116 30 2 1 80 8 vP21_88

private theorem pP21_80 :
    Dense.pack ((P.drop 80).take 8) 2116 30 2 1 vP21_88 = vP21_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_80 : Dense.pack (P.drop 80) 2116 30 2 1 0 = vP21_80 :=
  Dense.suffix (start := 80) (count := 8) qP21_88 pP21_80

private noncomputable def vP21_72 : Nat :=
  sevenBlock! P 2116 30 2 1 72 8 vP21_80

private theorem pP21_72 :
    Dense.pack ((P.drop 72).take 8) 2116 30 2 1 vP21_80 = vP21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_72 : Dense.pack (P.drop 72) 2116 30 2 1 0 = vP21_72 :=
  Dense.suffix (start := 72) (count := 8) qP21_80 pP21_72

private noncomputable def vP21_64 : Nat :=
  sevenBlock! P 2116 30 2 1 64 8 vP21_72

private theorem pP21_64 :
    Dense.pack ((P.drop 64).take 8) 2116 30 2 1 vP21_72 = vP21_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_64 : Dense.pack (P.drop 64) 2116 30 2 1 0 = vP21_64 :=
  Dense.suffix (start := 64) (count := 8) qP21_72 pP21_64

private noncomputable def vP21_56 : Nat :=
  sevenBlock! P 2116 30 2 1 56 8 vP21_64

private theorem pP21_56 :
    Dense.pack ((P.drop 56).take 8) 2116 30 2 1 vP21_64 = vP21_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_56 : Dense.pack (P.drop 56) 2116 30 2 1 0 = vP21_56 :=
  Dense.suffix (start := 56) (count := 8) qP21_64 pP21_56

private noncomputable def vP21_48 : Nat :=
  sevenBlock! P 2116 30 2 1 48 8 vP21_56

private theorem pP21_48 :
    Dense.pack ((P.drop 48).take 8) 2116 30 2 1 vP21_56 = vP21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_48 : Dense.pack (P.drop 48) 2116 30 2 1 0 = vP21_48 :=
  Dense.suffix (start := 48) (count := 8) qP21_56 pP21_48

private noncomputable def vP21_40 : Nat :=
  sevenBlock! P 2116 30 2 1 40 8 vP21_48

private theorem pP21_40 :
    Dense.pack ((P.drop 40).take 8) 2116 30 2 1 vP21_48 = vP21_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_40 : Dense.pack (P.drop 40) 2116 30 2 1 0 = vP21_40 :=
  Dense.suffix (start := 40) (count := 8) qP21_48 pP21_40

private noncomputable def vP21_32 : Nat :=
  sevenBlock! P 2116 30 2 1 32 8 vP21_40

private theorem pP21_32 :
    Dense.pack ((P.drop 32).take 8) 2116 30 2 1 vP21_40 = vP21_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_32 : Dense.pack (P.drop 32) 2116 30 2 1 0 = vP21_32 :=
  Dense.suffix (start := 32) (count := 8) qP21_40 pP21_32

private noncomputable def vP21_24 : Nat :=
  sevenBlock! P 2116 30 2 1 24 8 vP21_32

private theorem pP21_24 :
    Dense.pack ((P.drop 24).take 8) 2116 30 2 1 vP21_32 = vP21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_24 : Dense.pack (P.drop 24) 2116 30 2 1 0 = vP21_24 :=
  Dense.suffix (start := 24) (count := 8) qP21_32 pP21_24

private noncomputable def vP21_16 : Nat :=
  sevenBlock! P 2116 30 2 1 16 8 vP21_24

private theorem pP21_16 :
    Dense.pack ((P.drop 16).take 8) 2116 30 2 1 vP21_24 = vP21_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_16 : Dense.pack (P.drop 16) 2116 30 2 1 0 = vP21_16 :=
  Dense.suffix (start := 16) (count := 8) qP21_24 pP21_16

private noncomputable def vP21_8 : Nat :=
  sevenBlock! P 2116 30 2 1 8 8 vP21_16

private theorem pP21_8 :
    Dense.pack ((P.drop 8).take 8) 2116 30 2 1 vP21_16 = vP21_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_8 : Dense.pack (P.drop 8) 2116 30 2 1 0 = vP21_8 :=
  Dense.suffix (start := 8) (count := 8) qP21_16 pP21_8

private noncomputable def result21 : Nat :=
  sevenBlock! P 2116 30 2 1 0 8 vP21_8

private theorem pP21_0 :
    Dense.pack (P.take 8) 2116 30 2 1 vP21_8 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP21_0 : Dense.pack P 2116 30 2 1 0 = result21 :=
  Dense.first (count := 8) qP21_8 pP21_0

private noncomputable def vQ21_120 : Nat :=
  sevenBlock! Q 2116 30 2 1 120 6 0

private theorem qQ21_120 : Dense.pack (Q.drop 120) 2116 30 2 1 0 = vQ21_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ21_112 : Nat :=
  sevenBlock! Q 2116 30 2 1 112 8 vQ21_120

private theorem pQ21_112 :
    Dense.pack ((Q.drop 112).take 8) 2116 30 2 1 vQ21_120 = vQ21_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_112 : Dense.pack (Q.drop 112) 2116 30 2 1 0 = vQ21_112 :=
  Dense.suffix (start := 112) (count := 8) qQ21_120 pQ21_112

private noncomputable def vQ21_104 : Nat :=
  sevenBlock! Q 2116 30 2 1 104 8 vQ21_112

private theorem pQ21_104 :
    Dense.pack ((Q.drop 104).take 8) 2116 30 2 1 vQ21_112 = vQ21_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_104 : Dense.pack (Q.drop 104) 2116 30 2 1 0 = vQ21_104 :=
  Dense.suffix (start := 104) (count := 8) qQ21_112 pQ21_104

private noncomputable def vQ21_96 : Nat :=
  sevenBlock! Q 2116 30 2 1 96 8 vQ21_104

private theorem pQ21_96 :
    Dense.pack ((Q.drop 96).take 8) 2116 30 2 1 vQ21_104 = vQ21_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_96 : Dense.pack (Q.drop 96) 2116 30 2 1 0 = vQ21_96 :=
  Dense.suffix (start := 96) (count := 8) qQ21_104 pQ21_96

private noncomputable def vQ21_88 : Nat :=
  sevenBlock! Q 2116 30 2 1 88 8 vQ21_96

private theorem pQ21_88 :
    Dense.pack ((Q.drop 88).take 8) 2116 30 2 1 vQ21_96 = vQ21_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_88 : Dense.pack (Q.drop 88) 2116 30 2 1 0 = vQ21_88 :=
  Dense.suffix (start := 88) (count := 8) qQ21_96 pQ21_88

private noncomputable def vQ21_80 : Nat :=
  sevenBlock! Q 2116 30 2 1 80 8 vQ21_88

private theorem pQ21_80 :
    Dense.pack ((Q.drop 80).take 8) 2116 30 2 1 vQ21_88 = vQ21_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_80 : Dense.pack (Q.drop 80) 2116 30 2 1 0 = vQ21_80 :=
  Dense.suffix (start := 80) (count := 8) qQ21_88 pQ21_80

private noncomputable def vQ21_72 : Nat :=
  sevenBlock! Q 2116 30 2 1 72 8 vQ21_80

private theorem pQ21_72 :
    Dense.pack ((Q.drop 72).take 8) 2116 30 2 1 vQ21_80 = vQ21_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_72 : Dense.pack (Q.drop 72) 2116 30 2 1 0 = vQ21_72 :=
  Dense.suffix (start := 72) (count := 8) qQ21_80 pQ21_72

private noncomputable def vQ21_64 : Nat :=
  sevenBlock! Q 2116 30 2 1 64 8 vQ21_72

private theorem pQ21_64 :
    Dense.pack ((Q.drop 64).take 8) 2116 30 2 1 vQ21_72 = vQ21_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_64 : Dense.pack (Q.drop 64) 2116 30 2 1 0 = vQ21_64 :=
  Dense.suffix (start := 64) (count := 8) qQ21_72 pQ21_64

private noncomputable def vQ21_56 : Nat :=
  sevenBlock! Q 2116 30 2 1 56 8 vQ21_64

private theorem pQ21_56 :
    Dense.pack ((Q.drop 56).take 8) 2116 30 2 1 vQ21_64 = vQ21_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_56 : Dense.pack (Q.drop 56) 2116 30 2 1 0 = vQ21_56 :=
  Dense.suffix (start := 56) (count := 8) qQ21_64 pQ21_56

private noncomputable def vQ21_48 : Nat :=
  sevenBlock! Q 2116 30 2 1 48 8 vQ21_56

private theorem pQ21_48 :
    Dense.pack ((Q.drop 48).take 8) 2116 30 2 1 vQ21_56 = vQ21_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_48 : Dense.pack (Q.drop 48) 2116 30 2 1 0 = vQ21_48 :=
  Dense.suffix (start := 48) (count := 8) qQ21_56 pQ21_48

private noncomputable def vQ21_40 : Nat :=
  sevenBlock! Q 2116 30 2 1 40 8 vQ21_48

private theorem pQ21_40 :
    Dense.pack ((Q.drop 40).take 8) 2116 30 2 1 vQ21_48 = vQ21_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_40 : Dense.pack (Q.drop 40) 2116 30 2 1 0 = vQ21_40 :=
  Dense.suffix (start := 40) (count := 8) qQ21_48 pQ21_40

private noncomputable def vQ21_32 : Nat :=
  sevenBlock! Q 2116 30 2 1 32 8 vQ21_40

private theorem pQ21_32 :
    Dense.pack ((Q.drop 32).take 8) 2116 30 2 1 vQ21_40 = vQ21_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_32 : Dense.pack (Q.drop 32) 2116 30 2 1 0 = vQ21_32 :=
  Dense.suffix (start := 32) (count := 8) qQ21_40 pQ21_32

private noncomputable def vQ21_24 : Nat :=
  sevenBlock! Q 2116 30 2 1 24 8 vQ21_32

private theorem pQ21_24 :
    Dense.pack ((Q.drop 24).take 8) 2116 30 2 1 vQ21_32 = vQ21_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_24 : Dense.pack (Q.drop 24) 2116 30 2 1 0 = vQ21_24 :=
  Dense.suffix (start := 24) (count := 8) qQ21_32 pQ21_24

private noncomputable def vQ21_16 : Nat :=
  sevenBlock! Q 2116 30 2 1 16 8 vQ21_24

private theorem pQ21_16 :
    Dense.pack ((Q.drop 16).take 8) 2116 30 2 1 vQ21_24 = vQ21_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_16 : Dense.pack (Q.drop 16) 2116 30 2 1 0 = vQ21_16 :=
  Dense.suffix (start := 16) (count := 8) qQ21_24 pQ21_16

private noncomputable def vQ21_8 : Nat :=
  sevenBlock! Q 2116 30 2 1 8 8 vQ21_16

private theorem pQ21_8 :
    Dense.pack ((Q.drop 8).take 8) 2116 30 2 1 vQ21_16 = vQ21_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_8 : Dense.pack (Q.drop 8) 2116 30 2 1 0 = vQ21_8 :=
  Dense.suffix (start := 8) (count := 8) qQ21_16 pQ21_8

private theorem pQ21_0 :
    Dense.pack (Q.take 8) 2116 30 2 1 vQ21_8 = result21 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ21_0 : Dense.pack Q 2116 30 2 1 0 = result21 :=
  Dense.first (count := 8) qQ21_8 pQ21_0

private theorem check21 : Dense.widePack P 2116 30 2 1 0 = Dense.widePack Q 2116 30 2 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP21_0,qQ21_0]

private noncomputable def vP22_120 : Nat :=
  sevenBlock! P 2116 20 2 2 120 6 0

private theorem qP22_120 : Dense.pack (P.drop 120) 2116 20 2 2 0 = vP22_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP22_108 : Nat :=
  sevenBlock! P 2116 20 2 2 108 12 vP22_120

private theorem pP22_108 :
    Dense.pack ((P.drop 108).take 12) 2116 20 2 2 vP22_120 = vP22_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_108 : Dense.pack (P.drop 108) 2116 20 2 2 0 = vP22_108 :=
  Dense.suffix (start := 108) (count := 12) qP22_120 pP22_108

private noncomputable def vP22_96 : Nat :=
  sevenBlock! P 2116 20 2 2 96 12 vP22_108

private theorem pP22_96 :
    Dense.pack ((P.drop 96).take 12) 2116 20 2 2 vP22_108 = vP22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_96 : Dense.pack (P.drop 96) 2116 20 2 2 0 = vP22_96 :=
  Dense.suffix (start := 96) (count := 12) qP22_108 pP22_96

private noncomputable def vP22_84 : Nat :=
  sevenBlock! P 2116 20 2 2 84 12 vP22_96

private theorem pP22_84 :
    Dense.pack ((P.drop 84).take 12) 2116 20 2 2 vP22_96 = vP22_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_84 : Dense.pack (P.drop 84) 2116 20 2 2 0 = vP22_84 :=
  Dense.suffix (start := 84) (count := 12) qP22_96 pP22_84

private noncomputable def vP22_72 : Nat :=
  sevenBlock! P 2116 20 2 2 72 12 vP22_84

private theorem pP22_72 :
    Dense.pack ((P.drop 72).take 12) 2116 20 2 2 vP22_84 = vP22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_72 : Dense.pack (P.drop 72) 2116 20 2 2 0 = vP22_72 :=
  Dense.suffix (start := 72) (count := 12) qP22_84 pP22_72

private noncomputable def vP22_60 : Nat :=
  sevenBlock! P 2116 20 2 2 60 12 vP22_72

private theorem pP22_60 :
    Dense.pack ((P.drop 60).take 12) 2116 20 2 2 vP22_72 = vP22_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_60 : Dense.pack (P.drop 60) 2116 20 2 2 0 = vP22_60 :=
  Dense.suffix (start := 60) (count := 12) qP22_72 pP22_60

private noncomputable def vP22_48 : Nat :=
  sevenBlock! P 2116 20 2 2 48 12 vP22_60

private theorem pP22_48 :
    Dense.pack ((P.drop 48).take 12) 2116 20 2 2 vP22_60 = vP22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_48 : Dense.pack (P.drop 48) 2116 20 2 2 0 = vP22_48 :=
  Dense.suffix (start := 48) (count := 12) qP22_60 pP22_48

private noncomputable def vP22_36 : Nat :=
  sevenBlock! P 2116 20 2 2 36 12 vP22_48

private theorem pP22_36 :
    Dense.pack ((P.drop 36).take 12) 2116 20 2 2 vP22_48 = vP22_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_36 : Dense.pack (P.drop 36) 2116 20 2 2 0 = vP22_36 :=
  Dense.suffix (start := 36) (count := 12) qP22_48 pP22_36

private noncomputable def vP22_24 : Nat :=
  sevenBlock! P 2116 20 2 2 24 12 vP22_36

private theorem pP22_24 :
    Dense.pack ((P.drop 24).take 12) 2116 20 2 2 vP22_36 = vP22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_24 : Dense.pack (P.drop 24) 2116 20 2 2 0 = vP22_24 :=
  Dense.suffix (start := 24) (count := 12) qP22_36 pP22_24

private noncomputable def vP22_12 : Nat :=
  sevenBlock! P 2116 20 2 2 12 12 vP22_24

private theorem pP22_12 :
    Dense.pack ((P.drop 12).take 12) 2116 20 2 2 vP22_24 = vP22_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_12 : Dense.pack (P.drop 12) 2116 20 2 2 0 = vP22_12 :=
  Dense.suffix (start := 12) (count := 12) qP22_24 pP22_12

private noncomputable def result22 : Nat :=
  sevenBlock! P 2116 20 2 2 0 12 vP22_12

private theorem pP22_0 :
    Dense.pack (P.take 12) 2116 20 2 2 vP22_12 = result22 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP22_0 : Dense.pack P 2116 20 2 2 0 = result22 :=
  Dense.first (count := 12) qP22_12 pP22_0

private noncomputable def vQ22_120 : Nat :=
  sevenBlock! Q 2116 20 2 2 120 6 0

private theorem qQ22_120 : Dense.pack (Q.drop 120) 2116 20 2 2 0 = vQ22_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ22_108 : Nat :=
  sevenBlock! Q 2116 20 2 2 108 12 vQ22_120

private theorem pQ22_108 :
    Dense.pack ((Q.drop 108).take 12) 2116 20 2 2 vQ22_120 = vQ22_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_108 : Dense.pack (Q.drop 108) 2116 20 2 2 0 = vQ22_108 :=
  Dense.suffix (start := 108) (count := 12) qQ22_120 pQ22_108

private noncomputable def vQ22_96 : Nat :=
  sevenBlock! Q 2116 20 2 2 96 12 vQ22_108

private theorem pQ22_96 :
    Dense.pack ((Q.drop 96).take 12) 2116 20 2 2 vQ22_108 = vQ22_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_96 : Dense.pack (Q.drop 96) 2116 20 2 2 0 = vQ22_96 :=
  Dense.suffix (start := 96) (count := 12) qQ22_108 pQ22_96

private noncomputable def vQ22_84 : Nat :=
  sevenBlock! Q 2116 20 2 2 84 12 vQ22_96

private theorem pQ22_84 :
    Dense.pack ((Q.drop 84).take 12) 2116 20 2 2 vQ22_96 = vQ22_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_84 : Dense.pack (Q.drop 84) 2116 20 2 2 0 = vQ22_84 :=
  Dense.suffix (start := 84) (count := 12) qQ22_96 pQ22_84

private noncomputable def vQ22_72 : Nat :=
  sevenBlock! Q 2116 20 2 2 72 12 vQ22_84

private theorem pQ22_72 :
    Dense.pack ((Q.drop 72).take 12) 2116 20 2 2 vQ22_84 = vQ22_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_72 : Dense.pack (Q.drop 72) 2116 20 2 2 0 = vQ22_72 :=
  Dense.suffix (start := 72) (count := 12) qQ22_84 pQ22_72

private noncomputable def vQ22_60 : Nat :=
  sevenBlock! Q 2116 20 2 2 60 12 vQ22_72

private theorem pQ22_60 :
    Dense.pack ((Q.drop 60).take 12) 2116 20 2 2 vQ22_72 = vQ22_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_60 : Dense.pack (Q.drop 60) 2116 20 2 2 0 = vQ22_60 :=
  Dense.suffix (start := 60) (count := 12) qQ22_72 pQ22_60

private noncomputable def vQ22_48 : Nat :=
  sevenBlock! Q 2116 20 2 2 48 12 vQ22_60

private theorem pQ22_48 :
    Dense.pack ((Q.drop 48).take 12) 2116 20 2 2 vQ22_60 = vQ22_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_48 : Dense.pack (Q.drop 48) 2116 20 2 2 0 = vQ22_48 :=
  Dense.suffix (start := 48) (count := 12) qQ22_60 pQ22_48

private noncomputable def vQ22_36 : Nat :=
  sevenBlock! Q 2116 20 2 2 36 12 vQ22_48

private theorem pQ22_36 :
    Dense.pack ((Q.drop 36).take 12) 2116 20 2 2 vQ22_48 = vQ22_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_36 : Dense.pack (Q.drop 36) 2116 20 2 2 0 = vQ22_36 :=
  Dense.suffix (start := 36) (count := 12) qQ22_48 pQ22_36

private noncomputable def vQ22_24 : Nat :=
  sevenBlock! Q 2116 20 2 2 24 12 vQ22_36

private theorem pQ22_24 :
    Dense.pack ((Q.drop 24).take 12) 2116 20 2 2 vQ22_36 = vQ22_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_24 : Dense.pack (Q.drop 24) 2116 20 2 2 0 = vQ22_24 :=
  Dense.suffix (start := 24) (count := 12) qQ22_36 pQ22_24

private noncomputable def vQ22_12 : Nat :=
  sevenBlock! Q 2116 20 2 2 12 12 vQ22_24

private theorem pQ22_12 :
    Dense.pack ((Q.drop 12).take 12) 2116 20 2 2 vQ22_24 = vQ22_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_12 : Dense.pack (Q.drop 12) 2116 20 2 2 0 = vQ22_12 :=
  Dense.suffix (start := 12) (count := 12) qQ22_24 pQ22_12

private theorem pQ22_0 :
    Dense.pack (Q.take 12) 2116 20 2 2 vQ22_12 = result22 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ22_0 : Dense.pack Q 2116 20 2 2 0 = result22 :=
  Dense.first (count := 12) qQ22_12 pQ22_0

private theorem check22 : Dense.widePack P 2116 20 2 2 0 = Dense.widePack Q 2116 20 2 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP22_0,qQ22_0]

private noncomputable def vP23_120 : Nat :=
  sevenBlock! P 2116 20 2 3 120 6 0

private theorem qP23_120 : Dense.pack (P.drop 120) 2116 20 2 3 0 = vP23_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP23_108 : Nat :=
  sevenBlock! P 2116 20 2 3 108 12 vP23_120

private theorem pP23_108 :
    Dense.pack ((P.drop 108).take 12) 2116 20 2 3 vP23_120 = vP23_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_108 : Dense.pack (P.drop 108) 2116 20 2 3 0 = vP23_108 :=
  Dense.suffix (start := 108) (count := 12) qP23_120 pP23_108

private noncomputable def vP23_96 : Nat :=
  sevenBlock! P 2116 20 2 3 96 12 vP23_108

private theorem pP23_96 :
    Dense.pack ((P.drop 96).take 12) 2116 20 2 3 vP23_108 = vP23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_96 : Dense.pack (P.drop 96) 2116 20 2 3 0 = vP23_96 :=
  Dense.suffix (start := 96) (count := 12) qP23_108 pP23_96

private noncomputable def vP23_84 : Nat :=
  sevenBlock! P 2116 20 2 3 84 12 vP23_96

private theorem pP23_84 :
    Dense.pack ((P.drop 84).take 12) 2116 20 2 3 vP23_96 = vP23_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_84 : Dense.pack (P.drop 84) 2116 20 2 3 0 = vP23_84 :=
  Dense.suffix (start := 84) (count := 12) qP23_96 pP23_84

private noncomputable def vP23_72 : Nat :=
  sevenBlock! P 2116 20 2 3 72 12 vP23_84

private theorem pP23_72 :
    Dense.pack ((P.drop 72).take 12) 2116 20 2 3 vP23_84 = vP23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_72 : Dense.pack (P.drop 72) 2116 20 2 3 0 = vP23_72 :=
  Dense.suffix (start := 72) (count := 12) qP23_84 pP23_72

private noncomputable def vP23_60 : Nat :=
  sevenBlock! P 2116 20 2 3 60 12 vP23_72

private theorem pP23_60 :
    Dense.pack ((P.drop 60).take 12) 2116 20 2 3 vP23_72 = vP23_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_60 : Dense.pack (P.drop 60) 2116 20 2 3 0 = vP23_60 :=
  Dense.suffix (start := 60) (count := 12) qP23_72 pP23_60

private noncomputable def vP23_48 : Nat :=
  sevenBlock! P 2116 20 2 3 48 12 vP23_60

private theorem pP23_48 :
    Dense.pack ((P.drop 48).take 12) 2116 20 2 3 vP23_60 = vP23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_48 : Dense.pack (P.drop 48) 2116 20 2 3 0 = vP23_48 :=
  Dense.suffix (start := 48) (count := 12) qP23_60 pP23_48

private noncomputable def vP23_36 : Nat :=
  sevenBlock! P 2116 20 2 3 36 12 vP23_48

private theorem pP23_36 :
    Dense.pack ((P.drop 36).take 12) 2116 20 2 3 vP23_48 = vP23_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_36 : Dense.pack (P.drop 36) 2116 20 2 3 0 = vP23_36 :=
  Dense.suffix (start := 36) (count := 12) qP23_48 pP23_36

private noncomputable def vP23_24 : Nat :=
  sevenBlock! P 2116 20 2 3 24 12 vP23_36

private theorem pP23_24 :
    Dense.pack ((P.drop 24).take 12) 2116 20 2 3 vP23_36 = vP23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_24 : Dense.pack (P.drop 24) 2116 20 2 3 0 = vP23_24 :=
  Dense.suffix (start := 24) (count := 12) qP23_36 pP23_24

private noncomputable def vP23_12 : Nat :=
  sevenBlock! P 2116 20 2 3 12 12 vP23_24

private theorem pP23_12 :
    Dense.pack ((P.drop 12).take 12) 2116 20 2 3 vP23_24 = vP23_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_12 : Dense.pack (P.drop 12) 2116 20 2 3 0 = vP23_12 :=
  Dense.suffix (start := 12) (count := 12) qP23_24 pP23_12

private noncomputable def result23 : Nat :=
  sevenBlock! P 2116 20 2 3 0 12 vP23_12

private theorem pP23_0 :
    Dense.pack (P.take 12) 2116 20 2 3 vP23_12 = result23 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP23_0 : Dense.pack P 2116 20 2 3 0 = result23 :=
  Dense.first (count := 12) qP23_12 pP23_0

private noncomputable def vQ23_120 : Nat :=
  sevenBlock! Q 2116 20 2 3 120 6 0

private theorem qQ23_120 : Dense.pack (Q.drop 120) 2116 20 2 3 0 = vQ23_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ23_108 : Nat :=
  sevenBlock! Q 2116 20 2 3 108 12 vQ23_120

private theorem pQ23_108 :
    Dense.pack ((Q.drop 108).take 12) 2116 20 2 3 vQ23_120 = vQ23_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_108 : Dense.pack (Q.drop 108) 2116 20 2 3 0 = vQ23_108 :=
  Dense.suffix (start := 108) (count := 12) qQ23_120 pQ23_108

private noncomputable def vQ23_96 : Nat :=
  sevenBlock! Q 2116 20 2 3 96 12 vQ23_108

private theorem pQ23_96 :
    Dense.pack ((Q.drop 96).take 12) 2116 20 2 3 vQ23_108 = vQ23_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_96 : Dense.pack (Q.drop 96) 2116 20 2 3 0 = vQ23_96 :=
  Dense.suffix (start := 96) (count := 12) qQ23_108 pQ23_96

private noncomputable def vQ23_84 : Nat :=
  sevenBlock! Q 2116 20 2 3 84 12 vQ23_96

private theorem pQ23_84 :
    Dense.pack ((Q.drop 84).take 12) 2116 20 2 3 vQ23_96 = vQ23_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_84 : Dense.pack (Q.drop 84) 2116 20 2 3 0 = vQ23_84 :=
  Dense.suffix (start := 84) (count := 12) qQ23_96 pQ23_84

private noncomputable def vQ23_72 : Nat :=
  sevenBlock! Q 2116 20 2 3 72 12 vQ23_84

private theorem pQ23_72 :
    Dense.pack ((Q.drop 72).take 12) 2116 20 2 3 vQ23_84 = vQ23_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_72 : Dense.pack (Q.drop 72) 2116 20 2 3 0 = vQ23_72 :=
  Dense.suffix (start := 72) (count := 12) qQ23_84 pQ23_72

private noncomputable def vQ23_60 : Nat :=
  sevenBlock! Q 2116 20 2 3 60 12 vQ23_72

private theorem pQ23_60 :
    Dense.pack ((Q.drop 60).take 12) 2116 20 2 3 vQ23_72 = vQ23_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_60 : Dense.pack (Q.drop 60) 2116 20 2 3 0 = vQ23_60 :=
  Dense.suffix (start := 60) (count := 12) qQ23_72 pQ23_60

private noncomputable def vQ23_48 : Nat :=
  sevenBlock! Q 2116 20 2 3 48 12 vQ23_60

private theorem pQ23_48 :
    Dense.pack ((Q.drop 48).take 12) 2116 20 2 3 vQ23_60 = vQ23_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_48 : Dense.pack (Q.drop 48) 2116 20 2 3 0 = vQ23_48 :=
  Dense.suffix (start := 48) (count := 12) qQ23_60 pQ23_48

private noncomputable def vQ23_36 : Nat :=
  sevenBlock! Q 2116 20 2 3 36 12 vQ23_48

private theorem pQ23_36 :
    Dense.pack ((Q.drop 36).take 12) 2116 20 2 3 vQ23_48 = vQ23_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_36 : Dense.pack (Q.drop 36) 2116 20 2 3 0 = vQ23_36 :=
  Dense.suffix (start := 36) (count := 12) qQ23_48 pQ23_36

private noncomputable def vQ23_24 : Nat :=
  sevenBlock! Q 2116 20 2 3 24 12 vQ23_36

private theorem pQ23_24 :
    Dense.pack ((Q.drop 24).take 12) 2116 20 2 3 vQ23_36 = vQ23_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_24 : Dense.pack (Q.drop 24) 2116 20 2 3 0 = vQ23_24 :=
  Dense.suffix (start := 24) (count := 12) qQ23_36 pQ23_24

private noncomputable def vQ23_12 : Nat :=
  sevenBlock! Q 2116 20 2 3 12 12 vQ23_24

private theorem pQ23_12 :
    Dense.pack ((Q.drop 12).take 12) 2116 20 2 3 vQ23_24 = vQ23_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_12 : Dense.pack (Q.drop 12) 2116 20 2 3 0 = vQ23_12 :=
  Dense.suffix (start := 12) (count := 12) qQ23_24 pQ23_12

private theorem pQ23_0 :
    Dense.pack (Q.take 12) 2116 20 2 3 vQ23_12 = result23 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ23_0 : Dense.pack Q 2116 20 2 3 0 = result23 :=
  Dense.first (count := 12) qQ23_12 pQ23_0

private theorem check23 : Dense.widePack P 2116 20 2 3 0 = Dense.widePack Q 2116 20 2 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP23_0,qQ23_0]

private noncomputable def vP24_120 : Nat :=
  sevenBlock! P 2116 31 2 4 120 6 0

private theorem qP24_120 : Dense.pack (P.drop 120) 2116 31 2 4 0 = vP24_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP24_112 : Nat :=
  sevenBlock! P 2116 31 2 4 112 8 vP24_120

private theorem pP24_112 :
    Dense.pack ((P.drop 112).take 8) 2116 31 2 4 vP24_120 = vP24_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_112 : Dense.pack (P.drop 112) 2116 31 2 4 0 = vP24_112 :=
  Dense.suffix (start := 112) (count := 8) qP24_120 pP24_112

private noncomputable def vP24_104 : Nat :=
  sevenBlock! P 2116 31 2 4 104 8 vP24_112

private theorem pP24_104 :
    Dense.pack ((P.drop 104).take 8) 2116 31 2 4 vP24_112 = vP24_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_104 : Dense.pack (P.drop 104) 2116 31 2 4 0 = vP24_104 :=
  Dense.suffix (start := 104) (count := 8) qP24_112 pP24_104

private noncomputable def vP24_96 : Nat :=
  sevenBlock! P 2116 31 2 4 96 8 vP24_104

private theorem pP24_96 :
    Dense.pack ((P.drop 96).take 8) 2116 31 2 4 vP24_104 = vP24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_96 : Dense.pack (P.drop 96) 2116 31 2 4 0 = vP24_96 :=
  Dense.suffix (start := 96) (count := 8) qP24_104 pP24_96

private noncomputable def vP24_88 : Nat :=
  sevenBlock! P 2116 31 2 4 88 8 vP24_96

private theorem pP24_88 :
    Dense.pack ((P.drop 88).take 8) 2116 31 2 4 vP24_96 = vP24_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_88 : Dense.pack (P.drop 88) 2116 31 2 4 0 = vP24_88 :=
  Dense.suffix (start := 88) (count := 8) qP24_96 pP24_88

private noncomputable def vP24_80 : Nat :=
  sevenBlock! P 2116 31 2 4 80 8 vP24_88

private theorem pP24_80 :
    Dense.pack ((P.drop 80).take 8) 2116 31 2 4 vP24_88 = vP24_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_80 : Dense.pack (P.drop 80) 2116 31 2 4 0 = vP24_80 :=
  Dense.suffix (start := 80) (count := 8) qP24_88 pP24_80

private noncomputable def vP24_72 : Nat :=
  sevenBlock! P 2116 31 2 4 72 8 vP24_80

private theorem pP24_72 :
    Dense.pack ((P.drop 72).take 8) 2116 31 2 4 vP24_80 = vP24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_72 : Dense.pack (P.drop 72) 2116 31 2 4 0 = vP24_72 :=
  Dense.suffix (start := 72) (count := 8) qP24_80 pP24_72

private noncomputable def vP24_64 : Nat :=
  sevenBlock! P 2116 31 2 4 64 8 vP24_72

private theorem pP24_64 :
    Dense.pack ((P.drop 64).take 8) 2116 31 2 4 vP24_72 = vP24_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_64 : Dense.pack (P.drop 64) 2116 31 2 4 0 = vP24_64 :=
  Dense.suffix (start := 64) (count := 8) qP24_72 pP24_64

private noncomputable def vP24_56 : Nat :=
  sevenBlock! P 2116 31 2 4 56 8 vP24_64

private theorem pP24_56 :
    Dense.pack ((P.drop 56).take 8) 2116 31 2 4 vP24_64 = vP24_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_56 : Dense.pack (P.drop 56) 2116 31 2 4 0 = vP24_56 :=
  Dense.suffix (start := 56) (count := 8) qP24_64 pP24_56

private noncomputable def vP24_48 : Nat :=
  sevenBlock! P 2116 31 2 4 48 8 vP24_56

private theorem pP24_48 :
    Dense.pack ((P.drop 48).take 8) 2116 31 2 4 vP24_56 = vP24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_48 : Dense.pack (P.drop 48) 2116 31 2 4 0 = vP24_48 :=
  Dense.suffix (start := 48) (count := 8) qP24_56 pP24_48

private noncomputable def vP24_40 : Nat :=
  sevenBlock! P 2116 31 2 4 40 8 vP24_48

private theorem pP24_40 :
    Dense.pack ((P.drop 40).take 8) 2116 31 2 4 vP24_48 = vP24_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_40 : Dense.pack (P.drop 40) 2116 31 2 4 0 = vP24_40 :=
  Dense.suffix (start := 40) (count := 8) qP24_48 pP24_40

private noncomputable def vP24_32 : Nat :=
  sevenBlock! P 2116 31 2 4 32 8 vP24_40

private theorem pP24_32 :
    Dense.pack ((P.drop 32).take 8) 2116 31 2 4 vP24_40 = vP24_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_32 : Dense.pack (P.drop 32) 2116 31 2 4 0 = vP24_32 :=
  Dense.suffix (start := 32) (count := 8) qP24_40 pP24_32

private noncomputable def vP24_24 : Nat :=
  sevenBlock! P 2116 31 2 4 24 8 vP24_32

private theorem pP24_24 :
    Dense.pack ((P.drop 24).take 8) 2116 31 2 4 vP24_32 = vP24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_24 : Dense.pack (P.drop 24) 2116 31 2 4 0 = vP24_24 :=
  Dense.suffix (start := 24) (count := 8) qP24_32 pP24_24

private noncomputable def vP24_16 : Nat :=
  sevenBlock! P 2116 31 2 4 16 8 vP24_24

private theorem pP24_16 :
    Dense.pack ((P.drop 16).take 8) 2116 31 2 4 vP24_24 = vP24_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_16 : Dense.pack (P.drop 16) 2116 31 2 4 0 = vP24_16 :=
  Dense.suffix (start := 16) (count := 8) qP24_24 pP24_16

private noncomputable def vP24_8 : Nat :=
  sevenBlock! P 2116 31 2 4 8 8 vP24_16

private theorem pP24_8 :
    Dense.pack ((P.drop 8).take 8) 2116 31 2 4 vP24_16 = vP24_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_8 : Dense.pack (P.drop 8) 2116 31 2 4 0 = vP24_8 :=
  Dense.suffix (start := 8) (count := 8) qP24_16 pP24_8

private noncomputable def result24 : Nat :=
  sevenBlock! P 2116 31 2 4 0 8 vP24_8

private theorem pP24_0 :
    Dense.pack (P.take 8) 2116 31 2 4 vP24_8 = result24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP24_0 : Dense.pack P 2116 31 2 4 0 = result24 :=
  Dense.first (count := 8) qP24_8 pP24_0

private noncomputable def vQ24_120 : Nat :=
  sevenBlock! Q 2116 31 2 4 120 6 0

private theorem qQ24_120 : Dense.pack (Q.drop 120) 2116 31 2 4 0 = vQ24_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ24_112 : Nat :=
  sevenBlock! Q 2116 31 2 4 112 8 vQ24_120

private theorem pQ24_112 :
    Dense.pack ((Q.drop 112).take 8) 2116 31 2 4 vQ24_120 = vQ24_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_112 : Dense.pack (Q.drop 112) 2116 31 2 4 0 = vQ24_112 :=
  Dense.suffix (start := 112) (count := 8) qQ24_120 pQ24_112

private noncomputable def vQ24_104 : Nat :=
  sevenBlock! Q 2116 31 2 4 104 8 vQ24_112

private theorem pQ24_104 :
    Dense.pack ((Q.drop 104).take 8) 2116 31 2 4 vQ24_112 = vQ24_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_104 : Dense.pack (Q.drop 104) 2116 31 2 4 0 = vQ24_104 :=
  Dense.suffix (start := 104) (count := 8) qQ24_112 pQ24_104

private noncomputable def vQ24_96 : Nat :=
  sevenBlock! Q 2116 31 2 4 96 8 vQ24_104

private theorem pQ24_96 :
    Dense.pack ((Q.drop 96).take 8) 2116 31 2 4 vQ24_104 = vQ24_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_96 : Dense.pack (Q.drop 96) 2116 31 2 4 0 = vQ24_96 :=
  Dense.suffix (start := 96) (count := 8) qQ24_104 pQ24_96

private noncomputable def vQ24_88 : Nat :=
  sevenBlock! Q 2116 31 2 4 88 8 vQ24_96

private theorem pQ24_88 :
    Dense.pack ((Q.drop 88).take 8) 2116 31 2 4 vQ24_96 = vQ24_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_88 : Dense.pack (Q.drop 88) 2116 31 2 4 0 = vQ24_88 :=
  Dense.suffix (start := 88) (count := 8) qQ24_96 pQ24_88

private noncomputable def vQ24_80 : Nat :=
  sevenBlock! Q 2116 31 2 4 80 8 vQ24_88

private theorem pQ24_80 :
    Dense.pack ((Q.drop 80).take 8) 2116 31 2 4 vQ24_88 = vQ24_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_80 : Dense.pack (Q.drop 80) 2116 31 2 4 0 = vQ24_80 :=
  Dense.suffix (start := 80) (count := 8) qQ24_88 pQ24_80

private noncomputable def vQ24_72 : Nat :=
  sevenBlock! Q 2116 31 2 4 72 8 vQ24_80

private theorem pQ24_72 :
    Dense.pack ((Q.drop 72).take 8) 2116 31 2 4 vQ24_80 = vQ24_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_72 : Dense.pack (Q.drop 72) 2116 31 2 4 0 = vQ24_72 :=
  Dense.suffix (start := 72) (count := 8) qQ24_80 pQ24_72

private noncomputable def vQ24_64 : Nat :=
  sevenBlock! Q 2116 31 2 4 64 8 vQ24_72

private theorem pQ24_64 :
    Dense.pack ((Q.drop 64).take 8) 2116 31 2 4 vQ24_72 = vQ24_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_64 : Dense.pack (Q.drop 64) 2116 31 2 4 0 = vQ24_64 :=
  Dense.suffix (start := 64) (count := 8) qQ24_72 pQ24_64

private noncomputable def vQ24_56 : Nat :=
  sevenBlock! Q 2116 31 2 4 56 8 vQ24_64

private theorem pQ24_56 :
    Dense.pack ((Q.drop 56).take 8) 2116 31 2 4 vQ24_64 = vQ24_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_56 : Dense.pack (Q.drop 56) 2116 31 2 4 0 = vQ24_56 :=
  Dense.suffix (start := 56) (count := 8) qQ24_64 pQ24_56

private noncomputable def vQ24_48 : Nat :=
  sevenBlock! Q 2116 31 2 4 48 8 vQ24_56

private theorem pQ24_48 :
    Dense.pack ((Q.drop 48).take 8) 2116 31 2 4 vQ24_56 = vQ24_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_48 : Dense.pack (Q.drop 48) 2116 31 2 4 0 = vQ24_48 :=
  Dense.suffix (start := 48) (count := 8) qQ24_56 pQ24_48

private noncomputable def vQ24_40 : Nat :=
  sevenBlock! Q 2116 31 2 4 40 8 vQ24_48

private theorem pQ24_40 :
    Dense.pack ((Q.drop 40).take 8) 2116 31 2 4 vQ24_48 = vQ24_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_40 : Dense.pack (Q.drop 40) 2116 31 2 4 0 = vQ24_40 :=
  Dense.suffix (start := 40) (count := 8) qQ24_48 pQ24_40

private noncomputable def vQ24_32 : Nat :=
  sevenBlock! Q 2116 31 2 4 32 8 vQ24_40

private theorem pQ24_32 :
    Dense.pack ((Q.drop 32).take 8) 2116 31 2 4 vQ24_40 = vQ24_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_32 : Dense.pack (Q.drop 32) 2116 31 2 4 0 = vQ24_32 :=
  Dense.suffix (start := 32) (count := 8) qQ24_40 pQ24_32

private noncomputable def vQ24_24 : Nat :=
  sevenBlock! Q 2116 31 2 4 24 8 vQ24_32

private theorem pQ24_24 :
    Dense.pack ((Q.drop 24).take 8) 2116 31 2 4 vQ24_32 = vQ24_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_24 : Dense.pack (Q.drop 24) 2116 31 2 4 0 = vQ24_24 :=
  Dense.suffix (start := 24) (count := 8) qQ24_32 pQ24_24

private noncomputable def vQ24_16 : Nat :=
  sevenBlock! Q 2116 31 2 4 16 8 vQ24_24

private theorem pQ24_16 :
    Dense.pack ((Q.drop 16).take 8) 2116 31 2 4 vQ24_24 = vQ24_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_16 : Dense.pack (Q.drop 16) 2116 31 2 4 0 = vQ24_16 :=
  Dense.suffix (start := 16) (count := 8) qQ24_24 pQ24_16

private noncomputable def vQ24_8 : Nat :=
  sevenBlock! Q 2116 31 2 4 8 8 vQ24_16

private theorem pQ24_8 :
    Dense.pack ((Q.drop 8).take 8) 2116 31 2 4 vQ24_16 = vQ24_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_8 : Dense.pack (Q.drop 8) 2116 31 2 4 0 = vQ24_8 :=
  Dense.suffix (start := 8) (count := 8) qQ24_16 pQ24_8

private theorem pQ24_0 :
    Dense.pack (Q.take 8) 2116 31 2 4 vQ24_8 = result24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ24_0 : Dense.pack Q 2116 31 2 4 0 = result24 :=
  Dense.first (count := 8) qQ24_8 pQ24_0

private theorem check24 : Dense.widePack P 2116 31 2 4 0 = Dense.widePack Q 2116 31 2 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP24_0,qQ24_0]

private theorem check25 : Dense.widePack P 2116 8 2 5 0 = Dense.widePack Q 2116 8 2 5 0 := by
  decide +kernel

theorem rowB2 : Signed.testRow P Q 2116 m axis 2 = true := by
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

end Erdos699.Peaks.Eight.Seven2071.P125
