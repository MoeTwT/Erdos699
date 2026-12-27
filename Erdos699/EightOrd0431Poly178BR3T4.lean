module

public import Erdos699.EightOrd0431Poly178BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at coordinates (3, 4) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0431.P178
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP34_176 : Nat :=
  sevenBlock! P 10031 44 3 4 176 3 0

private theorem qP34_176 : Dense.pack (P.drop 176) 10031 44 3 4 0 = vP34_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP34_168 : Nat :=
  sevenBlock! P 10031 44 3 4 168 8 vP34_176

private theorem pP34_168 :
    Dense.pack ((P.drop 168).take 8) 10031 44 3 4 vP34_176 = vP34_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_168 : Dense.pack (P.drop 168) 10031 44 3 4 0 = vP34_168 :=
  Dense.suffix (start := 168) (count := 8) qP34_176 pP34_168

private noncomputable def vP34_160 : Nat :=
  sevenBlock! P 10031 44 3 4 160 8 vP34_168

private theorem pP34_160 :
    Dense.pack ((P.drop 160).take 8) 10031 44 3 4 vP34_168 = vP34_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_160 : Dense.pack (P.drop 160) 10031 44 3 4 0 = vP34_160 :=
  Dense.suffix (start := 160) (count := 8) qP34_168 pP34_160

private noncomputable def vP34_152 : Nat :=
  sevenBlock! P 10031 44 3 4 152 8 vP34_160

private theorem pP34_152 :
    Dense.pack ((P.drop 152).take 8) 10031 44 3 4 vP34_160 = vP34_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_152 : Dense.pack (P.drop 152) 10031 44 3 4 0 = vP34_152 :=
  Dense.suffix (start := 152) (count := 8) qP34_160 pP34_152

private noncomputable def vP34_144 : Nat :=
  sevenBlock! P 10031 44 3 4 144 8 vP34_152

private theorem pP34_144 :
    Dense.pack ((P.drop 144).take 8) 10031 44 3 4 vP34_152 = vP34_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_144 : Dense.pack (P.drop 144) 10031 44 3 4 0 = vP34_144 :=
  Dense.suffix (start := 144) (count := 8) qP34_152 pP34_144

private noncomputable def vP34_136 : Nat :=
  sevenBlock! P 10031 44 3 4 136 8 vP34_144

private theorem pP34_136 :
    Dense.pack ((P.drop 136).take 8) 10031 44 3 4 vP34_144 = vP34_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_136 : Dense.pack (P.drop 136) 10031 44 3 4 0 = vP34_136 :=
  Dense.suffix (start := 136) (count := 8) qP34_144 pP34_136

private noncomputable def vP34_128 : Nat :=
  sevenBlock! P 10031 44 3 4 128 8 vP34_136

private theorem pP34_128 :
    Dense.pack ((P.drop 128).take 8) 10031 44 3 4 vP34_136 = vP34_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_128 : Dense.pack (P.drop 128) 10031 44 3 4 0 = vP34_128 :=
  Dense.suffix (start := 128) (count := 8) qP34_136 pP34_128

private noncomputable def vP34_120 : Nat :=
  sevenBlock! P 10031 44 3 4 120 8 vP34_128

private theorem pP34_120 :
    Dense.pack ((P.drop 120).take 8) 10031 44 3 4 vP34_128 = vP34_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_120 : Dense.pack (P.drop 120) 10031 44 3 4 0 = vP34_120 :=
  Dense.suffix (start := 120) (count := 8) qP34_128 pP34_120

private noncomputable def vP34_112 : Nat :=
  sevenBlock! P 10031 44 3 4 112 8 vP34_120

private theorem pP34_112 :
    Dense.pack ((P.drop 112).take 8) 10031 44 3 4 vP34_120 = vP34_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_112 : Dense.pack (P.drop 112) 10031 44 3 4 0 = vP34_112 :=
  Dense.suffix (start := 112) (count := 8) qP34_120 pP34_112

private noncomputable def vP34_104 : Nat :=
  sevenBlock! P 10031 44 3 4 104 8 vP34_112

private theorem pP34_104 :
    Dense.pack ((P.drop 104).take 8) 10031 44 3 4 vP34_112 = vP34_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_104 : Dense.pack (P.drop 104) 10031 44 3 4 0 = vP34_104 :=
  Dense.suffix (start := 104) (count := 8) qP34_112 pP34_104

private noncomputable def vP34_96 : Nat :=
  sevenBlock! P 10031 44 3 4 96 8 vP34_104

private theorem pP34_96 :
    Dense.pack ((P.drop 96).take 8) 10031 44 3 4 vP34_104 = vP34_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_96 : Dense.pack (P.drop 96) 10031 44 3 4 0 = vP34_96 :=
  Dense.suffix (start := 96) (count := 8) qP34_104 pP34_96

private noncomputable def vP34_88 : Nat :=
  sevenBlock! P 10031 44 3 4 88 8 vP34_96

private theorem pP34_88 :
    Dense.pack ((P.drop 88).take 8) 10031 44 3 4 vP34_96 = vP34_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_88 : Dense.pack (P.drop 88) 10031 44 3 4 0 = vP34_88 :=
  Dense.suffix (start := 88) (count := 8) qP34_96 pP34_88

private noncomputable def vP34_80 : Nat :=
  sevenBlock! P 10031 44 3 4 80 8 vP34_88

private theorem pP34_80 :
    Dense.pack ((P.drop 80).take 8) 10031 44 3 4 vP34_88 = vP34_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_80 : Dense.pack (P.drop 80) 10031 44 3 4 0 = vP34_80 :=
  Dense.suffix (start := 80) (count := 8) qP34_88 pP34_80

private noncomputable def vP34_72 : Nat :=
  sevenBlock! P 10031 44 3 4 72 8 vP34_80

private theorem pP34_72 :
    Dense.pack ((P.drop 72).take 8) 10031 44 3 4 vP34_80 = vP34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_72 : Dense.pack (P.drop 72) 10031 44 3 4 0 = vP34_72 :=
  Dense.suffix (start := 72) (count := 8) qP34_80 pP34_72

private noncomputable def vP34_64 : Nat :=
  sevenBlock! P 10031 44 3 4 64 8 vP34_72

private theorem pP34_64 :
    Dense.pack ((P.drop 64).take 8) 10031 44 3 4 vP34_72 = vP34_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_64 : Dense.pack (P.drop 64) 10031 44 3 4 0 = vP34_64 :=
  Dense.suffix (start := 64) (count := 8) qP34_72 pP34_64

private noncomputable def vP34_56 : Nat :=
  sevenBlock! P 10031 44 3 4 56 8 vP34_64

private theorem pP34_56 :
    Dense.pack ((P.drop 56).take 8) 10031 44 3 4 vP34_64 = vP34_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_56 : Dense.pack (P.drop 56) 10031 44 3 4 0 = vP34_56 :=
  Dense.suffix (start := 56) (count := 8) qP34_64 pP34_56

private noncomputable def vP34_48 : Nat :=
  sevenBlock! P 10031 44 3 4 48 8 vP34_56

private theorem pP34_48 :
    Dense.pack ((P.drop 48).take 8) 10031 44 3 4 vP34_56 = vP34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_48 : Dense.pack (P.drop 48) 10031 44 3 4 0 = vP34_48 :=
  Dense.suffix (start := 48) (count := 8) qP34_56 pP34_48

private noncomputable def vP34_40 : Nat :=
  sevenBlock! P 10031 44 3 4 40 8 vP34_48

private theorem pP34_40 :
    Dense.pack ((P.drop 40).take 8) 10031 44 3 4 vP34_48 = vP34_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_40 : Dense.pack (P.drop 40) 10031 44 3 4 0 = vP34_40 :=
  Dense.suffix (start := 40) (count := 8) qP34_48 pP34_40

private noncomputable def vP34_32 : Nat :=
  sevenBlock! P 10031 44 3 4 32 8 vP34_40

private theorem pP34_32 :
    Dense.pack ((P.drop 32).take 8) 10031 44 3 4 vP34_40 = vP34_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_32 : Dense.pack (P.drop 32) 10031 44 3 4 0 = vP34_32 :=
  Dense.suffix (start := 32) (count := 8) qP34_40 pP34_32

private noncomputable def vP34_24 : Nat :=
  sevenBlock! P 10031 44 3 4 24 8 vP34_32

private theorem pP34_24 :
    Dense.pack ((P.drop 24).take 8) 10031 44 3 4 vP34_32 = vP34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_24 : Dense.pack (P.drop 24) 10031 44 3 4 0 = vP34_24 :=
  Dense.suffix (start := 24) (count := 8) qP34_32 pP34_24

private noncomputable def vP34_16 : Nat :=
  sevenBlock! P 10031 44 3 4 16 8 vP34_24

private theorem pP34_16 :
    Dense.pack ((P.drop 16).take 8) 10031 44 3 4 vP34_24 = vP34_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_16 : Dense.pack (P.drop 16) 10031 44 3 4 0 = vP34_16 :=
  Dense.suffix (start := 16) (count := 8) qP34_24 pP34_16

private noncomputable def vP34_8 : Nat :=
  sevenBlock! P 10031 44 3 4 8 8 vP34_16

private theorem pP34_8 :
    Dense.pack ((P.drop 8).take 8) 10031 44 3 4 vP34_16 = vP34_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_8 : Dense.pack (P.drop 8) 10031 44 3 4 0 = vP34_8 :=
  Dense.suffix (start := 8) (count := 8) qP34_16 pP34_8

private noncomputable def result34 : Nat :=
  sevenBlock! P 10031 44 3 4 0 8 vP34_8

private theorem pP34_0 :
    Dense.pack (P.take 8) 10031 44 3 4 vP34_8 = result34 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP34_0 : Dense.pack P 10031 44 3 4 0 = result34 :=
  Dense.first (count := 8) qP34_8 pP34_0

private noncomputable def vQ34_176 : Nat :=
  sevenBlock! Q 10031 44 3 4 176 3 0

private theorem qQ34_176 : Dense.pack (Q.drop 176) 10031 44 3 4 0 = vQ34_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ34_168 : Nat :=
  sevenBlock! Q 10031 44 3 4 168 8 vQ34_176

private theorem pQ34_168 :
    Dense.pack ((Q.drop 168).take 8) 10031 44 3 4 vQ34_176 = vQ34_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_168 : Dense.pack (Q.drop 168) 10031 44 3 4 0 = vQ34_168 :=
  Dense.suffix (start := 168) (count := 8) qQ34_176 pQ34_168

private noncomputable def vQ34_160 : Nat :=
  sevenBlock! Q 10031 44 3 4 160 8 vQ34_168

private theorem pQ34_160 :
    Dense.pack ((Q.drop 160).take 8) 10031 44 3 4 vQ34_168 = vQ34_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_160 : Dense.pack (Q.drop 160) 10031 44 3 4 0 = vQ34_160 :=
  Dense.suffix (start := 160) (count := 8) qQ34_168 pQ34_160

private noncomputable def vQ34_152 : Nat :=
  sevenBlock! Q 10031 44 3 4 152 8 vQ34_160

private theorem pQ34_152 :
    Dense.pack ((Q.drop 152).take 8) 10031 44 3 4 vQ34_160 = vQ34_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_152 : Dense.pack (Q.drop 152) 10031 44 3 4 0 = vQ34_152 :=
  Dense.suffix (start := 152) (count := 8) qQ34_160 pQ34_152

private noncomputable def vQ34_144 : Nat :=
  sevenBlock! Q 10031 44 3 4 144 8 vQ34_152

private theorem pQ34_144 :
    Dense.pack ((Q.drop 144).take 8) 10031 44 3 4 vQ34_152 = vQ34_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_144 : Dense.pack (Q.drop 144) 10031 44 3 4 0 = vQ34_144 :=
  Dense.suffix (start := 144) (count := 8) qQ34_152 pQ34_144

private noncomputable def vQ34_136 : Nat :=
  sevenBlock! Q 10031 44 3 4 136 8 vQ34_144

private theorem pQ34_136 :
    Dense.pack ((Q.drop 136).take 8) 10031 44 3 4 vQ34_144 = vQ34_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_136 : Dense.pack (Q.drop 136) 10031 44 3 4 0 = vQ34_136 :=
  Dense.suffix (start := 136) (count := 8) qQ34_144 pQ34_136

private noncomputable def vQ34_128 : Nat :=
  sevenBlock! Q 10031 44 3 4 128 8 vQ34_136

private theorem pQ34_128 :
    Dense.pack ((Q.drop 128).take 8) 10031 44 3 4 vQ34_136 = vQ34_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_128 : Dense.pack (Q.drop 128) 10031 44 3 4 0 = vQ34_128 :=
  Dense.suffix (start := 128) (count := 8) qQ34_136 pQ34_128

private noncomputable def vQ34_120 : Nat :=
  sevenBlock! Q 10031 44 3 4 120 8 vQ34_128

private theorem pQ34_120 :
    Dense.pack ((Q.drop 120).take 8) 10031 44 3 4 vQ34_128 = vQ34_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_120 : Dense.pack (Q.drop 120) 10031 44 3 4 0 = vQ34_120 :=
  Dense.suffix (start := 120) (count := 8) qQ34_128 pQ34_120

private noncomputable def vQ34_112 : Nat :=
  sevenBlock! Q 10031 44 3 4 112 8 vQ34_120

private theorem pQ34_112 :
    Dense.pack ((Q.drop 112).take 8) 10031 44 3 4 vQ34_120 = vQ34_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_112 : Dense.pack (Q.drop 112) 10031 44 3 4 0 = vQ34_112 :=
  Dense.suffix (start := 112) (count := 8) qQ34_120 pQ34_112

private noncomputable def vQ34_104 : Nat :=
  sevenBlock! Q 10031 44 3 4 104 8 vQ34_112

private theorem pQ34_104 :
    Dense.pack ((Q.drop 104).take 8) 10031 44 3 4 vQ34_112 = vQ34_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_104 : Dense.pack (Q.drop 104) 10031 44 3 4 0 = vQ34_104 :=
  Dense.suffix (start := 104) (count := 8) qQ34_112 pQ34_104

private noncomputable def vQ34_96 : Nat :=
  sevenBlock! Q 10031 44 3 4 96 8 vQ34_104

private theorem pQ34_96 :
    Dense.pack ((Q.drop 96).take 8) 10031 44 3 4 vQ34_104 = vQ34_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_96 : Dense.pack (Q.drop 96) 10031 44 3 4 0 = vQ34_96 :=
  Dense.suffix (start := 96) (count := 8) qQ34_104 pQ34_96

private noncomputable def vQ34_88 : Nat :=
  sevenBlock! Q 10031 44 3 4 88 8 vQ34_96

private theorem pQ34_88 :
    Dense.pack ((Q.drop 88).take 8) 10031 44 3 4 vQ34_96 = vQ34_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_88 : Dense.pack (Q.drop 88) 10031 44 3 4 0 = vQ34_88 :=
  Dense.suffix (start := 88) (count := 8) qQ34_96 pQ34_88

private noncomputable def vQ34_80 : Nat :=
  sevenBlock! Q 10031 44 3 4 80 8 vQ34_88

private theorem pQ34_80 :
    Dense.pack ((Q.drop 80).take 8) 10031 44 3 4 vQ34_88 = vQ34_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_80 : Dense.pack (Q.drop 80) 10031 44 3 4 0 = vQ34_80 :=
  Dense.suffix (start := 80) (count := 8) qQ34_88 pQ34_80

private noncomputable def vQ34_72 : Nat :=
  sevenBlock! Q 10031 44 3 4 72 8 vQ34_80

private theorem pQ34_72 :
    Dense.pack ((Q.drop 72).take 8) 10031 44 3 4 vQ34_80 = vQ34_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_72 : Dense.pack (Q.drop 72) 10031 44 3 4 0 = vQ34_72 :=
  Dense.suffix (start := 72) (count := 8) qQ34_80 pQ34_72

private noncomputable def vQ34_64 : Nat :=
  sevenBlock! Q 10031 44 3 4 64 8 vQ34_72

private theorem pQ34_64 :
    Dense.pack ((Q.drop 64).take 8) 10031 44 3 4 vQ34_72 = vQ34_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_64 : Dense.pack (Q.drop 64) 10031 44 3 4 0 = vQ34_64 :=
  Dense.suffix (start := 64) (count := 8) qQ34_72 pQ34_64

private noncomputable def vQ34_56 : Nat :=
  sevenBlock! Q 10031 44 3 4 56 8 vQ34_64

private theorem pQ34_56 :
    Dense.pack ((Q.drop 56).take 8) 10031 44 3 4 vQ34_64 = vQ34_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_56 : Dense.pack (Q.drop 56) 10031 44 3 4 0 = vQ34_56 :=
  Dense.suffix (start := 56) (count := 8) qQ34_64 pQ34_56

private noncomputable def vQ34_48 : Nat :=
  sevenBlock! Q 10031 44 3 4 48 8 vQ34_56

private theorem pQ34_48 :
    Dense.pack ((Q.drop 48).take 8) 10031 44 3 4 vQ34_56 = vQ34_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_48 : Dense.pack (Q.drop 48) 10031 44 3 4 0 = vQ34_48 :=
  Dense.suffix (start := 48) (count := 8) qQ34_56 pQ34_48

private noncomputable def vQ34_40 : Nat :=
  sevenBlock! Q 10031 44 3 4 40 8 vQ34_48

private theorem pQ34_40 :
    Dense.pack ((Q.drop 40).take 8) 10031 44 3 4 vQ34_48 = vQ34_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_40 : Dense.pack (Q.drop 40) 10031 44 3 4 0 = vQ34_40 :=
  Dense.suffix (start := 40) (count := 8) qQ34_48 pQ34_40

private noncomputable def vQ34_32 : Nat :=
  sevenBlock! Q 10031 44 3 4 32 8 vQ34_40

private theorem pQ34_32 :
    Dense.pack ((Q.drop 32).take 8) 10031 44 3 4 vQ34_40 = vQ34_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_32 : Dense.pack (Q.drop 32) 10031 44 3 4 0 = vQ34_32 :=
  Dense.suffix (start := 32) (count := 8) qQ34_40 pQ34_32

private noncomputable def vQ34_24 : Nat :=
  sevenBlock! Q 10031 44 3 4 24 8 vQ34_32

private theorem pQ34_24 :
    Dense.pack ((Q.drop 24).take 8) 10031 44 3 4 vQ34_32 = vQ34_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_24 : Dense.pack (Q.drop 24) 10031 44 3 4 0 = vQ34_24 :=
  Dense.suffix (start := 24) (count := 8) qQ34_32 pQ34_24

private noncomputable def vQ34_16 : Nat :=
  sevenBlock! Q 10031 44 3 4 16 8 vQ34_24

private theorem pQ34_16 :
    Dense.pack ((Q.drop 16).take 8) 10031 44 3 4 vQ34_24 = vQ34_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_16 : Dense.pack (Q.drop 16) 10031 44 3 4 0 = vQ34_16 :=
  Dense.suffix (start := 16) (count := 8) qQ34_24 pQ34_16

private noncomputable def vQ34_8 : Nat :=
  sevenBlock! Q 10031 44 3 4 8 8 vQ34_16

private theorem pQ34_8 :
    Dense.pack ((Q.drop 8).take 8) 10031 44 3 4 vQ34_16 = vQ34_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_8 : Dense.pack (Q.drop 8) 10031 44 3 4 0 = vQ34_8 :=
  Dense.suffix (start := 8) (count := 8) qQ34_16 pQ34_8

private theorem pQ34_0 :
    Dense.pack (Q.take 8) 10031 44 3 4 vQ34_8 = result34 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ34_0 : Dense.pack Q 10031 44 3 4 0 = result34 :=
  Dense.first (count := 8) qQ34_8 pQ34_0

theorem verifyB34 : Dense.widePack P 10031 44 3 4 0 = Dense.widePack Q 10031 44 3 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP34_0,qQ34_0]

end Erdos699.Peaks.Eight.Ord0431.P178
