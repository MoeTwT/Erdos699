module

public import Erdos699.EightPoly3150BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks with first coordinate 1
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.P3150Case172
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP10_168 : Nat :=
  sevenBlock! P 4312 13 1 0 168 5 0

private theorem qP10_168 : Dense.pack (P.drop 168) 4312 13 1 0 0 = vP10_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP10_160 : Nat :=
  sevenBlock! P 4312 13 1 0 160 8 vP10_168

private theorem pP10_160 :
    Dense.pack ((P.drop 160).take 8) 4312 13 1 0 vP10_168 = vP10_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_160 : Dense.pack (P.drop 160) 4312 13 1 0 0 = vP10_160 :=
  Dense.suffix (start := 160) (count := 8) qP10_168 pP10_160

private noncomputable def vP10_152 : Nat :=
  sevenBlock! P 4312 13 1 0 152 8 vP10_160

private theorem pP10_152 :
    Dense.pack ((P.drop 152).take 8) 4312 13 1 0 vP10_160 = vP10_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_152 : Dense.pack (P.drop 152) 4312 13 1 0 0 = vP10_152 :=
  Dense.suffix (start := 152) (count := 8) qP10_160 pP10_152

private noncomputable def vP10_144 : Nat :=
  sevenBlock! P 4312 13 1 0 144 8 vP10_152

private theorem pP10_144 :
    Dense.pack ((P.drop 144).take 8) 4312 13 1 0 vP10_152 = vP10_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_144 : Dense.pack (P.drop 144) 4312 13 1 0 0 = vP10_144 :=
  Dense.suffix (start := 144) (count := 8) qP10_152 pP10_144

private noncomputable def vP10_136 : Nat :=
  sevenBlock! P 4312 13 1 0 136 8 vP10_144

private theorem pP10_136 :
    Dense.pack ((P.drop 136).take 8) 4312 13 1 0 vP10_144 = vP10_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_136 : Dense.pack (P.drop 136) 4312 13 1 0 0 = vP10_136 :=
  Dense.suffix (start := 136) (count := 8) qP10_144 pP10_136

private noncomputable def vP10_128 : Nat :=
  sevenBlock! P 4312 13 1 0 128 8 vP10_136

private theorem pP10_128 :
    Dense.pack ((P.drop 128).take 8) 4312 13 1 0 vP10_136 = vP10_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_128 : Dense.pack (P.drop 128) 4312 13 1 0 0 = vP10_128 :=
  Dense.suffix (start := 128) (count := 8) qP10_136 pP10_128

private noncomputable def vP10_120 : Nat :=
  sevenBlock! P 4312 13 1 0 120 8 vP10_128

private theorem pP10_120 :
    Dense.pack ((P.drop 120).take 8) 4312 13 1 0 vP10_128 = vP10_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_120 : Dense.pack (P.drop 120) 4312 13 1 0 0 = vP10_120 :=
  Dense.suffix (start := 120) (count := 8) qP10_128 pP10_120

private noncomputable def vP10_112 : Nat :=
  sevenBlock! P 4312 13 1 0 112 8 vP10_120

private theorem pP10_112 :
    Dense.pack ((P.drop 112).take 8) 4312 13 1 0 vP10_120 = vP10_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_112 : Dense.pack (P.drop 112) 4312 13 1 0 0 = vP10_112 :=
  Dense.suffix (start := 112) (count := 8) qP10_120 pP10_112

private noncomputable def vP10_104 : Nat :=
  sevenBlock! P 4312 13 1 0 104 8 vP10_112

private theorem pP10_104 :
    Dense.pack ((P.drop 104).take 8) 4312 13 1 0 vP10_112 = vP10_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_104 : Dense.pack (P.drop 104) 4312 13 1 0 0 = vP10_104 :=
  Dense.suffix (start := 104) (count := 8) qP10_112 pP10_104

private noncomputable def vP10_96 : Nat :=
  sevenBlock! P 4312 13 1 0 96 8 vP10_104

private theorem pP10_96 :
    Dense.pack ((P.drop 96).take 8) 4312 13 1 0 vP10_104 = vP10_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_96 : Dense.pack (P.drop 96) 4312 13 1 0 0 = vP10_96 :=
  Dense.suffix (start := 96) (count := 8) qP10_104 pP10_96

private noncomputable def vP10_88 : Nat :=
  sevenBlock! P 4312 13 1 0 88 8 vP10_96

private theorem pP10_88 :
    Dense.pack ((P.drop 88).take 8) 4312 13 1 0 vP10_96 = vP10_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_88 : Dense.pack (P.drop 88) 4312 13 1 0 0 = vP10_88 :=
  Dense.suffix (start := 88) (count := 8) qP10_96 pP10_88

private noncomputable def vP10_80 : Nat :=
  sevenBlock! P 4312 13 1 0 80 8 vP10_88

private theorem pP10_80 :
    Dense.pack ((P.drop 80).take 8) 4312 13 1 0 vP10_88 = vP10_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_80 : Dense.pack (P.drop 80) 4312 13 1 0 0 = vP10_80 :=
  Dense.suffix (start := 80) (count := 8) qP10_88 pP10_80

private noncomputable def vP10_72 : Nat :=
  sevenBlock! P 4312 13 1 0 72 8 vP10_80

private theorem pP10_72 :
    Dense.pack ((P.drop 72).take 8) 4312 13 1 0 vP10_80 = vP10_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_72 : Dense.pack (P.drop 72) 4312 13 1 0 0 = vP10_72 :=
  Dense.suffix (start := 72) (count := 8) qP10_80 pP10_72

private noncomputable def vP10_64 : Nat :=
  sevenBlock! P 4312 13 1 0 64 8 vP10_72

private theorem pP10_64 :
    Dense.pack ((P.drop 64).take 8) 4312 13 1 0 vP10_72 = vP10_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_64 : Dense.pack (P.drop 64) 4312 13 1 0 0 = vP10_64 :=
  Dense.suffix (start := 64) (count := 8) qP10_72 pP10_64

private noncomputable def vP10_56 : Nat :=
  sevenBlock! P 4312 13 1 0 56 8 vP10_64

private theorem pP10_56 :
    Dense.pack ((P.drop 56).take 8) 4312 13 1 0 vP10_64 = vP10_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_56 : Dense.pack (P.drop 56) 4312 13 1 0 0 = vP10_56 :=
  Dense.suffix (start := 56) (count := 8) qP10_64 pP10_56

private noncomputable def vP10_48 : Nat :=
  sevenBlock! P 4312 13 1 0 48 8 vP10_56

private theorem pP10_48 :
    Dense.pack ((P.drop 48).take 8) 4312 13 1 0 vP10_56 = vP10_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_48 : Dense.pack (P.drop 48) 4312 13 1 0 0 = vP10_48 :=
  Dense.suffix (start := 48) (count := 8) qP10_56 pP10_48

private noncomputable def vP10_40 : Nat :=
  sevenBlock! P 4312 13 1 0 40 8 vP10_48

private theorem pP10_40 :
    Dense.pack ((P.drop 40).take 8) 4312 13 1 0 vP10_48 = vP10_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_40 : Dense.pack (P.drop 40) 4312 13 1 0 0 = vP10_40 :=
  Dense.suffix (start := 40) (count := 8) qP10_48 pP10_40

private noncomputable def vP10_32 : Nat :=
  sevenBlock! P 4312 13 1 0 32 8 vP10_40

private theorem pP10_32 :
    Dense.pack ((P.drop 32).take 8) 4312 13 1 0 vP10_40 = vP10_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_32 : Dense.pack (P.drop 32) 4312 13 1 0 0 = vP10_32 :=
  Dense.suffix (start := 32) (count := 8) qP10_40 pP10_32

private noncomputable def vP10_24 : Nat :=
  sevenBlock! P 4312 13 1 0 24 8 vP10_32

private theorem pP10_24 :
    Dense.pack ((P.drop 24).take 8) 4312 13 1 0 vP10_32 = vP10_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_24 : Dense.pack (P.drop 24) 4312 13 1 0 0 = vP10_24 :=
  Dense.suffix (start := 24) (count := 8) qP10_32 pP10_24

private noncomputable def vP10_16 : Nat :=
  sevenBlock! P 4312 13 1 0 16 8 vP10_24

private theorem pP10_16 :
    Dense.pack ((P.drop 16).take 8) 4312 13 1 0 vP10_24 = vP10_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_16 : Dense.pack (P.drop 16) 4312 13 1 0 0 = vP10_16 :=
  Dense.suffix (start := 16) (count := 8) qP10_24 pP10_16

private noncomputable def vP10_8 : Nat :=
  sevenBlock! P 4312 13 1 0 8 8 vP10_16

private theorem pP10_8 :
    Dense.pack ((P.drop 8).take 8) 4312 13 1 0 vP10_16 = vP10_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_8 : Dense.pack (P.drop 8) 4312 13 1 0 0 = vP10_8 :=
  Dense.suffix (start := 8) (count := 8) qP10_16 pP10_8

private noncomputable def vP10_0 : Nat :=
  sevenBlock! P 4312 13 1 0 0 8 vP10_8

private theorem pP10_0 : Dense.pack (P.take 8) 4312 13 1 0 vP10_8 = vP10_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_0 : Dense.pack P 4312 13 1 0 0 = vP10_0 :=
  Dense.first (count := 8) qP10_8 pP10_0

private noncomputable def vQ10_168 : Nat :=
  sevenBlock! Q 4312 13 1 0 168 5 0

private theorem qQ10_168 : Dense.pack (Q.drop 168) 4312 13 1 0 0 = vQ10_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ10_160 : Nat :=
  sevenBlock! Q 4312 13 1 0 160 8 vQ10_168

private theorem pQ10_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 13 1 0 vQ10_168 = vQ10_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_160 : Dense.pack (Q.drop 160) 4312 13 1 0 0 = vQ10_160 :=
  Dense.suffix (start := 160) (count := 8) qQ10_168 pQ10_160

private noncomputable def vQ10_152 : Nat :=
  sevenBlock! Q 4312 13 1 0 152 8 vQ10_160

private theorem pQ10_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 13 1 0 vQ10_160 = vQ10_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_152 : Dense.pack (Q.drop 152) 4312 13 1 0 0 = vQ10_152 :=
  Dense.suffix (start := 152) (count := 8) qQ10_160 pQ10_152

private noncomputable def vQ10_144 : Nat :=
  sevenBlock! Q 4312 13 1 0 144 8 vQ10_152

private theorem pQ10_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 13 1 0 vQ10_152 = vQ10_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_144 : Dense.pack (Q.drop 144) 4312 13 1 0 0 = vQ10_144 :=
  Dense.suffix (start := 144) (count := 8) qQ10_152 pQ10_144

private noncomputable def vQ10_136 : Nat :=
  sevenBlock! Q 4312 13 1 0 136 8 vQ10_144

private theorem pQ10_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 13 1 0 vQ10_144 = vQ10_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_136 : Dense.pack (Q.drop 136) 4312 13 1 0 0 = vQ10_136 :=
  Dense.suffix (start := 136) (count := 8) qQ10_144 pQ10_136

private noncomputable def vQ10_128 : Nat :=
  sevenBlock! Q 4312 13 1 0 128 8 vQ10_136

private theorem pQ10_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 13 1 0 vQ10_136 = vQ10_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_128 : Dense.pack (Q.drop 128) 4312 13 1 0 0 = vQ10_128 :=
  Dense.suffix (start := 128) (count := 8) qQ10_136 pQ10_128

private noncomputable def vQ10_120 : Nat :=
  sevenBlock! Q 4312 13 1 0 120 8 vQ10_128

private theorem pQ10_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 13 1 0 vQ10_128 = vQ10_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_120 : Dense.pack (Q.drop 120) 4312 13 1 0 0 = vQ10_120 :=
  Dense.suffix (start := 120) (count := 8) qQ10_128 pQ10_120

private noncomputable def vQ10_112 : Nat :=
  sevenBlock! Q 4312 13 1 0 112 8 vQ10_120

private theorem pQ10_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 13 1 0 vQ10_120 = vQ10_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_112 : Dense.pack (Q.drop 112) 4312 13 1 0 0 = vQ10_112 :=
  Dense.suffix (start := 112) (count := 8) qQ10_120 pQ10_112

private noncomputable def vQ10_104 : Nat :=
  sevenBlock! Q 4312 13 1 0 104 8 vQ10_112

private theorem pQ10_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 13 1 0 vQ10_112 = vQ10_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_104 : Dense.pack (Q.drop 104) 4312 13 1 0 0 = vQ10_104 :=
  Dense.suffix (start := 104) (count := 8) qQ10_112 pQ10_104

private noncomputable def vQ10_96 : Nat :=
  sevenBlock! Q 4312 13 1 0 96 8 vQ10_104

private theorem pQ10_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 13 1 0 vQ10_104 = vQ10_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_96 : Dense.pack (Q.drop 96) 4312 13 1 0 0 = vQ10_96 :=
  Dense.suffix (start := 96) (count := 8) qQ10_104 pQ10_96

private noncomputable def vQ10_88 : Nat :=
  sevenBlock! Q 4312 13 1 0 88 8 vQ10_96

private theorem pQ10_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 13 1 0 vQ10_96 = vQ10_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_88 : Dense.pack (Q.drop 88) 4312 13 1 0 0 = vQ10_88 :=
  Dense.suffix (start := 88) (count := 8) qQ10_96 pQ10_88

private noncomputable def vQ10_80 : Nat :=
  sevenBlock! Q 4312 13 1 0 80 8 vQ10_88

private theorem pQ10_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 13 1 0 vQ10_88 = vQ10_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_80 : Dense.pack (Q.drop 80) 4312 13 1 0 0 = vQ10_80 :=
  Dense.suffix (start := 80) (count := 8) qQ10_88 pQ10_80

private noncomputable def vQ10_72 : Nat :=
  sevenBlock! Q 4312 13 1 0 72 8 vQ10_80

private theorem pQ10_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 13 1 0 vQ10_80 = vQ10_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_72 : Dense.pack (Q.drop 72) 4312 13 1 0 0 = vQ10_72 :=
  Dense.suffix (start := 72) (count := 8) qQ10_80 pQ10_72

private noncomputable def vQ10_64 : Nat :=
  sevenBlock! Q 4312 13 1 0 64 8 vQ10_72

private theorem pQ10_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 13 1 0 vQ10_72 = vQ10_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_64 : Dense.pack (Q.drop 64) 4312 13 1 0 0 = vQ10_64 :=
  Dense.suffix (start := 64) (count := 8) qQ10_72 pQ10_64

private noncomputable def vQ10_56 : Nat :=
  sevenBlock! Q 4312 13 1 0 56 8 vQ10_64

private theorem pQ10_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 13 1 0 vQ10_64 = vQ10_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_56 : Dense.pack (Q.drop 56) 4312 13 1 0 0 = vQ10_56 :=
  Dense.suffix (start := 56) (count := 8) qQ10_64 pQ10_56

private noncomputable def vQ10_48 : Nat :=
  sevenBlock! Q 4312 13 1 0 48 8 vQ10_56

private theorem pQ10_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 13 1 0 vQ10_56 = vQ10_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_48 : Dense.pack (Q.drop 48) 4312 13 1 0 0 = vQ10_48 :=
  Dense.suffix (start := 48) (count := 8) qQ10_56 pQ10_48

private noncomputable def vQ10_40 : Nat :=
  sevenBlock! Q 4312 13 1 0 40 8 vQ10_48

private theorem pQ10_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 13 1 0 vQ10_48 = vQ10_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_40 : Dense.pack (Q.drop 40) 4312 13 1 0 0 = vQ10_40 :=
  Dense.suffix (start := 40) (count := 8) qQ10_48 pQ10_40

private noncomputable def vQ10_32 : Nat :=
  sevenBlock! Q 4312 13 1 0 32 8 vQ10_40

private theorem pQ10_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 13 1 0 vQ10_40 = vQ10_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_32 : Dense.pack (Q.drop 32) 4312 13 1 0 0 = vQ10_32 :=
  Dense.suffix (start := 32) (count := 8) qQ10_40 pQ10_32

private noncomputable def vQ10_24 : Nat :=
  sevenBlock! Q 4312 13 1 0 24 8 vQ10_32

private theorem pQ10_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 13 1 0 vQ10_32 = vQ10_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_24 : Dense.pack (Q.drop 24) 4312 13 1 0 0 = vQ10_24 :=
  Dense.suffix (start := 24) (count := 8) qQ10_32 pQ10_24

private noncomputable def vQ10_16 : Nat :=
  sevenBlock! Q 4312 13 1 0 16 8 vQ10_24

private theorem pQ10_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 13 1 0 vQ10_24 = vQ10_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_16 : Dense.pack (Q.drop 16) 4312 13 1 0 0 = vQ10_16 :=
  Dense.suffix (start := 16) (count := 8) qQ10_24 pQ10_16

private noncomputable def vQ10_8 : Nat :=
  sevenBlock! Q 4312 13 1 0 8 8 vQ10_16

private theorem pQ10_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 13 1 0 vQ10_16 = vQ10_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_8 : Dense.pack (Q.drop 8) 4312 13 1 0 0 = vQ10_8 :=
  Dense.suffix (start := 8) (count := 8) qQ10_16 pQ10_8

private theorem pQ10_0 : Dense.pack (Q.take 8) 4312 13 1 0 vQ10_8 = vP10_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_0 : Dense.pack Q 4312 13 1 0 0 = vP10_0 :=
  Dense.first (count := 8) qQ10_8 pQ10_0

theorem joinedB10 : Dense.widePack P 4312 13 1 0 0 = Dense.widePack Q 4312 13 1 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP10_0.trans qQ10_0.symm

private noncomputable def vP11_168 : Nat :=
  sevenBlock! P 4312 56 1 1 168 5 0

private theorem qP11_168 : Dense.pack (P.drop 168) 4312 56 1 1 0 = vP11_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP11_160 : Nat :=
  sevenBlock! P 4312 56 1 1 160 8 vP11_168

private theorem pP11_160 :
    Dense.pack ((P.drop 160).take 8) 4312 56 1 1 vP11_168 = vP11_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_160 : Dense.pack (P.drop 160) 4312 56 1 1 0 = vP11_160 :=
  Dense.suffix (start := 160) (count := 8) qP11_168 pP11_160

private noncomputable def vP11_152 : Nat :=
  sevenBlock! P 4312 56 1 1 152 8 vP11_160

private theorem pP11_152 :
    Dense.pack ((P.drop 152).take 8) 4312 56 1 1 vP11_160 = vP11_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_152 : Dense.pack (P.drop 152) 4312 56 1 1 0 = vP11_152 :=
  Dense.suffix (start := 152) (count := 8) qP11_160 pP11_152

private noncomputable def vP11_144 : Nat :=
  sevenBlock! P 4312 56 1 1 144 8 vP11_152

private theorem pP11_144 :
    Dense.pack ((P.drop 144).take 8) 4312 56 1 1 vP11_152 = vP11_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_144 : Dense.pack (P.drop 144) 4312 56 1 1 0 = vP11_144 :=
  Dense.suffix (start := 144) (count := 8) qP11_152 pP11_144

private noncomputable def vP11_136 : Nat :=
  sevenBlock! P 4312 56 1 1 136 8 vP11_144

private theorem pP11_136 :
    Dense.pack ((P.drop 136).take 8) 4312 56 1 1 vP11_144 = vP11_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_136 : Dense.pack (P.drop 136) 4312 56 1 1 0 = vP11_136 :=
  Dense.suffix (start := 136) (count := 8) qP11_144 pP11_136

private noncomputable def vP11_128 : Nat :=
  sevenBlock! P 4312 56 1 1 128 8 vP11_136

private theorem pP11_128 :
    Dense.pack ((P.drop 128).take 8) 4312 56 1 1 vP11_136 = vP11_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_128 : Dense.pack (P.drop 128) 4312 56 1 1 0 = vP11_128 :=
  Dense.suffix (start := 128) (count := 8) qP11_136 pP11_128

private noncomputable def vP11_120 : Nat :=
  sevenBlock! P 4312 56 1 1 120 8 vP11_128

private theorem pP11_120 :
    Dense.pack ((P.drop 120).take 8) 4312 56 1 1 vP11_128 = vP11_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_120 : Dense.pack (P.drop 120) 4312 56 1 1 0 = vP11_120 :=
  Dense.suffix (start := 120) (count := 8) qP11_128 pP11_120

private noncomputable def vP11_112 : Nat :=
  sevenBlock! P 4312 56 1 1 112 8 vP11_120

private theorem pP11_112 :
    Dense.pack ((P.drop 112).take 8) 4312 56 1 1 vP11_120 = vP11_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_112 : Dense.pack (P.drop 112) 4312 56 1 1 0 = vP11_112 :=
  Dense.suffix (start := 112) (count := 8) qP11_120 pP11_112

private noncomputable def vP11_104 : Nat :=
  sevenBlock! P 4312 56 1 1 104 8 vP11_112

private theorem pP11_104 :
    Dense.pack ((P.drop 104).take 8) 4312 56 1 1 vP11_112 = vP11_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_104 : Dense.pack (P.drop 104) 4312 56 1 1 0 = vP11_104 :=
  Dense.suffix (start := 104) (count := 8) qP11_112 pP11_104

private noncomputable def vP11_96 : Nat :=
  sevenBlock! P 4312 56 1 1 96 8 vP11_104

private theorem pP11_96 :
    Dense.pack ((P.drop 96).take 8) 4312 56 1 1 vP11_104 = vP11_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_96 : Dense.pack (P.drop 96) 4312 56 1 1 0 = vP11_96 :=
  Dense.suffix (start := 96) (count := 8) qP11_104 pP11_96

private noncomputable def vP11_88 : Nat :=
  sevenBlock! P 4312 56 1 1 88 8 vP11_96

private theorem pP11_88 :
    Dense.pack ((P.drop 88).take 8) 4312 56 1 1 vP11_96 = vP11_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_88 : Dense.pack (P.drop 88) 4312 56 1 1 0 = vP11_88 :=
  Dense.suffix (start := 88) (count := 8) qP11_96 pP11_88

private noncomputable def vP11_80 : Nat :=
  sevenBlock! P 4312 56 1 1 80 8 vP11_88

private theorem pP11_80 :
    Dense.pack ((P.drop 80).take 8) 4312 56 1 1 vP11_88 = vP11_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_80 : Dense.pack (P.drop 80) 4312 56 1 1 0 = vP11_80 :=
  Dense.suffix (start := 80) (count := 8) qP11_88 pP11_80

private noncomputable def vP11_72 : Nat :=
  sevenBlock! P 4312 56 1 1 72 8 vP11_80

private theorem pP11_72 :
    Dense.pack ((P.drop 72).take 8) 4312 56 1 1 vP11_80 = vP11_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_72 : Dense.pack (P.drop 72) 4312 56 1 1 0 = vP11_72 :=
  Dense.suffix (start := 72) (count := 8) qP11_80 pP11_72

private noncomputable def vP11_64 : Nat :=
  sevenBlock! P 4312 56 1 1 64 8 vP11_72

private theorem pP11_64 :
    Dense.pack ((P.drop 64).take 8) 4312 56 1 1 vP11_72 = vP11_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_64 : Dense.pack (P.drop 64) 4312 56 1 1 0 = vP11_64 :=
  Dense.suffix (start := 64) (count := 8) qP11_72 pP11_64

private noncomputable def vP11_56 : Nat :=
  sevenBlock! P 4312 56 1 1 56 8 vP11_64

private theorem pP11_56 :
    Dense.pack ((P.drop 56).take 8) 4312 56 1 1 vP11_64 = vP11_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_56 : Dense.pack (P.drop 56) 4312 56 1 1 0 = vP11_56 :=
  Dense.suffix (start := 56) (count := 8) qP11_64 pP11_56

private noncomputable def vP11_48 : Nat :=
  sevenBlock! P 4312 56 1 1 48 8 vP11_56

private theorem pP11_48 :
    Dense.pack ((P.drop 48).take 8) 4312 56 1 1 vP11_56 = vP11_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_48 : Dense.pack (P.drop 48) 4312 56 1 1 0 = vP11_48 :=
  Dense.suffix (start := 48) (count := 8) qP11_56 pP11_48

private noncomputable def vP11_40 : Nat :=
  sevenBlock! P 4312 56 1 1 40 8 vP11_48

private theorem pP11_40 :
    Dense.pack ((P.drop 40).take 8) 4312 56 1 1 vP11_48 = vP11_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_40 : Dense.pack (P.drop 40) 4312 56 1 1 0 = vP11_40 :=
  Dense.suffix (start := 40) (count := 8) qP11_48 pP11_40

private noncomputable def vP11_32 : Nat :=
  sevenBlock! P 4312 56 1 1 32 8 vP11_40

private theorem pP11_32 :
    Dense.pack ((P.drop 32).take 8) 4312 56 1 1 vP11_40 = vP11_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_32 : Dense.pack (P.drop 32) 4312 56 1 1 0 = vP11_32 :=
  Dense.suffix (start := 32) (count := 8) qP11_40 pP11_32

private noncomputable def vP11_24 : Nat :=
  sevenBlock! P 4312 56 1 1 24 8 vP11_32

private theorem pP11_24 :
    Dense.pack ((P.drop 24).take 8) 4312 56 1 1 vP11_32 = vP11_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_24 : Dense.pack (P.drop 24) 4312 56 1 1 0 = vP11_24 :=
  Dense.suffix (start := 24) (count := 8) qP11_32 pP11_24

private noncomputable def vP11_16 : Nat :=
  sevenBlock! P 4312 56 1 1 16 8 vP11_24

private theorem pP11_16 :
    Dense.pack ((P.drop 16).take 8) 4312 56 1 1 vP11_24 = vP11_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_16 : Dense.pack (P.drop 16) 4312 56 1 1 0 = vP11_16 :=
  Dense.suffix (start := 16) (count := 8) qP11_24 pP11_16

private noncomputable def vP11_8 : Nat :=
  sevenBlock! P 4312 56 1 1 8 8 vP11_16

private theorem pP11_8 :
    Dense.pack ((P.drop 8).take 8) 4312 56 1 1 vP11_16 = vP11_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_8 : Dense.pack (P.drop 8) 4312 56 1 1 0 = vP11_8 :=
  Dense.suffix (start := 8) (count := 8) qP11_16 pP11_8

private noncomputable def vP11_0 : Nat :=
  sevenBlock! P 4312 56 1 1 0 8 vP11_8

private theorem pP11_0 : Dense.pack (P.take 8) 4312 56 1 1 vP11_8 = vP11_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP11_0 : Dense.pack P 4312 56 1 1 0 = vP11_0 :=
  Dense.first (count := 8) qP11_8 pP11_0

private noncomputable def vQ11_168 : Nat :=
  sevenBlock! Q 4312 56 1 1 168 5 0

private theorem qQ11_168 : Dense.pack (Q.drop 168) 4312 56 1 1 0 = vQ11_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ11_160 : Nat :=
  sevenBlock! Q 4312 56 1 1 160 8 vQ11_168

private theorem pQ11_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 56 1 1 vQ11_168 = vQ11_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_160 : Dense.pack (Q.drop 160) 4312 56 1 1 0 = vQ11_160 :=
  Dense.suffix (start := 160) (count := 8) qQ11_168 pQ11_160

private noncomputable def vQ11_152 : Nat :=
  sevenBlock! Q 4312 56 1 1 152 8 vQ11_160

private theorem pQ11_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 56 1 1 vQ11_160 = vQ11_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_152 : Dense.pack (Q.drop 152) 4312 56 1 1 0 = vQ11_152 :=
  Dense.suffix (start := 152) (count := 8) qQ11_160 pQ11_152

private noncomputable def vQ11_144 : Nat :=
  sevenBlock! Q 4312 56 1 1 144 8 vQ11_152

private theorem pQ11_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 56 1 1 vQ11_152 = vQ11_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_144 : Dense.pack (Q.drop 144) 4312 56 1 1 0 = vQ11_144 :=
  Dense.suffix (start := 144) (count := 8) qQ11_152 pQ11_144

private noncomputable def vQ11_136 : Nat :=
  sevenBlock! Q 4312 56 1 1 136 8 vQ11_144

private theorem pQ11_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 56 1 1 vQ11_144 = vQ11_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_136 : Dense.pack (Q.drop 136) 4312 56 1 1 0 = vQ11_136 :=
  Dense.suffix (start := 136) (count := 8) qQ11_144 pQ11_136

private noncomputable def vQ11_128 : Nat :=
  sevenBlock! Q 4312 56 1 1 128 8 vQ11_136

private theorem pQ11_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 56 1 1 vQ11_136 = vQ11_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_128 : Dense.pack (Q.drop 128) 4312 56 1 1 0 = vQ11_128 :=
  Dense.suffix (start := 128) (count := 8) qQ11_136 pQ11_128

private noncomputable def vQ11_120 : Nat :=
  sevenBlock! Q 4312 56 1 1 120 8 vQ11_128

private theorem pQ11_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 56 1 1 vQ11_128 = vQ11_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_120 : Dense.pack (Q.drop 120) 4312 56 1 1 0 = vQ11_120 :=
  Dense.suffix (start := 120) (count := 8) qQ11_128 pQ11_120

private noncomputable def vQ11_112 : Nat :=
  sevenBlock! Q 4312 56 1 1 112 8 vQ11_120

private theorem pQ11_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 56 1 1 vQ11_120 = vQ11_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_112 : Dense.pack (Q.drop 112) 4312 56 1 1 0 = vQ11_112 :=
  Dense.suffix (start := 112) (count := 8) qQ11_120 pQ11_112

private noncomputable def vQ11_104 : Nat :=
  sevenBlock! Q 4312 56 1 1 104 8 vQ11_112

private theorem pQ11_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 56 1 1 vQ11_112 = vQ11_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_104 : Dense.pack (Q.drop 104) 4312 56 1 1 0 = vQ11_104 :=
  Dense.suffix (start := 104) (count := 8) qQ11_112 pQ11_104

private noncomputable def vQ11_96 : Nat :=
  sevenBlock! Q 4312 56 1 1 96 8 vQ11_104

private theorem pQ11_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 56 1 1 vQ11_104 = vQ11_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_96 : Dense.pack (Q.drop 96) 4312 56 1 1 0 = vQ11_96 :=
  Dense.suffix (start := 96) (count := 8) qQ11_104 pQ11_96

private noncomputable def vQ11_88 : Nat :=
  sevenBlock! Q 4312 56 1 1 88 8 vQ11_96

private theorem pQ11_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 56 1 1 vQ11_96 = vQ11_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_88 : Dense.pack (Q.drop 88) 4312 56 1 1 0 = vQ11_88 :=
  Dense.suffix (start := 88) (count := 8) qQ11_96 pQ11_88

private noncomputable def vQ11_80 : Nat :=
  sevenBlock! Q 4312 56 1 1 80 8 vQ11_88

private theorem pQ11_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 56 1 1 vQ11_88 = vQ11_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_80 : Dense.pack (Q.drop 80) 4312 56 1 1 0 = vQ11_80 :=
  Dense.suffix (start := 80) (count := 8) qQ11_88 pQ11_80

private noncomputable def vQ11_72 : Nat :=
  sevenBlock! Q 4312 56 1 1 72 8 vQ11_80

private theorem pQ11_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 56 1 1 vQ11_80 = vQ11_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_72 : Dense.pack (Q.drop 72) 4312 56 1 1 0 = vQ11_72 :=
  Dense.suffix (start := 72) (count := 8) qQ11_80 pQ11_72

private noncomputable def vQ11_64 : Nat :=
  sevenBlock! Q 4312 56 1 1 64 8 vQ11_72

private theorem pQ11_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 56 1 1 vQ11_72 = vQ11_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_64 : Dense.pack (Q.drop 64) 4312 56 1 1 0 = vQ11_64 :=
  Dense.suffix (start := 64) (count := 8) qQ11_72 pQ11_64

private noncomputable def vQ11_56 : Nat :=
  sevenBlock! Q 4312 56 1 1 56 8 vQ11_64

private theorem pQ11_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 56 1 1 vQ11_64 = vQ11_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_56 : Dense.pack (Q.drop 56) 4312 56 1 1 0 = vQ11_56 :=
  Dense.suffix (start := 56) (count := 8) qQ11_64 pQ11_56

private noncomputable def vQ11_48 : Nat :=
  sevenBlock! Q 4312 56 1 1 48 8 vQ11_56

private theorem pQ11_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 56 1 1 vQ11_56 = vQ11_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_48 : Dense.pack (Q.drop 48) 4312 56 1 1 0 = vQ11_48 :=
  Dense.suffix (start := 48) (count := 8) qQ11_56 pQ11_48

private noncomputable def vQ11_40 : Nat :=
  sevenBlock! Q 4312 56 1 1 40 8 vQ11_48

private theorem pQ11_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 56 1 1 vQ11_48 = vQ11_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_40 : Dense.pack (Q.drop 40) 4312 56 1 1 0 = vQ11_40 :=
  Dense.suffix (start := 40) (count := 8) qQ11_48 pQ11_40

private noncomputable def vQ11_32 : Nat :=
  sevenBlock! Q 4312 56 1 1 32 8 vQ11_40

private theorem pQ11_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 56 1 1 vQ11_40 = vQ11_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_32 : Dense.pack (Q.drop 32) 4312 56 1 1 0 = vQ11_32 :=
  Dense.suffix (start := 32) (count := 8) qQ11_40 pQ11_32

private noncomputable def vQ11_24 : Nat :=
  sevenBlock! Q 4312 56 1 1 24 8 vQ11_32

private theorem pQ11_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 56 1 1 vQ11_32 = vQ11_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_24 : Dense.pack (Q.drop 24) 4312 56 1 1 0 = vQ11_24 :=
  Dense.suffix (start := 24) (count := 8) qQ11_32 pQ11_24

private noncomputable def vQ11_16 : Nat :=
  sevenBlock! Q 4312 56 1 1 16 8 vQ11_24

private theorem pQ11_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 56 1 1 vQ11_24 = vQ11_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_16 : Dense.pack (Q.drop 16) 4312 56 1 1 0 = vQ11_16 :=
  Dense.suffix (start := 16) (count := 8) qQ11_24 pQ11_16

private noncomputable def vQ11_8 : Nat :=
  sevenBlock! Q 4312 56 1 1 8 8 vQ11_16

private theorem pQ11_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 56 1 1 vQ11_16 = vQ11_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_8 : Dense.pack (Q.drop 8) 4312 56 1 1 0 = vQ11_8 :=
  Dense.suffix (start := 8) (count := 8) qQ11_16 pQ11_8

private theorem pQ11_0 : Dense.pack (Q.take 8) 4312 56 1 1 vQ11_8 = vP11_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ11_0 : Dense.pack Q 4312 56 1 1 0 = vP11_0 :=
  Dense.first (count := 8) qQ11_8 pQ11_0

theorem joinedB11 : Dense.widePack P 4312 56 1 1 0 = Dense.widePack Q 4312 56 1 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP11_0.trans qQ11_0.symm

private noncomputable def vP12_168 : Nat :=
  sevenBlock! P 4312 13 1 2 168 5 0

private theorem qP12_168 : Dense.pack (P.drop 168) 4312 13 1 2 0 = vP12_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP12_160 : Nat :=
  sevenBlock! P 4312 13 1 2 160 8 vP12_168

private theorem pP12_160 :
    Dense.pack ((P.drop 160).take 8) 4312 13 1 2 vP12_168 = vP12_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_160 : Dense.pack (P.drop 160) 4312 13 1 2 0 = vP12_160 :=
  Dense.suffix (start := 160) (count := 8) qP12_168 pP12_160

private noncomputable def vP12_152 : Nat :=
  sevenBlock! P 4312 13 1 2 152 8 vP12_160

private theorem pP12_152 :
    Dense.pack ((P.drop 152).take 8) 4312 13 1 2 vP12_160 = vP12_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_152 : Dense.pack (P.drop 152) 4312 13 1 2 0 = vP12_152 :=
  Dense.suffix (start := 152) (count := 8) qP12_160 pP12_152

private noncomputable def vP12_144 : Nat :=
  sevenBlock! P 4312 13 1 2 144 8 vP12_152

private theorem pP12_144 :
    Dense.pack ((P.drop 144).take 8) 4312 13 1 2 vP12_152 = vP12_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_144 : Dense.pack (P.drop 144) 4312 13 1 2 0 = vP12_144 :=
  Dense.suffix (start := 144) (count := 8) qP12_152 pP12_144

private noncomputable def vP12_136 : Nat :=
  sevenBlock! P 4312 13 1 2 136 8 vP12_144

private theorem pP12_136 :
    Dense.pack ((P.drop 136).take 8) 4312 13 1 2 vP12_144 = vP12_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_136 : Dense.pack (P.drop 136) 4312 13 1 2 0 = vP12_136 :=
  Dense.suffix (start := 136) (count := 8) qP12_144 pP12_136

private noncomputable def vP12_128 : Nat :=
  sevenBlock! P 4312 13 1 2 128 8 vP12_136

private theorem pP12_128 :
    Dense.pack ((P.drop 128).take 8) 4312 13 1 2 vP12_136 = vP12_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_128 : Dense.pack (P.drop 128) 4312 13 1 2 0 = vP12_128 :=
  Dense.suffix (start := 128) (count := 8) qP12_136 pP12_128

private noncomputable def vP12_120 : Nat :=
  sevenBlock! P 4312 13 1 2 120 8 vP12_128

private theorem pP12_120 :
    Dense.pack ((P.drop 120).take 8) 4312 13 1 2 vP12_128 = vP12_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_120 : Dense.pack (P.drop 120) 4312 13 1 2 0 = vP12_120 :=
  Dense.suffix (start := 120) (count := 8) qP12_128 pP12_120

private noncomputable def vP12_112 : Nat :=
  sevenBlock! P 4312 13 1 2 112 8 vP12_120

private theorem pP12_112 :
    Dense.pack ((P.drop 112).take 8) 4312 13 1 2 vP12_120 = vP12_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_112 : Dense.pack (P.drop 112) 4312 13 1 2 0 = vP12_112 :=
  Dense.suffix (start := 112) (count := 8) qP12_120 pP12_112

private noncomputable def vP12_104 : Nat :=
  sevenBlock! P 4312 13 1 2 104 8 vP12_112

private theorem pP12_104 :
    Dense.pack ((P.drop 104).take 8) 4312 13 1 2 vP12_112 = vP12_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_104 : Dense.pack (P.drop 104) 4312 13 1 2 0 = vP12_104 :=
  Dense.suffix (start := 104) (count := 8) qP12_112 pP12_104

private noncomputable def vP12_96 : Nat :=
  sevenBlock! P 4312 13 1 2 96 8 vP12_104

private theorem pP12_96 :
    Dense.pack ((P.drop 96).take 8) 4312 13 1 2 vP12_104 = vP12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_96 : Dense.pack (P.drop 96) 4312 13 1 2 0 = vP12_96 :=
  Dense.suffix (start := 96) (count := 8) qP12_104 pP12_96

private noncomputable def vP12_88 : Nat :=
  sevenBlock! P 4312 13 1 2 88 8 vP12_96

private theorem pP12_88 :
    Dense.pack ((P.drop 88).take 8) 4312 13 1 2 vP12_96 = vP12_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_88 : Dense.pack (P.drop 88) 4312 13 1 2 0 = vP12_88 :=
  Dense.suffix (start := 88) (count := 8) qP12_96 pP12_88

private noncomputable def vP12_80 : Nat :=
  sevenBlock! P 4312 13 1 2 80 8 vP12_88

private theorem pP12_80 :
    Dense.pack ((P.drop 80).take 8) 4312 13 1 2 vP12_88 = vP12_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_80 : Dense.pack (P.drop 80) 4312 13 1 2 0 = vP12_80 :=
  Dense.suffix (start := 80) (count := 8) qP12_88 pP12_80

private noncomputable def vP12_72 : Nat :=
  sevenBlock! P 4312 13 1 2 72 8 vP12_80

private theorem pP12_72 :
    Dense.pack ((P.drop 72).take 8) 4312 13 1 2 vP12_80 = vP12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_72 : Dense.pack (P.drop 72) 4312 13 1 2 0 = vP12_72 :=
  Dense.suffix (start := 72) (count := 8) qP12_80 pP12_72

private noncomputable def vP12_64 : Nat :=
  sevenBlock! P 4312 13 1 2 64 8 vP12_72

private theorem pP12_64 :
    Dense.pack ((P.drop 64).take 8) 4312 13 1 2 vP12_72 = vP12_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_64 : Dense.pack (P.drop 64) 4312 13 1 2 0 = vP12_64 :=
  Dense.suffix (start := 64) (count := 8) qP12_72 pP12_64

private noncomputable def vP12_56 : Nat :=
  sevenBlock! P 4312 13 1 2 56 8 vP12_64

private theorem pP12_56 :
    Dense.pack ((P.drop 56).take 8) 4312 13 1 2 vP12_64 = vP12_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_56 : Dense.pack (P.drop 56) 4312 13 1 2 0 = vP12_56 :=
  Dense.suffix (start := 56) (count := 8) qP12_64 pP12_56

private noncomputable def vP12_48 : Nat :=
  sevenBlock! P 4312 13 1 2 48 8 vP12_56

private theorem pP12_48 :
    Dense.pack ((P.drop 48).take 8) 4312 13 1 2 vP12_56 = vP12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_48 : Dense.pack (P.drop 48) 4312 13 1 2 0 = vP12_48 :=
  Dense.suffix (start := 48) (count := 8) qP12_56 pP12_48

private noncomputable def vP12_40 : Nat :=
  sevenBlock! P 4312 13 1 2 40 8 vP12_48

private theorem pP12_40 :
    Dense.pack ((P.drop 40).take 8) 4312 13 1 2 vP12_48 = vP12_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_40 : Dense.pack (P.drop 40) 4312 13 1 2 0 = vP12_40 :=
  Dense.suffix (start := 40) (count := 8) qP12_48 pP12_40

private noncomputable def vP12_32 : Nat :=
  sevenBlock! P 4312 13 1 2 32 8 vP12_40

private theorem pP12_32 :
    Dense.pack ((P.drop 32).take 8) 4312 13 1 2 vP12_40 = vP12_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_32 : Dense.pack (P.drop 32) 4312 13 1 2 0 = vP12_32 :=
  Dense.suffix (start := 32) (count := 8) qP12_40 pP12_32

private noncomputable def vP12_24 : Nat :=
  sevenBlock! P 4312 13 1 2 24 8 vP12_32

private theorem pP12_24 :
    Dense.pack ((P.drop 24).take 8) 4312 13 1 2 vP12_32 = vP12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_24 : Dense.pack (P.drop 24) 4312 13 1 2 0 = vP12_24 :=
  Dense.suffix (start := 24) (count := 8) qP12_32 pP12_24

private noncomputable def vP12_16 : Nat :=
  sevenBlock! P 4312 13 1 2 16 8 vP12_24

private theorem pP12_16 :
    Dense.pack ((P.drop 16).take 8) 4312 13 1 2 vP12_24 = vP12_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_16 : Dense.pack (P.drop 16) 4312 13 1 2 0 = vP12_16 :=
  Dense.suffix (start := 16) (count := 8) qP12_24 pP12_16

private noncomputable def vP12_8 : Nat :=
  sevenBlock! P 4312 13 1 2 8 8 vP12_16

private theorem pP12_8 :
    Dense.pack ((P.drop 8).take 8) 4312 13 1 2 vP12_16 = vP12_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_8 : Dense.pack (P.drop 8) 4312 13 1 2 0 = vP12_8 :=
  Dense.suffix (start := 8) (count := 8) qP12_16 pP12_8

private noncomputable def vP12_0 : Nat :=
  sevenBlock! P 4312 13 1 2 0 8 vP12_8

private theorem pP12_0 : Dense.pack (P.take 8) 4312 13 1 2 vP12_8 = vP12_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_0 : Dense.pack P 4312 13 1 2 0 = vP12_0 :=
  Dense.first (count := 8) qP12_8 pP12_0

private noncomputable def vQ12_168 : Nat :=
  sevenBlock! Q 4312 13 1 2 168 5 0

private theorem qQ12_168 : Dense.pack (Q.drop 168) 4312 13 1 2 0 = vQ12_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ12_160 : Nat :=
  sevenBlock! Q 4312 13 1 2 160 8 vQ12_168

private theorem pQ12_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 13 1 2 vQ12_168 = vQ12_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_160 : Dense.pack (Q.drop 160) 4312 13 1 2 0 = vQ12_160 :=
  Dense.suffix (start := 160) (count := 8) qQ12_168 pQ12_160

private noncomputable def vQ12_152 : Nat :=
  sevenBlock! Q 4312 13 1 2 152 8 vQ12_160

private theorem pQ12_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 13 1 2 vQ12_160 = vQ12_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_152 : Dense.pack (Q.drop 152) 4312 13 1 2 0 = vQ12_152 :=
  Dense.suffix (start := 152) (count := 8) qQ12_160 pQ12_152

private noncomputable def vQ12_144 : Nat :=
  sevenBlock! Q 4312 13 1 2 144 8 vQ12_152

private theorem pQ12_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 13 1 2 vQ12_152 = vQ12_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_144 : Dense.pack (Q.drop 144) 4312 13 1 2 0 = vQ12_144 :=
  Dense.suffix (start := 144) (count := 8) qQ12_152 pQ12_144

private noncomputable def vQ12_136 : Nat :=
  sevenBlock! Q 4312 13 1 2 136 8 vQ12_144

private theorem pQ12_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 13 1 2 vQ12_144 = vQ12_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_136 : Dense.pack (Q.drop 136) 4312 13 1 2 0 = vQ12_136 :=
  Dense.suffix (start := 136) (count := 8) qQ12_144 pQ12_136

private noncomputable def vQ12_128 : Nat :=
  sevenBlock! Q 4312 13 1 2 128 8 vQ12_136

private theorem pQ12_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 13 1 2 vQ12_136 = vQ12_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_128 : Dense.pack (Q.drop 128) 4312 13 1 2 0 = vQ12_128 :=
  Dense.suffix (start := 128) (count := 8) qQ12_136 pQ12_128

private noncomputable def vQ12_120 : Nat :=
  sevenBlock! Q 4312 13 1 2 120 8 vQ12_128

private theorem pQ12_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 13 1 2 vQ12_128 = vQ12_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_120 : Dense.pack (Q.drop 120) 4312 13 1 2 0 = vQ12_120 :=
  Dense.suffix (start := 120) (count := 8) qQ12_128 pQ12_120

private noncomputable def vQ12_112 : Nat :=
  sevenBlock! Q 4312 13 1 2 112 8 vQ12_120

private theorem pQ12_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 13 1 2 vQ12_120 = vQ12_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_112 : Dense.pack (Q.drop 112) 4312 13 1 2 0 = vQ12_112 :=
  Dense.suffix (start := 112) (count := 8) qQ12_120 pQ12_112

private noncomputable def vQ12_104 : Nat :=
  sevenBlock! Q 4312 13 1 2 104 8 vQ12_112

private theorem pQ12_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 13 1 2 vQ12_112 = vQ12_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_104 : Dense.pack (Q.drop 104) 4312 13 1 2 0 = vQ12_104 :=
  Dense.suffix (start := 104) (count := 8) qQ12_112 pQ12_104

private noncomputable def vQ12_96 : Nat :=
  sevenBlock! Q 4312 13 1 2 96 8 vQ12_104

private theorem pQ12_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 13 1 2 vQ12_104 = vQ12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_96 : Dense.pack (Q.drop 96) 4312 13 1 2 0 = vQ12_96 :=
  Dense.suffix (start := 96) (count := 8) qQ12_104 pQ12_96

private noncomputable def vQ12_88 : Nat :=
  sevenBlock! Q 4312 13 1 2 88 8 vQ12_96

private theorem pQ12_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 13 1 2 vQ12_96 = vQ12_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_88 : Dense.pack (Q.drop 88) 4312 13 1 2 0 = vQ12_88 :=
  Dense.suffix (start := 88) (count := 8) qQ12_96 pQ12_88

private noncomputable def vQ12_80 : Nat :=
  sevenBlock! Q 4312 13 1 2 80 8 vQ12_88

private theorem pQ12_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 13 1 2 vQ12_88 = vQ12_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_80 : Dense.pack (Q.drop 80) 4312 13 1 2 0 = vQ12_80 :=
  Dense.suffix (start := 80) (count := 8) qQ12_88 pQ12_80

private noncomputable def vQ12_72 : Nat :=
  sevenBlock! Q 4312 13 1 2 72 8 vQ12_80

private theorem pQ12_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 13 1 2 vQ12_80 = vQ12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_72 : Dense.pack (Q.drop 72) 4312 13 1 2 0 = vQ12_72 :=
  Dense.suffix (start := 72) (count := 8) qQ12_80 pQ12_72

private noncomputable def vQ12_64 : Nat :=
  sevenBlock! Q 4312 13 1 2 64 8 vQ12_72

private theorem pQ12_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 13 1 2 vQ12_72 = vQ12_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_64 : Dense.pack (Q.drop 64) 4312 13 1 2 0 = vQ12_64 :=
  Dense.suffix (start := 64) (count := 8) qQ12_72 pQ12_64

private noncomputable def vQ12_56 : Nat :=
  sevenBlock! Q 4312 13 1 2 56 8 vQ12_64

private theorem pQ12_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 13 1 2 vQ12_64 = vQ12_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_56 : Dense.pack (Q.drop 56) 4312 13 1 2 0 = vQ12_56 :=
  Dense.suffix (start := 56) (count := 8) qQ12_64 pQ12_56

private noncomputable def vQ12_48 : Nat :=
  sevenBlock! Q 4312 13 1 2 48 8 vQ12_56

private theorem pQ12_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 13 1 2 vQ12_56 = vQ12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_48 : Dense.pack (Q.drop 48) 4312 13 1 2 0 = vQ12_48 :=
  Dense.suffix (start := 48) (count := 8) qQ12_56 pQ12_48

private noncomputable def vQ12_40 : Nat :=
  sevenBlock! Q 4312 13 1 2 40 8 vQ12_48

private theorem pQ12_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 13 1 2 vQ12_48 = vQ12_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_40 : Dense.pack (Q.drop 40) 4312 13 1 2 0 = vQ12_40 :=
  Dense.suffix (start := 40) (count := 8) qQ12_48 pQ12_40

private noncomputable def vQ12_32 : Nat :=
  sevenBlock! Q 4312 13 1 2 32 8 vQ12_40

private theorem pQ12_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 13 1 2 vQ12_40 = vQ12_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_32 : Dense.pack (Q.drop 32) 4312 13 1 2 0 = vQ12_32 :=
  Dense.suffix (start := 32) (count := 8) qQ12_40 pQ12_32

private noncomputable def vQ12_24 : Nat :=
  sevenBlock! Q 4312 13 1 2 24 8 vQ12_32

private theorem pQ12_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 13 1 2 vQ12_32 = vQ12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_24 : Dense.pack (Q.drop 24) 4312 13 1 2 0 = vQ12_24 :=
  Dense.suffix (start := 24) (count := 8) qQ12_32 pQ12_24

private noncomputable def vQ12_16 : Nat :=
  sevenBlock! Q 4312 13 1 2 16 8 vQ12_24

private theorem pQ12_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 13 1 2 vQ12_24 = vQ12_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_16 : Dense.pack (Q.drop 16) 4312 13 1 2 0 = vQ12_16 :=
  Dense.suffix (start := 16) (count := 8) qQ12_24 pQ12_16

private noncomputable def vQ12_8 : Nat :=
  sevenBlock! Q 4312 13 1 2 8 8 vQ12_16

private theorem pQ12_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 13 1 2 vQ12_16 = vQ12_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_8 : Dense.pack (Q.drop 8) 4312 13 1 2 0 = vQ12_8 :=
  Dense.suffix (start := 8) (count := 8) qQ12_16 pQ12_8

private theorem pQ12_0 : Dense.pack (Q.take 8) 4312 13 1 2 vQ12_8 = vP12_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_0 : Dense.pack Q 4312 13 1 2 0 = vP12_0 :=
  Dense.first (count := 8) qQ12_8 pQ12_0

theorem joinedB12 : Dense.widePack P 4312 13 1 2 0 = Dense.widePack Q 4312 13 1 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP12_0.trans qQ12_0.symm

private noncomputable def vP13_168 : Nat :=
  sevenBlock! P 4312 37 1 3 168 5 0

private theorem qP13_168 : Dense.pack (P.drop 168) 4312 37 1 3 0 = vP13_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP13_160 : Nat :=
  sevenBlock! P 4312 37 1 3 160 8 vP13_168

private theorem pP13_160 :
    Dense.pack ((P.drop 160).take 8) 4312 37 1 3 vP13_168 = vP13_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_160 : Dense.pack (P.drop 160) 4312 37 1 3 0 = vP13_160 :=
  Dense.suffix (start := 160) (count := 8) qP13_168 pP13_160

private noncomputable def vP13_152 : Nat :=
  sevenBlock! P 4312 37 1 3 152 8 vP13_160

private theorem pP13_152 :
    Dense.pack ((P.drop 152).take 8) 4312 37 1 3 vP13_160 = vP13_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_152 : Dense.pack (P.drop 152) 4312 37 1 3 0 = vP13_152 :=
  Dense.suffix (start := 152) (count := 8) qP13_160 pP13_152

private noncomputable def vP13_144 : Nat :=
  sevenBlock! P 4312 37 1 3 144 8 vP13_152

private theorem pP13_144 :
    Dense.pack ((P.drop 144).take 8) 4312 37 1 3 vP13_152 = vP13_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_144 : Dense.pack (P.drop 144) 4312 37 1 3 0 = vP13_144 :=
  Dense.suffix (start := 144) (count := 8) qP13_152 pP13_144

private noncomputable def vP13_136 : Nat :=
  sevenBlock! P 4312 37 1 3 136 8 vP13_144

private theorem pP13_136 :
    Dense.pack ((P.drop 136).take 8) 4312 37 1 3 vP13_144 = vP13_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_136 : Dense.pack (P.drop 136) 4312 37 1 3 0 = vP13_136 :=
  Dense.suffix (start := 136) (count := 8) qP13_144 pP13_136

private noncomputable def vP13_128 : Nat :=
  sevenBlock! P 4312 37 1 3 128 8 vP13_136

private theorem pP13_128 :
    Dense.pack ((P.drop 128).take 8) 4312 37 1 3 vP13_136 = vP13_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_128 : Dense.pack (P.drop 128) 4312 37 1 3 0 = vP13_128 :=
  Dense.suffix (start := 128) (count := 8) qP13_136 pP13_128

private noncomputable def vP13_120 : Nat :=
  sevenBlock! P 4312 37 1 3 120 8 vP13_128

private theorem pP13_120 :
    Dense.pack ((P.drop 120).take 8) 4312 37 1 3 vP13_128 = vP13_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_120 : Dense.pack (P.drop 120) 4312 37 1 3 0 = vP13_120 :=
  Dense.suffix (start := 120) (count := 8) qP13_128 pP13_120

private noncomputable def vP13_112 : Nat :=
  sevenBlock! P 4312 37 1 3 112 8 vP13_120

private theorem pP13_112 :
    Dense.pack ((P.drop 112).take 8) 4312 37 1 3 vP13_120 = vP13_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_112 : Dense.pack (P.drop 112) 4312 37 1 3 0 = vP13_112 :=
  Dense.suffix (start := 112) (count := 8) qP13_120 pP13_112

private noncomputable def vP13_104 : Nat :=
  sevenBlock! P 4312 37 1 3 104 8 vP13_112

private theorem pP13_104 :
    Dense.pack ((P.drop 104).take 8) 4312 37 1 3 vP13_112 = vP13_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_104 : Dense.pack (P.drop 104) 4312 37 1 3 0 = vP13_104 :=
  Dense.suffix (start := 104) (count := 8) qP13_112 pP13_104

private noncomputable def vP13_96 : Nat :=
  sevenBlock! P 4312 37 1 3 96 8 vP13_104

private theorem pP13_96 :
    Dense.pack ((P.drop 96).take 8) 4312 37 1 3 vP13_104 = vP13_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_96 : Dense.pack (P.drop 96) 4312 37 1 3 0 = vP13_96 :=
  Dense.suffix (start := 96) (count := 8) qP13_104 pP13_96

private noncomputable def vP13_88 : Nat :=
  sevenBlock! P 4312 37 1 3 88 8 vP13_96

private theorem pP13_88 :
    Dense.pack ((P.drop 88).take 8) 4312 37 1 3 vP13_96 = vP13_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_88 : Dense.pack (P.drop 88) 4312 37 1 3 0 = vP13_88 :=
  Dense.suffix (start := 88) (count := 8) qP13_96 pP13_88

private noncomputable def vP13_80 : Nat :=
  sevenBlock! P 4312 37 1 3 80 8 vP13_88

private theorem pP13_80 :
    Dense.pack ((P.drop 80).take 8) 4312 37 1 3 vP13_88 = vP13_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_80 : Dense.pack (P.drop 80) 4312 37 1 3 0 = vP13_80 :=
  Dense.suffix (start := 80) (count := 8) qP13_88 pP13_80

private noncomputable def vP13_72 : Nat :=
  sevenBlock! P 4312 37 1 3 72 8 vP13_80

private theorem pP13_72 :
    Dense.pack ((P.drop 72).take 8) 4312 37 1 3 vP13_80 = vP13_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_72 : Dense.pack (P.drop 72) 4312 37 1 3 0 = vP13_72 :=
  Dense.suffix (start := 72) (count := 8) qP13_80 pP13_72

private noncomputable def vP13_64 : Nat :=
  sevenBlock! P 4312 37 1 3 64 8 vP13_72

private theorem pP13_64 :
    Dense.pack ((P.drop 64).take 8) 4312 37 1 3 vP13_72 = vP13_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_64 : Dense.pack (P.drop 64) 4312 37 1 3 0 = vP13_64 :=
  Dense.suffix (start := 64) (count := 8) qP13_72 pP13_64

private noncomputable def vP13_56 : Nat :=
  sevenBlock! P 4312 37 1 3 56 8 vP13_64

private theorem pP13_56 :
    Dense.pack ((P.drop 56).take 8) 4312 37 1 3 vP13_64 = vP13_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_56 : Dense.pack (P.drop 56) 4312 37 1 3 0 = vP13_56 :=
  Dense.suffix (start := 56) (count := 8) qP13_64 pP13_56

private noncomputable def vP13_48 : Nat :=
  sevenBlock! P 4312 37 1 3 48 8 vP13_56

private theorem pP13_48 :
    Dense.pack ((P.drop 48).take 8) 4312 37 1 3 vP13_56 = vP13_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_48 : Dense.pack (P.drop 48) 4312 37 1 3 0 = vP13_48 :=
  Dense.suffix (start := 48) (count := 8) qP13_56 pP13_48

private noncomputable def vP13_40 : Nat :=
  sevenBlock! P 4312 37 1 3 40 8 vP13_48

private theorem pP13_40 :
    Dense.pack ((P.drop 40).take 8) 4312 37 1 3 vP13_48 = vP13_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_40 : Dense.pack (P.drop 40) 4312 37 1 3 0 = vP13_40 :=
  Dense.suffix (start := 40) (count := 8) qP13_48 pP13_40

private noncomputable def vP13_32 : Nat :=
  sevenBlock! P 4312 37 1 3 32 8 vP13_40

private theorem pP13_32 :
    Dense.pack ((P.drop 32).take 8) 4312 37 1 3 vP13_40 = vP13_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_32 : Dense.pack (P.drop 32) 4312 37 1 3 0 = vP13_32 :=
  Dense.suffix (start := 32) (count := 8) qP13_40 pP13_32

private noncomputable def vP13_24 : Nat :=
  sevenBlock! P 4312 37 1 3 24 8 vP13_32

private theorem pP13_24 :
    Dense.pack ((P.drop 24).take 8) 4312 37 1 3 vP13_32 = vP13_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_24 : Dense.pack (P.drop 24) 4312 37 1 3 0 = vP13_24 :=
  Dense.suffix (start := 24) (count := 8) qP13_32 pP13_24

private noncomputable def vP13_16 : Nat :=
  sevenBlock! P 4312 37 1 3 16 8 vP13_24

private theorem pP13_16 :
    Dense.pack ((P.drop 16).take 8) 4312 37 1 3 vP13_24 = vP13_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_16 : Dense.pack (P.drop 16) 4312 37 1 3 0 = vP13_16 :=
  Dense.suffix (start := 16) (count := 8) qP13_24 pP13_16

private noncomputable def vP13_8 : Nat :=
  sevenBlock! P 4312 37 1 3 8 8 vP13_16

private theorem pP13_8 :
    Dense.pack ((P.drop 8).take 8) 4312 37 1 3 vP13_16 = vP13_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_8 : Dense.pack (P.drop 8) 4312 37 1 3 0 = vP13_8 :=
  Dense.suffix (start := 8) (count := 8) qP13_16 pP13_8

private noncomputable def vP13_0 : Nat :=
  sevenBlock! P 4312 37 1 3 0 8 vP13_8

private theorem pP13_0 : Dense.pack (P.take 8) 4312 37 1 3 vP13_8 = vP13_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_0 : Dense.pack P 4312 37 1 3 0 = vP13_0 :=
  Dense.first (count := 8) qP13_8 pP13_0

private noncomputable def vQ13_168 : Nat :=
  sevenBlock! Q 4312 37 1 3 168 5 0

private theorem qQ13_168 : Dense.pack (Q.drop 168) 4312 37 1 3 0 = vQ13_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ13_160 : Nat :=
  sevenBlock! Q 4312 37 1 3 160 8 vQ13_168

private theorem pQ13_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 37 1 3 vQ13_168 = vQ13_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_160 : Dense.pack (Q.drop 160) 4312 37 1 3 0 = vQ13_160 :=
  Dense.suffix (start := 160) (count := 8) qQ13_168 pQ13_160

private noncomputable def vQ13_152 : Nat :=
  sevenBlock! Q 4312 37 1 3 152 8 vQ13_160

private theorem pQ13_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 37 1 3 vQ13_160 = vQ13_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_152 : Dense.pack (Q.drop 152) 4312 37 1 3 0 = vQ13_152 :=
  Dense.suffix (start := 152) (count := 8) qQ13_160 pQ13_152

private noncomputable def vQ13_144 : Nat :=
  sevenBlock! Q 4312 37 1 3 144 8 vQ13_152

private theorem pQ13_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 37 1 3 vQ13_152 = vQ13_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_144 : Dense.pack (Q.drop 144) 4312 37 1 3 0 = vQ13_144 :=
  Dense.suffix (start := 144) (count := 8) qQ13_152 pQ13_144

private noncomputable def vQ13_136 : Nat :=
  sevenBlock! Q 4312 37 1 3 136 8 vQ13_144

private theorem pQ13_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 37 1 3 vQ13_144 = vQ13_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_136 : Dense.pack (Q.drop 136) 4312 37 1 3 0 = vQ13_136 :=
  Dense.suffix (start := 136) (count := 8) qQ13_144 pQ13_136

private noncomputable def vQ13_128 : Nat :=
  sevenBlock! Q 4312 37 1 3 128 8 vQ13_136

private theorem pQ13_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 37 1 3 vQ13_136 = vQ13_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_128 : Dense.pack (Q.drop 128) 4312 37 1 3 0 = vQ13_128 :=
  Dense.suffix (start := 128) (count := 8) qQ13_136 pQ13_128

private noncomputable def vQ13_120 : Nat :=
  sevenBlock! Q 4312 37 1 3 120 8 vQ13_128

private theorem pQ13_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 37 1 3 vQ13_128 = vQ13_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_120 : Dense.pack (Q.drop 120) 4312 37 1 3 0 = vQ13_120 :=
  Dense.suffix (start := 120) (count := 8) qQ13_128 pQ13_120

private noncomputable def vQ13_112 : Nat :=
  sevenBlock! Q 4312 37 1 3 112 8 vQ13_120

private theorem pQ13_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 37 1 3 vQ13_120 = vQ13_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_112 : Dense.pack (Q.drop 112) 4312 37 1 3 0 = vQ13_112 :=
  Dense.suffix (start := 112) (count := 8) qQ13_120 pQ13_112

private noncomputable def vQ13_104 : Nat :=
  sevenBlock! Q 4312 37 1 3 104 8 vQ13_112

private theorem pQ13_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 37 1 3 vQ13_112 = vQ13_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_104 : Dense.pack (Q.drop 104) 4312 37 1 3 0 = vQ13_104 :=
  Dense.suffix (start := 104) (count := 8) qQ13_112 pQ13_104

private noncomputable def vQ13_96 : Nat :=
  sevenBlock! Q 4312 37 1 3 96 8 vQ13_104

private theorem pQ13_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 37 1 3 vQ13_104 = vQ13_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_96 : Dense.pack (Q.drop 96) 4312 37 1 3 0 = vQ13_96 :=
  Dense.suffix (start := 96) (count := 8) qQ13_104 pQ13_96

private noncomputable def vQ13_88 : Nat :=
  sevenBlock! Q 4312 37 1 3 88 8 vQ13_96

private theorem pQ13_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 37 1 3 vQ13_96 = vQ13_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_88 : Dense.pack (Q.drop 88) 4312 37 1 3 0 = vQ13_88 :=
  Dense.suffix (start := 88) (count := 8) qQ13_96 pQ13_88

private noncomputable def vQ13_80 : Nat :=
  sevenBlock! Q 4312 37 1 3 80 8 vQ13_88

private theorem pQ13_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 37 1 3 vQ13_88 = vQ13_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_80 : Dense.pack (Q.drop 80) 4312 37 1 3 0 = vQ13_80 :=
  Dense.suffix (start := 80) (count := 8) qQ13_88 pQ13_80

private noncomputable def vQ13_72 : Nat :=
  sevenBlock! Q 4312 37 1 3 72 8 vQ13_80

private theorem pQ13_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 37 1 3 vQ13_80 = vQ13_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_72 : Dense.pack (Q.drop 72) 4312 37 1 3 0 = vQ13_72 :=
  Dense.suffix (start := 72) (count := 8) qQ13_80 pQ13_72

private noncomputable def vQ13_64 : Nat :=
  sevenBlock! Q 4312 37 1 3 64 8 vQ13_72

private theorem pQ13_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 37 1 3 vQ13_72 = vQ13_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_64 : Dense.pack (Q.drop 64) 4312 37 1 3 0 = vQ13_64 :=
  Dense.suffix (start := 64) (count := 8) qQ13_72 pQ13_64

private noncomputable def vQ13_56 : Nat :=
  sevenBlock! Q 4312 37 1 3 56 8 vQ13_64

private theorem pQ13_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 37 1 3 vQ13_64 = vQ13_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_56 : Dense.pack (Q.drop 56) 4312 37 1 3 0 = vQ13_56 :=
  Dense.suffix (start := 56) (count := 8) qQ13_64 pQ13_56

private noncomputable def vQ13_48 : Nat :=
  sevenBlock! Q 4312 37 1 3 48 8 vQ13_56

private theorem pQ13_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 37 1 3 vQ13_56 = vQ13_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_48 : Dense.pack (Q.drop 48) 4312 37 1 3 0 = vQ13_48 :=
  Dense.suffix (start := 48) (count := 8) qQ13_56 pQ13_48

private noncomputable def vQ13_40 : Nat :=
  sevenBlock! Q 4312 37 1 3 40 8 vQ13_48

private theorem pQ13_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 37 1 3 vQ13_48 = vQ13_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_40 : Dense.pack (Q.drop 40) 4312 37 1 3 0 = vQ13_40 :=
  Dense.suffix (start := 40) (count := 8) qQ13_48 pQ13_40

private noncomputable def vQ13_32 : Nat :=
  sevenBlock! Q 4312 37 1 3 32 8 vQ13_40

private theorem pQ13_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 37 1 3 vQ13_40 = vQ13_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_32 : Dense.pack (Q.drop 32) 4312 37 1 3 0 = vQ13_32 :=
  Dense.suffix (start := 32) (count := 8) qQ13_40 pQ13_32

private noncomputable def vQ13_24 : Nat :=
  sevenBlock! Q 4312 37 1 3 24 8 vQ13_32

private theorem pQ13_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 37 1 3 vQ13_32 = vQ13_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_24 : Dense.pack (Q.drop 24) 4312 37 1 3 0 = vQ13_24 :=
  Dense.suffix (start := 24) (count := 8) qQ13_32 pQ13_24

private noncomputable def vQ13_16 : Nat :=
  sevenBlock! Q 4312 37 1 3 16 8 vQ13_24

private theorem pQ13_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 37 1 3 vQ13_24 = vQ13_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_16 : Dense.pack (Q.drop 16) 4312 37 1 3 0 = vQ13_16 :=
  Dense.suffix (start := 16) (count := 8) qQ13_24 pQ13_16

private noncomputable def vQ13_8 : Nat :=
  sevenBlock! Q 4312 37 1 3 8 8 vQ13_16

private theorem pQ13_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 37 1 3 vQ13_16 = vQ13_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_8 : Dense.pack (Q.drop 8) 4312 37 1 3 0 = vQ13_8 :=
  Dense.suffix (start := 8) (count := 8) qQ13_16 pQ13_8

private theorem pQ13_0 : Dense.pack (Q.take 8) 4312 37 1 3 vQ13_8 = vP13_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_0 : Dense.pack Q 4312 37 1 3 0 = vP13_0 :=
  Dense.first (count := 8) qQ13_8 pQ13_0

theorem joinedB13 : Dense.widePack P 4312 37 1 3 0 = Dense.widePack Q 4312 37 1 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP13_0.trans qQ13_0.symm

private noncomputable def vP14_168 : Nat :=
  sevenBlock! P 4312 15 1 4 168 5 0

private theorem qP14_168 : Dense.pack (P.drop 168) 4312 15 1 4 0 = vP14_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP14_160 : Nat :=
  sevenBlock! P 4312 15 1 4 160 8 vP14_168

private theorem pP14_160 :
    Dense.pack ((P.drop 160).take 8) 4312 15 1 4 vP14_168 = vP14_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_160 : Dense.pack (P.drop 160) 4312 15 1 4 0 = vP14_160 :=
  Dense.suffix (start := 160) (count := 8) qP14_168 pP14_160

private noncomputable def vP14_152 : Nat :=
  sevenBlock! P 4312 15 1 4 152 8 vP14_160

private theorem pP14_152 :
    Dense.pack ((P.drop 152).take 8) 4312 15 1 4 vP14_160 = vP14_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_152 : Dense.pack (P.drop 152) 4312 15 1 4 0 = vP14_152 :=
  Dense.suffix (start := 152) (count := 8) qP14_160 pP14_152

private noncomputable def vP14_144 : Nat :=
  sevenBlock! P 4312 15 1 4 144 8 vP14_152

private theorem pP14_144 :
    Dense.pack ((P.drop 144).take 8) 4312 15 1 4 vP14_152 = vP14_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_144 : Dense.pack (P.drop 144) 4312 15 1 4 0 = vP14_144 :=
  Dense.suffix (start := 144) (count := 8) qP14_152 pP14_144

private noncomputable def vP14_136 : Nat :=
  sevenBlock! P 4312 15 1 4 136 8 vP14_144

private theorem pP14_136 :
    Dense.pack ((P.drop 136).take 8) 4312 15 1 4 vP14_144 = vP14_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_136 : Dense.pack (P.drop 136) 4312 15 1 4 0 = vP14_136 :=
  Dense.suffix (start := 136) (count := 8) qP14_144 pP14_136

private noncomputable def vP14_128 : Nat :=
  sevenBlock! P 4312 15 1 4 128 8 vP14_136

private theorem pP14_128 :
    Dense.pack ((P.drop 128).take 8) 4312 15 1 4 vP14_136 = vP14_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_128 : Dense.pack (P.drop 128) 4312 15 1 4 0 = vP14_128 :=
  Dense.suffix (start := 128) (count := 8) qP14_136 pP14_128

private noncomputable def vP14_120 : Nat :=
  sevenBlock! P 4312 15 1 4 120 8 vP14_128

private theorem pP14_120 :
    Dense.pack ((P.drop 120).take 8) 4312 15 1 4 vP14_128 = vP14_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_120 : Dense.pack (P.drop 120) 4312 15 1 4 0 = vP14_120 :=
  Dense.suffix (start := 120) (count := 8) qP14_128 pP14_120

private noncomputable def vP14_112 : Nat :=
  sevenBlock! P 4312 15 1 4 112 8 vP14_120

private theorem pP14_112 :
    Dense.pack ((P.drop 112).take 8) 4312 15 1 4 vP14_120 = vP14_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_112 : Dense.pack (P.drop 112) 4312 15 1 4 0 = vP14_112 :=
  Dense.suffix (start := 112) (count := 8) qP14_120 pP14_112

private noncomputable def vP14_104 : Nat :=
  sevenBlock! P 4312 15 1 4 104 8 vP14_112

private theorem pP14_104 :
    Dense.pack ((P.drop 104).take 8) 4312 15 1 4 vP14_112 = vP14_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_104 : Dense.pack (P.drop 104) 4312 15 1 4 0 = vP14_104 :=
  Dense.suffix (start := 104) (count := 8) qP14_112 pP14_104

private noncomputable def vP14_96 : Nat :=
  sevenBlock! P 4312 15 1 4 96 8 vP14_104

private theorem pP14_96 :
    Dense.pack ((P.drop 96).take 8) 4312 15 1 4 vP14_104 = vP14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_96 : Dense.pack (P.drop 96) 4312 15 1 4 0 = vP14_96 :=
  Dense.suffix (start := 96) (count := 8) qP14_104 pP14_96

private noncomputable def vP14_88 : Nat :=
  sevenBlock! P 4312 15 1 4 88 8 vP14_96

private theorem pP14_88 :
    Dense.pack ((P.drop 88).take 8) 4312 15 1 4 vP14_96 = vP14_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_88 : Dense.pack (P.drop 88) 4312 15 1 4 0 = vP14_88 :=
  Dense.suffix (start := 88) (count := 8) qP14_96 pP14_88

private noncomputable def vP14_80 : Nat :=
  sevenBlock! P 4312 15 1 4 80 8 vP14_88

private theorem pP14_80 :
    Dense.pack ((P.drop 80).take 8) 4312 15 1 4 vP14_88 = vP14_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_80 : Dense.pack (P.drop 80) 4312 15 1 4 0 = vP14_80 :=
  Dense.suffix (start := 80) (count := 8) qP14_88 pP14_80

private noncomputable def vP14_72 : Nat :=
  sevenBlock! P 4312 15 1 4 72 8 vP14_80

private theorem pP14_72 :
    Dense.pack ((P.drop 72).take 8) 4312 15 1 4 vP14_80 = vP14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_72 : Dense.pack (P.drop 72) 4312 15 1 4 0 = vP14_72 :=
  Dense.suffix (start := 72) (count := 8) qP14_80 pP14_72

private noncomputable def vP14_64 : Nat :=
  sevenBlock! P 4312 15 1 4 64 8 vP14_72

private theorem pP14_64 :
    Dense.pack ((P.drop 64).take 8) 4312 15 1 4 vP14_72 = vP14_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_64 : Dense.pack (P.drop 64) 4312 15 1 4 0 = vP14_64 :=
  Dense.suffix (start := 64) (count := 8) qP14_72 pP14_64

private noncomputable def vP14_56 : Nat :=
  sevenBlock! P 4312 15 1 4 56 8 vP14_64

private theorem pP14_56 :
    Dense.pack ((P.drop 56).take 8) 4312 15 1 4 vP14_64 = vP14_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_56 : Dense.pack (P.drop 56) 4312 15 1 4 0 = vP14_56 :=
  Dense.suffix (start := 56) (count := 8) qP14_64 pP14_56

private noncomputable def vP14_48 : Nat :=
  sevenBlock! P 4312 15 1 4 48 8 vP14_56

private theorem pP14_48 :
    Dense.pack ((P.drop 48).take 8) 4312 15 1 4 vP14_56 = vP14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_48 : Dense.pack (P.drop 48) 4312 15 1 4 0 = vP14_48 :=
  Dense.suffix (start := 48) (count := 8) qP14_56 pP14_48

private noncomputable def vP14_40 : Nat :=
  sevenBlock! P 4312 15 1 4 40 8 vP14_48

private theorem pP14_40 :
    Dense.pack ((P.drop 40).take 8) 4312 15 1 4 vP14_48 = vP14_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_40 : Dense.pack (P.drop 40) 4312 15 1 4 0 = vP14_40 :=
  Dense.suffix (start := 40) (count := 8) qP14_48 pP14_40

private noncomputable def vP14_32 : Nat :=
  sevenBlock! P 4312 15 1 4 32 8 vP14_40

private theorem pP14_32 :
    Dense.pack ((P.drop 32).take 8) 4312 15 1 4 vP14_40 = vP14_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_32 : Dense.pack (P.drop 32) 4312 15 1 4 0 = vP14_32 :=
  Dense.suffix (start := 32) (count := 8) qP14_40 pP14_32

private noncomputable def vP14_24 : Nat :=
  sevenBlock! P 4312 15 1 4 24 8 vP14_32

private theorem pP14_24 :
    Dense.pack ((P.drop 24).take 8) 4312 15 1 4 vP14_32 = vP14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_24 : Dense.pack (P.drop 24) 4312 15 1 4 0 = vP14_24 :=
  Dense.suffix (start := 24) (count := 8) qP14_32 pP14_24

private noncomputable def vP14_16 : Nat :=
  sevenBlock! P 4312 15 1 4 16 8 vP14_24

private theorem pP14_16 :
    Dense.pack ((P.drop 16).take 8) 4312 15 1 4 vP14_24 = vP14_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_16 : Dense.pack (P.drop 16) 4312 15 1 4 0 = vP14_16 :=
  Dense.suffix (start := 16) (count := 8) qP14_24 pP14_16

private noncomputable def vP14_8 : Nat :=
  sevenBlock! P 4312 15 1 4 8 8 vP14_16

private theorem pP14_8 :
    Dense.pack ((P.drop 8).take 8) 4312 15 1 4 vP14_16 = vP14_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_8 : Dense.pack (P.drop 8) 4312 15 1 4 0 = vP14_8 :=
  Dense.suffix (start := 8) (count := 8) qP14_16 pP14_8

private noncomputable def vP14_0 : Nat :=
  sevenBlock! P 4312 15 1 4 0 8 vP14_8

private theorem pP14_0 : Dense.pack (P.take 8) 4312 15 1 4 vP14_8 = vP14_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_0 : Dense.pack P 4312 15 1 4 0 = vP14_0 :=
  Dense.first (count := 8) qP14_8 pP14_0

private noncomputable def vQ14_168 : Nat :=
  sevenBlock! Q 4312 15 1 4 168 5 0

private theorem qQ14_168 : Dense.pack (Q.drop 168) 4312 15 1 4 0 = vQ14_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ14_160 : Nat :=
  sevenBlock! Q 4312 15 1 4 160 8 vQ14_168

private theorem pQ14_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 15 1 4 vQ14_168 = vQ14_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_160 : Dense.pack (Q.drop 160) 4312 15 1 4 0 = vQ14_160 :=
  Dense.suffix (start := 160) (count := 8) qQ14_168 pQ14_160

private noncomputable def vQ14_152 : Nat :=
  sevenBlock! Q 4312 15 1 4 152 8 vQ14_160

private theorem pQ14_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 15 1 4 vQ14_160 = vQ14_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_152 : Dense.pack (Q.drop 152) 4312 15 1 4 0 = vQ14_152 :=
  Dense.suffix (start := 152) (count := 8) qQ14_160 pQ14_152

private noncomputable def vQ14_144 : Nat :=
  sevenBlock! Q 4312 15 1 4 144 8 vQ14_152

private theorem pQ14_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 15 1 4 vQ14_152 = vQ14_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_144 : Dense.pack (Q.drop 144) 4312 15 1 4 0 = vQ14_144 :=
  Dense.suffix (start := 144) (count := 8) qQ14_152 pQ14_144

private noncomputable def vQ14_136 : Nat :=
  sevenBlock! Q 4312 15 1 4 136 8 vQ14_144

private theorem pQ14_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 15 1 4 vQ14_144 = vQ14_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_136 : Dense.pack (Q.drop 136) 4312 15 1 4 0 = vQ14_136 :=
  Dense.suffix (start := 136) (count := 8) qQ14_144 pQ14_136

private noncomputable def vQ14_128 : Nat :=
  sevenBlock! Q 4312 15 1 4 128 8 vQ14_136

private theorem pQ14_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 15 1 4 vQ14_136 = vQ14_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_128 : Dense.pack (Q.drop 128) 4312 15 1 4 0 = vQ14_128 :=
  Dense.suffix (start := 128) (count := 8) qQ14_136 pQ14_128

private noncomputable def vQ14_120 : Nat :=
  sevenBlock! Q 4312 15 1 4 120 8 vQ14_128

private theorem pQ14_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 15 1 4 vQ14_128 = vQ14_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_120 : Dense.pack (Q.drop 120) 4312 15 1 4 0 = vQ14_120 :=
  Dense.suffix (start := 120) (count := 8) qQ14_128 pQ14_120

private noncomputable def vQ14_112 : Nat :=
  sevenBlock! Q 4312 15 1 4 112 8 vQ14_120

private theorem pQ14_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 15 1 4 vQ14_120 = vQ14_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_112 : Dense.pack (Q.drop 112) 4312 15 1 4 0 = vQ14_112 :=
  Dense.suffix (start := 112) (count := 8) qQ14_120 pQ14_112

private noncomputable def vQ14_104 : Nat :=
  sevenBlock! Q 4312 15 1 4 104 8 vQ14_112

private theorem pQ14_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 15 1 4 vQ14_112 = vQ14_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_104 : Dense.pack (Q.drop 104) 4312 15 1 4 0 = vQ14_104 :=
  Dense.suffix (start := 104) (count := 8) qQ14_112 pQ14_104

private noncomputable def vQ14_96 : Nat :=
  sevenBlock! Q 4312 15 1 4 96 8 vQ14_104

private theorem pQ14_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 15 1 4 vQ14_104 = vQ14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_96 : Dense.pack (Q.drop 96) 4312 15 1 4 0 = vQ14_96 :=
  Dense.suffix (start := 96) (count := 8) qQ14_104 pQ14_96

private noncomputable def vQ14_88 : Nat :=
  sevenBlock! Q 4312 15 1 4 88 8 vQ14_96

private theorem pQ14_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 15 1 4 vQ14_96 = vQ14_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_88 : Dense.pack (Q.drop 88) 4312 15 1 4 0 = vQ14_88 :=
  Dense.suffix (start := 88) (count := 8) qQ14_96 pQ14_88

private noncomputable def vQ14_80 : Nat :=
  sevenBlock! Q 4312 15 1 4 80 8 vQ14_88

private theorem pQ14_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 15 1 4 vQ14_88 = vQ14_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_80 : Dense.pack (Q.drop 80) 4312 15 1 4 0 = vQ14_80 :=
  Dense.suffix (start := 80) (count := 8) qQ14_88 pQ14_80

private noncomputable def vQ14_72 : Nat :=
  sevenBlock! Q 4312 15 1 4 72 8 vQ14_80

private theorem pQ14_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 15 1 4 vQ14_80 = vQ14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_72 : Dense.pack (Q.drop 72) 4312 15 1 4 0 = vQ14_72 :=
  Dense.suffix (start := 72) (count := 8) qQ14_80 pQ14_72

private noncomputable def vQ14_64 : Nat :=
  sevenBlock! Q 4312 15 1 4 64 8 vQ14_72

private theorem pQ14_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 15 1 4 vQ14_72 = vQ14_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_64 : Dense.pack (Q.drop 64) 4312 15 1 4 0 = vQ14_64 :=
  Dense.suffix (start := 64) (count := 8) qQ14_72 pQ14_64

private noncomputable def vQ14_56 : Nat :=
  sevenBlock! Q 4312 15 1 4 56 8 vQ14_64

private theorem pQ14_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 15 1 4 vQ14_64 = vQ14_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_56 : Dense.pack (Q.drop 56) 4312 15 1 4 0 = vQ14_56 :=
  Dense.suffix (start := 56) (count := 8) qQ14_64 pQ14_56

private noncomputable def vQ14_48 : Nat :=
  sevenBlock! Q 4312 15 1 4 48 8 vQ14_56

private theorem pQ14_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 15 1 4 vQ14_56 = vQ14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_48 : Dense.pack (Q.drop 48) 4312 15 1 4 0 = vQ14_48 :=
  Dense.suffix (start := 48) (count := 8) qQ14_56 pQ14_48

private noncomputable def vQ14_40 : Nat :=
  sevenBlock! Q 4312 15 1 4 40 8 vQ14_48

private theorem pQ14_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 15 1 4 vQ14_48 = vQ14_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_40 : Dense.pack (Q.drop 40) 4312 15 1 4 0 = vQ14_40 :=
  Dense.suffix (start := 40) (count := 8) qQ14_48 pQ14_40

private noncomputable def vQ14_32 : Nat :=
  sevenBlock! Q 4312 15 1 4 32 8 vQ14_40

private theorem pQ14_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 15 1 4 vQ14_40 = vQ14_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_32 : Dense.pack (Q.drop 32) 4312 15 1 4 0 = vQ14_32 :=
  Dense.suffix (start := 32) (count := 8) qQ14_40 pQ14_32

private noncomputable def vQ14_24 : Nat :=
  sevenBlock! Q 4312 15 1 4 24 8 vQ14_32

private theorem pQ14_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 15 1 4 vQ14_32 = vQ14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_24 : Dense.pack (Q.drop 24) 4312 15 1 4 0 = vQ14_24 :=
  Dense.suffix (start := 24) (count := 8) qQ14_32 pQ14_24

private noncomputable def vQ14_16 : Nat :=
  sevenBlock! Q 4312 15 1 4 16 8 vQ14_24

private theorem pQ14_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 15 1 4 vQ14_24 = vQ14_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_16 : Dense.pack (Q.drop 16) 4312 15 1 4 0 = vQ14_16 :=
  Dense.suffix (start := 16) (count := 8) qQ14_24 pQ14_16

private noncomputable def vQ14_8 : Nat :=
  sevenBlock! Q 4312 15 1 4 8 8 vQ14_16

private theorem pQ14_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 15 1 4 vQ14_16 = vQ14_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_8 : Dense.pack (Q.drop 8) 4312 15 1 4 0 = vQ14_8 :=
  Dense.suffix (start := 8) (count := 8) qQ14_16 pQ14_8

private theorem pQ14_0 : Dense.pack (Q.take 8) 4312 15 1 4 vQ14_8 = vP14_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_0 : Dense.pack Q 4312 15 1 4 0 = vP14_0 :=
  Dense.first (count := 8) qQ14_8 pQ14_0

theorem joinedB14 : Dense.widePack P 4312 15 1 4 0 = Dense.widePack Q 4312 15 1 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP14_0.trans qQ14_0.symm

private noncomputable def vP15_168 : Nat :=
  sevenBlock! P 4312 20 1 5 168 5 0

private theorem qP15_168 : Dense.pack (P.drop 168) 4312 20 1 5 0 = vP15_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP15_160 : Nat :=
  sevenBlock! P 4312 20 1 5 160 8 vP15_168

private theorem pP15_160 :
    Dense.pack ((P.drop 160).take 8) 4312 20 1 5 vP15_168 = vP15_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_160 : Dense.pack (P.drop 160) 4312 20 1 5 0 = vP15_160 :=
  Dense.suffix (start := 160) (count := 8) qP15_168 pP15_160

private noncomputable def vP15_152 : Nat :=
  sevenBlock! P 4312 20 1 5 152 8 vP15_160

private theorem pP15_152 :
    Dense.pack ((P.drop 152).take 8) 4312 20 1 5 vP15_160 = vP15_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_152 : Dense.pack (P.drop 152) 4312 20 1 5 0 = vP15_152 :=
  Dense.suffix (start := 152) (count := 8) qP15_160 pP15_152

private noncomputable def vP15_144 : Nat :=
  sevenBlock! P 4312 20 1 5 144 8 vP15_152

private theorem pP15_144 :
    Dense.pack ((P.drop 144).take 8) 4312 20 1 5 vP15_152 = vP15_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_144 : Dense.pack (P.drop 144) 4312 20 1 5 0 = vP15_144 :=
  Dense.suffix (start := 144) (count := 8) qP15_152 pP15_144

private noncomputable def vP15_136 : Nat :=
  sevenBlock! P 4312 20 1 5 136 8 vP15_144

private theorem pP15_136 :
    Dense.pack ((P.drop 136).take 8) 4312 20 1 5 vP15_144 = vP15_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_136 : Dense.pack (P.drop 136) 4312 20 1 5 0 = vP15_136 :=
  Dense.suffix (start := 136) (count := 8) qP15_144 pP15_136

private noncomputable def vP15_128 : Nat :=
  sevenBlock! P 4312 20 1 5 128 8 vP15_136

private theorem pP15_128 :
    Dense.pack ((P.drop 128).take 8) 4312 20 1 5 vP15_136 = vP15_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_128 : Dense.pack (P.drop 128) 4312 20 1 5 0 = vP15_128 :=
  Dense.suffix (start := 128) (count := 8) qP15_136 pP15_128

private noncomputable def vP15_120 : Nat :=
  sevenBlock! P 4312 20 1 5 120 8 vP15_128

private theorem pP15_120 :
    Dense.pack ((P.drop 120).take 8) 4312 20 1 5 vP15_128 = vP15_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_120 : Dense.pack (P.drop 120) 4312 20 1 5 0 = vP15_120 :=
  Dense.suffix (start := 120) (count := 8) qP15_128 pP15_120

private noncomputable def vP15_112 : Nat :=
  sevenBlock! P 4312 20 1 5 112 8 vP15_120

private theorem pP15_112 :
    Dense.pack ((P.drop 112).take 8) 4312 20 1 5 vP15_120 = vP15_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_112 : Dense.pack (P.drop 112) 4312 20 1 5 0 = vP15_112 :=
  Dense.suffix (start := 112) (count := 8) qP15_120 pP15_112

private noncomputable def vP15_104 : Nat :=
  sevenBlock! P 4312 20 1 5 104 8 vP15_112

private theorem pP15_104 :
    Dense.pack ((P.drop 104).take 8) 4312 20 1 5 vP15_112 = vP15_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_104 : Dense.pack (P.drop 104) 4312 20 1 5 0 = vP15_104 :=
  Dense.suffix (start := 104) (count := 8) qP15_112 pP15_104

private noncomputable def vP15_96 : Nat :=
  sevenBlock! P 4312 20 1 5 96 8 vP15_104

private theorem pP15_96 :
    Dense.pack ((P.drop 96).take 8) 4312 20 1 5 vP15_104 = vP15_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_96 : Dense.pack (P.drop 96) 4312 20 1 5 0 = vP15_96 :=
  Dense.suffix (start := 96) (count := 8) qP15_104 pP15_96

private noncomputable def vP15_88 : Nat :=
  sevenBlock! P 4312 20 1 5 88 8 vP15_96

private theorem pP15_88 :
    Dense.pack ((P.drop 88).take 8) 4312 20 1 5 vP15_96 = vP15_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_88 : Dense.pack (P.drop 88) 4312 20 1 5 0 = vP15_88 :=
  Dense.suffix (start := 88) (count := 8) qP15_96 pP15_88

private noncomputable def vP15_80 : Nat :=
  sevenBlock! P 4312 20 1 5 80 8 vP15_88

private theorem pP15_80 :
    Dense.pack ((P.drop 80).take 8) 4312 20 1 5 vP15_88 = vP15_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_80 : Dense.pack (P.drop 80) 4312 20 1 5 0 = vP15_80 :=
  Dense.suffix (start := 80) (count := 8) qP15_88 pP15_80

private noncomputable def vP15_72 : Nat :=
  sevenBlock! P 4312 20 1 5 72 8 vP15_80

private theorem pP15_72 :
    Dense.pack ((P.drop 72).take 8) 4312 20 1 5 vP15_80 = vP15_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_72 : Dense.pack (P.drop 72) 4312 20 1 5 0 = vP15_72 :=
  Dense.suffix (start := 72) (count := 8) qP15_80 pP15_72

private noncomputable def vP15_64 : Nat :=
  sevenBlock! P 4312 20 1 5 64 8 vP15_72

private theorem pP15_64 :
    Dense.pack ((P.drop 64).take 8) 4312 20 1 5 vP15_72 = vP15_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_64 : Dense.pack (P.drop 64) 4312 20 1 5 0 = vP15_64 :=
  Dense.suffix (start := 64) (count := 8) qP15_72 pP15_64

private noncomputable def vP15_56 : Nat :=
  sevenBlock! P 4312 20 1 5 56 8 vP15_64

private theorem pP15_56 :
    Dense.pack ((P.drop 56).take 8) 4312 20 1 5 vP15_64 = vP15_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_56 : Dense.pack (P.drop 56) 4312 20 1 5 0 = vP15_56 :=
  Dense.suffix (start := 56) (count := 8) qP15_64 pP15_56

private noncomputable def vP15_48 : Nat :=
  sevenBlock! P 4312 20 1 5 48 8 vP15_56

private theorem pP15_48 :
    Dense.pack ((P.drop 48).take 8) 4312 20 1 5 vP15_56 = vP15_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_48 : Dense.pack (P.drop 48) 4312 20 1 5 0 = vP15_48 :=
  Dense.suffix (start := 48) (count := 8) qP15_56 pP15_48

private noncomputable def vP15_40 : Nat :=
  sevenBlock! P 4312 20 1 5 40 8 vP15_48

private theorem pP15_40 :
    Dense.pack ((P.drop 40).take 8) 4312 20 1 5 vP15_48 = vP15_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_40 : Dense.pack (P.drop 40) 4312 20 1 5 0 = vP15_40 :=
  Dense.suffix (start := 40) (count := 8) qP15_48 pP15_40

private noncomputable def vP15_32 : Nat :=
  sevenBlock! P 4312 20 1 5 32 8 vP15_40

private theorem pP15_32 :
    Dense.pack ((P.drop 32).take 8) 4312 20 1 5 vP15_40 = vP15_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_32 : Dense.pack (P.drop 32) 4312 20 1 5 0 = vP15_32 :=
  Dense.suffix (start := 32) (count := 8) qP15_40 pP15_32

private noncomputable def vP15_24 : Nat :=
  sevenBlock! P 4312 20 1 5 24 8 vP15_32

private theorem pP15_24 :
    Dense.pack ((P.drop 24).take 8) 4312 20 1 5 vP15_32 = vP15_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_24 : Dense.pack (P.drop 24) 4312 20 1 5 0 = vP15_24 :=
  Dense.suffix (start := 24) (count := 8) qP15_32 pP15_24

private noncomputable def vP15_16 : Nat :=
  sevenBlock! P 4312 20 1 5 16 8 vP15_24

private theorem pP15_16 :
    Dense.pack ((P.drop 16).take 8) 4312 20 1 5 vP15_24 = vP15_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_16 : Dense.pack (P.drop 16) 4312 20 1 5 0 = vP15_16 :=
  Dense.suffix (start := 16) (count := 8) qP15_24 pP15_16

private noncomputable def vP15_8 : Nat :=
  sevenBlock! P 4312 20 1 5 8 8 vP15_16

private theorem pP15_8 :
    Dense.pack ((P.drop 8).take 8) 4312 20 1 5 vP15_16 = vP15_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_8 : Dense.pack (P.drop 8) 4312 20 1 5 0 = vP15_8 :=
  Dense.suffix (start := 8) (count := 8) qP15_16 pP15_8

private noncomputable def vP15_0 : Nat :=
  sevenBlock! P 4312 20 1 5 0 8 vP15_8

private theorem pP15_0 : Dense.pack (P.take 8) 4312 20 1 5 vP15_8 = vP15_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_0 : Dense.pack P 4312 20 1 5 0 = vP15_0 :=
  Dense.first (count := 8) qP15_8 pP15_0

private noncomputable def vQ15_168 : Nat :=
  sevenBlock! Q 4312 20 1 5 168 5 0

private theorem qQ15_168 : Dense.pack (Q.drop 168) 4312 20 1 5 0 = vQ15_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ15_160 : Nat :=
  sevenBlock! Q 4312 20 1 5 160 8 vQ15_168

private theorem pQ15_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 20 1 5 vQ15_168 = vQ15_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_160 : Dense.pack (Q.drop 160) 4312 20 1 5 0 = vQ15_160 :=
  Dense.suffix (start := 160) (count := 8) qQ15_168 pQ15_160

private noncomputable def vQ15_152 : Nat :=
  sevenBlock! Q 4312 20 1 5 152 8 vQ15_160

private theorem pQ15_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 20 1 5 vQ15_160 = vQ15_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_152 : Dense.pack (Q.drop 152) 4312 20 1 5 0 = vQ15_152 :=
  Dense.suffix (start := 152) (count := 8) qQ15_160 pQ15_152

private noncomputable def vQ15_144 : Nat :=
  sevenBlock! Q 4312 20 1 5 144 8 vQ15_152

private theorem pQ15_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 20 1 5 vQ15_152 = vQ15_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_144 : Dense.pack (Q.drop 144) 4312 20 1 5 0 = vQ15_144 :=
  Dense.suffix (start := 144) (count := 8) qQ15_152 pQ15_144

private noncomputable def vQ15_136 : Nat :=
  sevenBlock! Q 4312 20 1 5 136 8 vQ15_144

private theorem pQ15_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 20 1 5 vQ15_144 = vQ15_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_136 : Dense.pack (Q.drop 136) 4312 20 1 5 0 = vQ15_136 :=
  Dense.suffix (start := 136) (count := 8) qQ15_144 pQ15_136

private noncomputable def vQ15_128 : Nat :=
  sevenBlock! Q 4312 20 1 5 128 8 vQ15_136

private theorem pQ15_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 20 1 5 vQ15_136 = vQ15_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_128 : Dense.pack (Q.drop 128) 4312 20 1 5 0 = vQ15_128 :=
  Dense.suffix (start := 128) (count := 8) qQ15_136 pQ15_128

private noncomputable def vQ15_120 : Nat :=
  sevenBlock! Q 4312 20 1 5 120 8 vQ15_128

private theorem pQ15_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 20 1 5 vQ15_128 = vQ15_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_120 : Dense.pack (Q.drop 120) 4312 20 1 5 0 = vQ15_120 :=
  Dense.suffix (start := 120) (count := 8) qQ15_128 pQ15_120

private noncomputable def vQ15_112 : Nat :=
  sevenBlock! Q 4312 20 1 5 112 8 vQ15_120

private theorem pQ15_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 20 1 5 vQ15_120 = vQ15_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_112 : Dense.pack (Q.drop 112) 4312 20 1 5 0 = vQ15_112 :=
  Dense.suffix (start := 112) (count := 8) qQ15_120 pQ15_112

private noncomputable def vQ15_104 : Nat :=
  sevenBlock! Q 4312 20 1 5 104 8 vQ15_112

private theorem pQ15_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 20 1 5 vQ15_112 = vQ15_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_104 : Dense.pack (Q.drop 104) 4312 20 1 5 0 = vQ15_104 :=
  Dense.suffix (start := 104) (count := 8) qQ15_112 pQ15_104

private noncomputable def vQ15_96 : Nat :=
  sevenBlock! Q 4312 20 1 5 96 8 vQ15_104

private theorem pQ15_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 20 1 5 vQ15_104 = vQ15_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_96 : Dense.pack (Q.drop 96) 4312 20 1 5 0 = vQ15_96 :=
  Dense.suffix (start := 96) (count := 8) qQ15_104 pQ15_96

private noncomputable def vQ15_88 : Nat :=
  sevenBlock! Q 4312 20 1 5 88 8 vQ15_96

private theorem pQ15_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 20 1 5 vQ15_96 = vQ15_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_88 : Dense.pack (Q.drop 88) 4312 20 1 5 0 = vQ15_88 :=
  Dense.suffix (start := 88) (count := 8) qQ15_96 pQ15_88

private noncomputable def vQ15_80 : Nat :=
  sevenBlock! Q 4312 20 1 5 80 8 vQ15_88

private theorem pQ15_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 20 1 5 vQ15_88 = vQ15_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_80 : Dense.pack (Q.drop 80) 4312 20 1 5 0 = vQ15_80 :=
  Dense.suffix (start := 80) (count := 8) qQ15_88 pQ15_80

private noncomputable def vQ15_72 : Nat :=
  sevenBlock! Q 4312 20 1 5 72 8 vQ15_80

private theorem pQ15_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 20 1 5 vQ15_80 = vQ15_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_72 : Dense.pack (Q.drop 72) 4312 20 1 5 0 = vQ15_72 :=
  Dense.suffix (start := 72) (count := 8) qQ15_80 pQ15_72

private noncomputable def vQ15_64 : Nat :=
  sevenBlock! Q 4312 20 1 5 64 8 vQ15_72

private theorem pQ15_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 20 1 5 vQ15_72 = vQ15_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_64 : Dense.pack (Q.drop 64) 4312 20 1 5 0 = vQ15_64 :=
  Dense.suffix (start := 64) (count := 8) qQ15_72 pQ15_64

private noncomputable def vQ15_56 : Nat :=
  sevenBlock! Q 4312 20 1 5 56 8 vQ15_64

private theorem pQ15_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 20 1 5 vQ15_64 = vQ15_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_56 : Dense.pack (Q.drop 56) 4312 20 1 5 0 = vQ15_56 :=
  Dense.suffix (start := 56) (count := 8) qQ15_64 pQ15_56

private noncomputable def vQ15_48 : Nat :=
  sevenBlock! Q 4312 20 1 5 48 8 vQ15_56

private theorem pQ15_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 20 1 5 vQ15_56 = vQ15_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_48 : Dense.pack (Q.drop 48) 4312 20 1 5 0 = vQ15_48 :=
  Dense.suffix (start := 48) (count := 8) qQ15_56 pQ15_48

private noncomputable def vQ15_40 : Nat :=
  sevenBlock! Q 4312 20 1 5 40 8 vQ15_48

private theorem pQ15_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 20 1 5 vQ15_48 = vQ15_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_40 : Dense.pack (Q.drop 40) 4312 20 1 5 0 = vQ15_40 :=
  Dense.suffix (start := 40) (count := 8) qQ15_48 pQ15_40

private noncomputable def vQ15_32 : Nat :=
  sevenBlock! Q 4312 20 1 5 32 8 vQ15_40

private theorem pQ15_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 20 1 5 vQ15_40 = vQ15_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_32 : Dense.pack (Q.drop 32) 4312 20 1 5 0 = vQ15_32 :=
  Dense.suffix (start := 32) (count := 8) qQ15_40 pQ15_32

private noncomputable def vQ15_24 : Nat :=
  sevenBlock! Q 4312 20 1 5 24 8 vQ15_32

private theorem pQ15_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 20 1 5 vQ15_32 = vQ15_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_24 : Dense.pack (Q.drop 24) 4312 20 1 5 0 = vQ15_24 :=
  Dense.suffix (start := 24) (count := 8) qQ15_32 pQ15_24

private noncomputable def vQ15_16 : Nat :=
  sevenBlock! Q 4312 20 1 5 16 8 vQ15_24

private theorem pQ15_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 20 1 5 vQ15_24 = vQ15_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_16 : Dense.pack (Q.drop 16) 4312 20 1 5 0 = vQ15_16 :=
  Dense.suffix (start := 16) (count := 8) qQ15_24 pQ15_16

private noncomputable def vQ15_8 : Nat :=
  sevenBlock! Q 4312 20 1 5 8 8 vQ15_16

private theorem pQ15_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 20 1 5 vQ15_16 = vQ15_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_8 : Dense.pack (Q.drop 8) 4312 20 1 5 0 = vQ15_8 :=
  Dense.suffix (start := 8) (count := 8) qQ15_16 pQ15_8

private theorem pQ15_0 : Dense.pack (Q.take 8) 4312 20 1 5 vQ15_8 = vP15_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_0 : Dense.pack Q 4312 20 1 5 0 = vP15_0 :=
  Dense.first (count := 8) qQ15_8 pQ15_0

theorem joinedB15 : Dense.widePack P 4312 20 1 5 0 = Dense.widePack Q 4312 20 1 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP15_0.trans qQ15_0.symm

private noncomputable def vP16_168 : Nat :=
  sevenBlock! P 4312 13 1 6 168 5 0

private theorem qP16_168 : Dense.pack (P.drop 168) 4312 13 1 6 0 = vP16_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP16_160 : Nat :=
  sevenBlock! P 4312 13 1 6 160 8 vP16_168

private theorem pP16_160 :
    Dense.pack ((P.drop 160).take 8) 4312 13 1 6 vP16_168 = vP16_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_160 : Dense.pack (P.drop 160) 4312 13 1 6 0 = vP16_160 :=
  Dense.suffix (start := 160) (count := 8) qP16_168 pP16_160

private noncomputable def vP16_152 : Nat :=
  sevenBlock! P 4312 13 1 6 152 8 vP16_160

private theorem pP16_152 :
    Dense.pack ((P.drop 152).take 8) 4312 13 1 6 vP16_160 = vP16_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_152 : Dense.pack (P.drop 152) 4312 13 1 6 0 = vP16_152 :=
  Dense.suffix (start := 152) (count := 8) qP16_160 pP16_152

private noncomputable def vP16_144 : Nat :=
  sevenBlock! P 4312 13 1 6 144 8 vP16_152

private theorem pP16_144 :
    Dense.pack ((P.drop 144).take 8) 4312 13 1 6 vP16_152 = vP16_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_144 : Dense.pack (P.drop 144) 4312 13 1 6 0 = vP16_144 :=
  Dense.suffix (start := 144) (count := 8) qP16_152 pP16_144

private noncomputable def vP16_136 : Nat :=
  sevenBlock! P 4312 13 1 6 136 8 vP16_144

private theorem pP16_136 :
    Dense.pack ((P.drop 136).take 8) 4312 13 1 6 vP16_144 = vP16_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_136 : Dense.pack (P.drop 136) 4312 13 1 6 0 = vP16_136 :=
  Dense.suffix (start := 136) (count := 8) qP16_144 pP16_136

private noncomputable def vP16_128 : Nat :=
  sevenBlock! P 4312 13 1 6 128 8 vP16_136

private theorem pP16_128 :
    Dense.pack ((P.drop 128).take 8) 4312 13 1 6 vP16_136 = vP16_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_128 : Dense.pack (P.drop 128) 4312 13 1 6 0 = vP16_128 :=
  Dense.suffix (start := 128) (count := 8) qP16_136 pP16_128

private noncomputable def vP16_120 : Nat :=
  sevenBlock! P 4312 13 1 6 120 8 vP16_128

private theorem pP16_120 :
    Dense.pack ((P.drop 120).take 8) 4312 13 1 6 vP16_128 = vP16_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_120 : Dense.pack (P.drop 120) 4312 13 1 6 0 = vP16_120 :=
  Dense.suffix (start := 120) (count := 8) qP16_128 pP16_120

private noncomputable def vP16_112 : Nat :=
  sevenBlock! P 4312 13 1 6 112 8 vP16_120

private theorem pP16_112 :
    Dense.pack ((P.drop 112).take 8) 4312 13 1 6 vP16_120 = vP16_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_112 : Dense.pack (P.drop 112) 4312 13 1 6 0 = vP16_112 :=
  Dense.suffix (start := 112) (count := 8) qP16_120 pP16_112

private noncomputable def vP16_104 : Nat :=
  sevenBlock! P 4312 13 1 6 104 8 vP16_112

private theorem pP16_104 :
    Dense.pack ((P.drop 104).take 8) 4312 13 1 6 vP16_112 = vP16_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_104 : Dense.pack (P.drop 104) 4312 13 1 6 0 = vP16_104 :=
  Dense.suffix (start := 104) (count := 8) qP16_112 pP16_104

private noncomputable def vP16_96 : Nat :=
  sevenBlock! P 4312 13 1 6 96 8 vP16_104

private theorem pP16_96 :
    Dense.pack ((P.drop 96).take 8) 4312 13 1 6 vP16_104 = vP16_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_96 : Dense.pack (P.drop 96) 4312 13 1 6 0 = vP16_96 :=
  Dense.suffix (start := 96) (count := 8) qP16_104 pP16_96

private noncomputable def vP16_88 : Nat :=
  sevenBlock! P 4312 13 1 6 88 8 vP16_96

private theorem pP16_88 :
    Dense.pack ((P.drop 88).take 8) 4312 13 1 6 vP16_96 = vP16_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_88 : Dense.pack (P.drop 88) 4312 13 1 6 0 = vP16_88 :=
  Dense.suffix (start := 88) (count := 8) qP16_96 pP16_88

private noncomputable def vP16_80 : Nat :=
  sevenBlock! P 4312 13 1 6 80 8 vP16_88

private theorem pP16_80 :
    Dense.pack ((P.drop 80).take 8) 4312 13 1 6 vP16_88 = vP16_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_80 : Dense.pack (P.drop 80) 4312 13 1 6 0 = vP16_80 :=
  Dense.suffix (start := 80) (count := 8) qP16_88 pP16_80

private noncomputable def vP16_72 : Nat :=
  sevenBlock! P 4312 13 1 6 72 8 vP16_80

private theorem pP16_72 :
    Dense.pack ((P.drop 72).take 8) 4312 13 1 6 vP16_80 = vP16_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_72 : Dense.pack (P.drop 72) 4312 13 1 6 0 = vP16_72 :=
  Dense.suffix (start := 72) (count := 8) qP16_80 pP16_72

private noncomputable def vP16_64 : Nat :=
  sevenBlock! P 4312 13 1 6 64 8 vP16_72

private theorem pP16_64 :
    Dense.pack ((P.drop 64).take 8) 4312 13 1 6 vP16_72 = vP16_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_64 : Dense.pack (P.drop 64) 4312 13 1 6 0 = vP16_64 :=
  Dense.suffix (start := 64) (count := 8) qP16_72 pP16_64

private noncomputable def vP16_56 : Nat :=
  sevenBlock! P 4312 13 1 6 56 8 vP16_64

private theorem pP16_56 :
    Dense.pack ((P.drop 56).take 8) 4312 13 1 6 vP16_64 = vP16_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_56 : Dense.pack (P.drop 56) 4312 13 1 6 0 = vP16_56 :=
  Dense.suffix (start := 56) (count := 8) qP16_64 pP16_56

private noncomputable def vP16_48 : Nat :=
  sevenBlock! P 4312 13 1 6 48 8 vP16_56

private theorem pP16_48 :
    Dense.pack ((P.drop 48).take 8) 4312 13 1 6 vP16_56 = vP16_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_48 : Dense.pack (P.drop 48) 4312 13 1 6 0 = vP16_48 :=
  Dense.suffix (start := 48) (count := 8) qP16_56 pP16_48

private noncomputable def vP16_40 : Nat :=
  sevenBlock! P 4312 13 1 6 40 8 vP16_48

private theorem pP16_40 :
    Dense.pack ((P.drop 40).take 8) 4312 13 1 6 vP16_48 = vP16_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_40 : Dense.pack (P.drop 40) 4312 13 1 6 0 = vP16_40 :=
  Dense.suffix (start := 40) (count := 8) qP16_48 pP16_40

private noncomputable def vP16_32 : Nat :=
  sevenBlock! P 4312 13 1 6 32 8 vP16_40

private theorem pP16_32 :
    Dense.pack ((P.drop 32).take 8) 4312 13 1 6 vP16_40 = vP16_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_32 : Dense.pack (P.drop 32) 4312 13 1 6 0 = vP16_32 :=
  Dense.suffix (start := 32) (count := 8) qP16_40 pP16_32

private noncomputable def vP16_24 : Nat :=
  sevenBlock! P 4312 13 1 6 24 8 vP16_32

private theorem pP16_24 :
    Dense.pack ((P.drop 24).take 8) 4312 13 1 6 vP16_32 = vP16_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_24 : Dense.pack (P.drop 24) 4312 13 1 6 0 = vP16_24 :=
  Dense.suffix (start := 24) (count := 8) qP16_32 pP16_24

private noncomputable def vP16_16 : Nat :=
  sevenBlock! P 4312 13 1 6 16 8 vP16_24

private theorem pP16_16 :
    Dense.pack ((P.drop 16).take 8) 4312 13 1 6 vP16_24 = vP16_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_16 : Dense.pack (P.drop 16) 4312 13 1 6 0 = vP16_16 :=
  Dense.suffix (start := 16) (count := 8) qP16_24 pP16_16

private noncomputable def vP16_8 : Nat :=
  sevenBlock! P 4312 13 1 6 8 8 vP16_16

private theorem pP16_8 :
    Dense.pack ((P.drop 8).take 8) 4312 13 1 6 vP16_16 = vP16_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_8 : Dense.pack (P.drop 8) 4312 13 1 6 0 = vP16_8 :=
  Dense.suffix (start := 8) (count := 8) qP16_16 pP16_8

private noncomputable def vP16_0 : Nat :=
  sevenBlock! P 4312 13 1 6 0 8 vP16_8

private theorem pP16_0 : Dense.pack (P.take 8) 4312 13 1 6 vP16_8 = vP16_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_0 : Dense.pack P 4312 13 1 6 0 = vP16_0 :=
  Dense.first (count := 8) qP16_8 pP16_0

private noncomputable def vQ16_168 : Nat :=
  sevenBlock! Q 4312 13 1 6 168 5 0

private theorem qQ16_168 : Dense.pack (Q.drop 168) 4312 13 1 6 0 = vQ16_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ16_160 : Nat :=
  sevenBlock! Q 4312 13 1 6 160 8 vQ16_168

private theorem pQ16_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 13 1 6 vQ16_168 = vQ16_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_160 : Dense.pack (Q.drop 160) 4312 13 1 6 0 = vQ16_160 :=
  Dense.suffix (start := 160) (count := 8) qQ16_168 pQ16_160

private noncomputable def vQ16_152 : Nat :=
  sevenBlock! Q 4312 13 1 6 152 8 vQ16_160

private theorem pQ16_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 13 1 6 vQ16_160 = vQ16_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_152 : Dense.pack (Q.drop 152) 4312 13 1 6 0 = vQ16_152 :=
  Dense.suffix (start := 152) (count := 8) qQ16_160 pQ16_152

private noncomputable def vQ16_144 : Nat :=
  sevenBlock! Q 4312 13 1 6 144 8 vQ16_152

private theorem pQ16_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 13 1 6 vQ16_152 = vQ16_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_144 : Dense.pack (Q.drop 144) 4312 13 1 6 0 = vQ16_144 :=
  Dense.suffix (start := 144) (count := 8) qQ16_152 pQ16_144

private noncomputable def vQ16_136 : Nat :=
  sevenBlock! Q 4312 13 1 6 136 8 vQ16_144

private theorem pQ16_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 13 1 6 vQ16_144 = vQ16_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_136 : Dense.pack (Q.drop 136) 4312 13 1 6 0 = vQ16_136 :=
  Dense.suffix (start := 136) (count := 8) qQ16_144 pQ16_136

private noncomputable def vQ16_128 : Nat :=
  sevenBlock! Q 4312 13 1 6 128 8 vQ16_136

private theorem pQ16_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 13 1 6 vQ16_136 = vQ16_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_128 : Dense.pack (Q.drop 128) 4312 13 1 6 0 = vQ16_128 :=
  Dense.suffix (start := 128) (count := 8) qQ16_136 pQ16_128

private noncomputable def vQ16_120 : Nat :=
  sevenBlock! Q 4312 13 1 6 120 8 vQ16_128

private theorem pQ16_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 13 1 6 vQ16_128 = vQ16_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_120 : Dense.pack (Q.drop 120) 4312 13 1 6 0 = vQ16_120 :=
  Dense.suffix (start := 120) (count := 8) qQ16_128 pQ16_120

private noncomputable def vQ16_112 : Nat :=
  sevenBlock! Q 4312 13 1 6 112 8 vQ16_120

private theorem pQ16_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 13 1 6 vQ16_120 = vQ16_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_112 : Dense.pack (Q.drop 112) 4312 13 1 6 0 = vQ16_112 :=
  Dense.suffix (start := 112) (count := 8) qQ16_120 pQ16_112

private noncomputable def vQ16_104 : Nat :=
  sevenBlock! Q 4312 13 1 6 104 8 vQ16_112

private theorem pQ16_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 13 1 6 vQ16_112 = vQ16_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_104 : Dense.pack (Q.drop 104) 4312 13 1 6 0 = vQ16_104 :=
  Dense.suffix (start := 104) (count := 8) qQ16_112 pQ16_104

private noncomputable def vQ16_96 : Nat :=
  sevenBlock! Q 4312 13 1 6 96 8 vQ16_104

private theorem pQ16_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 13 1 6 vQ16_104 = vQ16_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_96 : Dense.pack (Q.drop 96) 4312 13 1 6 0 = vQ16_96 :=
  Dense.suffix (start := 96) (count := 8) qQ16_104 pQ16_96

private noncomputable def vQ16_88 : Nat :=
  sevenBlock! Q 4312 13 1 6 88 8 vQ16_96

private theorem pQ16_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 13 1 6 vQ16_96 = vQ16_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_88 : Dense.pack (Q.drop 88) 4312 13 1 6 0 = vQ16_88 :=
  Dense.suffix (start := 88) (count := 8) qQ16_96 pQ16_88

private noncomputable def vQ16_80 : Nat :=
  sevenBlock! Q 4312 13 1 6 80 8 vQ16_88

private theorem pQ16_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 13 1 6 vQ16_88 = vQ16_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_80 : Dense.pack (Q.drop 80) 4312 13 1 6 0 = vQ16_80 :=
  Dense.suffix (start := 80) (count := 8) qQ16_88 pQ16_80

private noncomputable def vQ16_72 : Nat :=
  sevenBlock! Q 4312 13 1 6 72 8 vQ16_80

private theorem pQ16_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 13 1 6 vQ16_80 = vQ16_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_72 : Dense.pack (Q.drop 72) 4312 13 1 6 0 = vQ16_72 :=
  Dense.suffix (start := 72) (count := 8) qQ16_80 pQ16_72

private noncomputable def vQ16_64 : Nat :=
  sevenBlock! Q 4312 13 1 6 64 8 vQ16_72

private theorem pQ16_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 13 1 6 vQ16_72 = vQ16_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_64 : Dense.pack (Q.drop 64) 4312 13 1 6 0 = vQ16_64 :=
  Dense.suffix (start := 64) (count := 8) qQ16_72 pQ16_64

private noncomputable def vQ16_56 : Nat :=
  sevenBlock! Q 4312 13 1 6 56 8 vQ16_64

private theorem pQ16_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 13 1 6 vQ16_64 = vQ16_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_56 : Dense.pack (Q.drop 56) 4312 13 1 6 0 = vQ16_56 :=
  Dense.suffix (start := 56) (count := 8) qQ16_64 pQ16_56

private noncomputable def vQ16_48 : Nat :=
  sevenBlock! Q 4312 13 1 6 48 8 vQ16_56

private theorem pQ16_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 13 1 6 vQ16_56 = vQ16_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_48 : Dense.pack (Q.drop 48) 4312 13 1 6 0 = vQ16_48 :=
  Dense.suffix (start := 48) (count := 8) qQ16_56 pQ16_48

private noncomputable def vQ16_40 : Nat :=
  sevenBlock! Q 4312 13 1 6 40 8 vQ16_48

private theorem pQ16_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 13 1 6 vQ16_48 = vQ16_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_40 : Dense.pack (Q.drop 40) 4312 13 1 6 0 = vQ16_40 :=
  Dense.suffix (start := 40) (count := 8) qQ16_48 pQ16_40

private noncomputable def vQ16_32 : Nat :=
  sevenBlock! Q 4312 13 1 6 32 8 vQ16_40

private theorem pQ16_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 13 1 6 vQ16_40 = vQ16_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_32 : Dense.pack (Q.drop 32) 4312 13 1 6 0 = vQ16_32 :=
  Dense.suffix (start := 32) (count := 8) qQ16_40 pQ16_32

private noncomputable def vQ16_24 : Nat :=
  sevenBlock! Q 4312 13 1 6 24 8 vQ16_32

private theorem pQ16_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 13 1 6 vQ16_32 = vQ16_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_24 : Dense.pack (Q.drop 24) 4312 13 1 6 0 = vQ16_24 :=
  Dense.suffix (start := 24) (count := 8) qQ16_32 pQ16_24

private noncomputable def vQ16_16 : Nat :=
  sevenBlock! Q 4312 13 1 6 16 8 vQ16_24

private theorem pQ16_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 13 1 6 vQ16_24 = vQ16_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_16 : Dense.pack (Q.drop 16) 4312 13 1 6 0 = vQ16_16 :=
  Dense.suffix (start := 16) (count := 8) qQ16_24 pQ16_16

private noncomputable def vQ16_8 : Nat :=
  sevenBlock! Q 4312 13 1 6 8 8 vQ16_16

private theorem pQ16_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 13 1 6 vQ16_16 = vQ16_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_8 : Dense.pack (Q.drop 8) 4312 13 1 6 0 = vQ16_8 :=
  Dense.suffix (start := 8) (count := 8) qQ16_16 pQ16_8

private theorem pQ16_0 : Dense.pack (Q.take 8) 4312 13 1 6 vQ16_8 = vP16_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_0 : Dense.pack Q 4312 13 1 6 0 = vP16_0 :=
  Dense.first (count := 8) qQ16_8 pQ16_0

theorem joinedB16 : Dense.widePack P 4312 13 1 6 0 = Dense.widePack Q 4312 13 1 6 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP16_0.trans qQ16_0.symm

end Erdos699.Peaks.Eight.P3150Case172
