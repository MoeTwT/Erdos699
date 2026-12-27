module

public import Erdos699.EightPoly3150BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks with first coordinate 5
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.P3150Case172
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP50_168 : Nat :=
  sevenBlock! P 4312 7 5 0 168 5 0

private theorem qP50_168 : Dense.pack (P.drop 168) 4312 7 5 0 0 = vP50_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP50_160 : Nat :=
  sevenBlock! P 4312 7 5 0 160 8 vP50_168

private theorem pP50_160 :
    Dense.pack ((P.drop 160).take 8) 4312 7 5 0 vP50_168 = vP50_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_160 : Dense.pack (P.drop 160) 4312 7 5 0 0 = vP50_160 :=
  Dense.suffix (start := 160) (count := 8) qP50_168 pP50_160

private noncomputable def vP50_152 : Nat :=
  sevenBlock! P 4312 7 5 0 152 8 vP50_160

private theorem pP50_152 :
    Dense.pack ((P.drop 152).take 8) 4312 7 5 0 vP50_160 = vP50_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_152 : Dense.pack (P.drop 152) 4312 7 5 0 0 = vP50_152 :=
  Dense.suffix (start := 152) (count := 8) qP50_160 pP50_152

private noncomputable def vP50_144 : Nat :=
  sevenBlock! P 4312 7 5 0 144 8 vP50_152

private theorem pP50_144 :
    Dense.pack ((P.drop 144).take 8) 4312 7 5 0 vP50_152 = vP50_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_144 : Dense.pack (P.drop 144) 4312 7 5 0 0 = vP50_144 :=
  Dense.suffix (start := 144) (count := 8) qP50_152 pP50_144

private noncomputable def vP50_136 : Nat :=
  sevenBlock! P 4312 7 5 0 136 8 vP50_144

private theorem pP50_136 :
    Dense.pack ((P.drop 136).take 8) 4312 7 5 0 vP50_144 = vP50_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_136 : Dense.pack (P.drop 136) 4312 7 5 0 0 = vP50_136 :=
  Dense.suffix (start := 136) (count := 8) qP50_144 pP50_136

private noncomputable def vP50_128 : Nat :=
  sevenBlock! P 4312 7 5 0 128 8 vP50_136

private theorem pP50_128 :
    Dense.pack ((P.drop 128).take 8) 4312 7 5 0 vP50_136 = vP50_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_128 : Dense.pack (P.drop 128) 4312 7 5 0 0 = vP50_128 :=
  Dense.suffix (start := 128) (count := 8) qP50_136 pP50_128

private noncomputable def vP50_120 : Nat :=
  sevenBlock! P 4312 7 5 0 120 8 vP50_128

private theorem pP50_120 :
    Dense.pack ((P.drop 120).take 8) 4312 7 5 0 vP50_128 = vP50_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_120 : Dense.pack (P.drop 120) 4312 7 5 0 0 = vP50_120 :=
  Dense.suffix (start := 120) (count := 8) qP50_128 pP50_120

private noncomputable def vP50_112 : Nat :=
  sevenBlock! P 4312 7 5 0 112 8 vP50_120

private theorem pP50_112 :
    Dense.pack ((P.drop 112).take 8) 4312 7 5 0 vP50_120 = vP50_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_112 : Dense.pack (P.drop 112) 4312 7 5 0 0 = vP50_112 :=
  Dense.suffix (start := 112) (count := 8) qP50_120 pP50_112

private noncomputable def vP50_104 : Nat :=
  sevenBlock! P 4312 7 5 0 104 8 vP50_112

private theorem pP50_104 :
    Dense.pack ((P.drop 104).take 8) 4312 7 5 0 vP50_112 = vP50_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_104 : Dense.pack (P.drop 104) 4312 7 5 0 0 = vP50_104 :=
  Dense.suffix (start := 104) (count := 8) qP50_112 pP50_104

private noncomputable def vP50_96 : Nat :=
  sevenBlock! P 4312 7 5 0 96 8 vP50_104

private theorem pP50_96 :
    Dense.pack ((P.drop 96).take 8) 4312 7 5 0 vP50_104 = vP50_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_96 : Dense.pack (P.drop 96) 4312 7 5 0 0 = vP50_96 :=
  Dense.suffix (start := 96) (count := 8) qP50_104 pP50_96

private noncomputable def vP50_88 : Nat :=
  sevenBlock! P 4312 7 5 0 88 8 vP50_96

private theorem pP50_88 :
    Dense.pack ((P.drop 88).take 8) 4312 7 5 0 vP50_96 = vP50_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_88 : Dense.pack (P.drop 88) 4312 7 5 0 0 = vP50_88 :=
  Dense.suffix (start := 88) (count := 8) qP50_96 pP50_88

private noncomputable def vP50_80 : Nat :=
  sevenBlock! P 4312 7 5 0 80 8 vP50_88

private theorem pP50_80 :
    Dense.pack ((P.drop 80).take 8) 4312 7 5 0 vP50_88 = vP50_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_80 : Dense.pack (P.drop 80) 4312 7 5 0 0 = vP50_80 :=
  Dense.suffix (start := 80) (count := 8) qP50_88 pP50_80

private noncomputable def vP50_72 : Nat :=
  sevenBlock! P 4312 7 5 0 72 8 vP50_80

private theorem pP50_72 :
    Dense.pack ((P.drop 72).take 8) 4312 7 5 0 vP50_80 = vP50_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_72 : Dense.pack (P.drop 72) 4312 7 5 0 0 = vP50_72 :=
  Dense.suffix (start := 72) (count := 8) qP50_80 pP50_72

private noncomputable def vP50_64 : Nat :=
  sevenBlock! P 4312 7 5 0 64 8 vP50_72

private theorem pP50_64 :
    Dense.pack ((P.drop 64).take 8) 4312 7 5 0 vP50_72 = vP50_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_64 : Dense.pack (P.drop 64) 4312 7 5 0 0 = vP50_64 :=
  Dense.suffix (start := 64) (count := 8) qP50_72 pP50_64

private noncomputable def vP50_56 : Nat :=
  sevenBlock! P 4312 7 5 0 56 8 vP50_64

private theorem pP50_56 :
    Dense.pack ((P.drop 56).take 8) 4312 7 5 0 vP50_64 = vP50_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_56 : Dense.pack (P.drop 56) 4312 7 5 0 0 = vP50_56 :=
  Dense.suffix (start := 56) (count := 8) qP50_64 pP50_56

private noncomputable def vP50_48 : Nat :=
  sevenBlock! P 4312 7 5 0 48 8 vP50_56

private theorem pP50_48 :
    Dense.pack ((P.drop 48).take 8) 4312 7 5 0 vP50_56 = vP50_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_48 : Dense.pack (P.drop 48) 4312 7 5 0 0 = vP50_48 :=
  Dense.suffix (start := 48) (count := 8) qP50_56 pP50_48

private noncomputable def vP50_40 : Nat :=
  sevenBlock! P 4312 7 5 0 40 8 vP50_48

private theorem pP50_40 :
    Dense.pack ((P.drop 40).take 8) 4312 7 5 0 vP50_48 = vP50_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_40 : Dense.pack (P.drop 40) 4312 7 5 0 0 = vP50_40 :=
  Dense.suffix (start := 40) (count := 8) qP50_48 pP50_40

private noncomputable def vP50_32 : Nat :=
  sevenBlock! P 4312 7 5 0 32 8 vP50_40

private theorem pP50_32 :
    Dense.pack ((P.drop 32).take 8) 4312 7 5 0 vP50_40 = vP50_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_32 : Dense.pack (P.drop 32) 4312 7 5 0 0 = vP50_32 :=
  Dense.suffix (start := 32) (count := 8) qP50_40 pP50_32

private noncomputable def vP50_24 : Nat :=
  sevenBlock! P 4312 7 5 0 24 8 vP50_32

private theorem pP50_24 :
    Dense.pack ((P.drop 24).take 8) 4312 7 5 0 vP50_32 = vP50_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_24 : Dense.pack (P.drop 24) 4312 7 5 0 0 = vP50_24 :=
  Dense.suffix (start := 24) (count := 8) qP50_32 pP50_24

private noncomputable def vP50_16 : Nat :=
  sevenBlock! P 4312 7 5 0 16 8 vP50_24

private theorem pP50_16 :
    Dense.pack ((P.drop 16).take 8) 4312 7 5 0 vP50_24 = vP50_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_16 : Dense.pack (P.drop 16) 4312 7 5 0 0 = vP50_16 :=
  Dense.suffix (start := 16) (count := 8) qP50_24 pP50_16

private noncomputable def vP50_8 : Nat :=
  sevenBlock! P 4312 7 5 0 8 8 vP50_16

private theorem pP50_8 :
    Dense.pack ((P.drop 8).take 8) 4312 7 5 0 vP50_16 = vP50_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_8 : Dense.pack (P.drop 8) 4312 7 5 0 0 = vP50_8 :=
  Dense.suffix (start := 8) (count := 8) qP50_16 pP50_8

private noncomputable def vP50_0 : Nat :=
  sevenBlock! P 4312 7 5 0 0 8 vP50_8

private theorem pP50_0 : Dense.pack (P.take 8) 4312 7 5 0 vP50_8 = vP50_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP50_0 : Dense.pack P 4312 7 5 0 0 = vP50_0 :=
  Dense.first (count := 8) qP50_8 pP50_0

private noncomputable def vQ50_168 : Nat :=
  sevenBlock! Q 4312 7 5 0 168 5 0

private theorem qQ50_168 : Dense.pack (Q.drop 168) 4312 7 5 0 0 = vQ50_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ50_160 : Nat :=
  sevenBlock! Q 4312 7 5 0 160 8 vQ50_168

private theorem pQ50_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 7 5 0 vQ50_168 = vQ50_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_160 : Dense.pack (Q.drop 160) 4312 7 5 0 0 = vQ50_160 :=
  Dense.suffix (start := 160) (count := 8) qQ50_168 pQ50_160

private noncomputable def vQ50_152 : Nat :=
  sevenBlock! Q 4312 7 5 0 152 8 vQ50_160

private theorem pQ50_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 7 5 0 vQ50_160 = vQ50_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_152 : Dense.pack (Q.drop 152) 4312 7 5 0 0 = vQ50_152 :=
  Dense.suffix (start := 152) (count := 8) qQ50_160 pQ50_152

private noncomputable def vQ50_144 : Nat :=
  sevenBlock! Q 4312 7 5 0 144 8 vQ50_152

private theorem pQ50_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 7 5 0 vQ50_152 = vQ50_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_144 : Dense.pack (Q.drop 144) 4312 7 5 0 0 = vQ50_144 :=
  Dense.suffix (start := 144) (count := 8) qQ50_152 pQ50_144

private noncomputable def vQ50_136 : Nat :=
  sevenBlock! Q 4312 7 5 0 136 8 vQ50_144

private theorem pQ50_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 7 5 0 vQ50_144 = vQ50_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_136 : Dense.pack (Q.drop 136) 4312 7 5 0 0 = vQ50_136 :=
  Dense.suffix (start := 136) (count := 8) qQ50_144 pQ50_136

private noncomputable def vQ50_128 : Nat :=
  sevenBlock! Q 4312 7 5 0 128 8 vQ50_136

private theorem pQ50_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 7 5 0 vQ50_136 = vQ50_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_128 : Dense.pack (Q.drop 128) 4312 7 5 0 0 = vQ50_128 :=
  Dense.suffix (start := 128) (count := 8) qQ50_136 pQ50_128

private noncomputable def vQ50_120 : Nat :=
  sevenBlock! Q 4312 7 5 0 120 8 vQ50_128

private theorem pQ50_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 7 5 0 vQ50_128 = vQ50_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_120 : Dense.pack (Q.drop 120) 4312 7 5 0 0 = vQ50_120 :=
  Dense.suffix (start := 120) (count := 8) qQ50_128 pQ50_120

private noncomputable def vQ50_112 : Nat :=
  sevenBlock! Q 4312 7 5 0 112 8 vQ50_120

private theorem pQ50_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 7 5 0 vQ50_120 = vQ50_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_112 : Dense.pack (Q.drop 112) 4312 7 5 0 0 = vQ50_112 :=
  Dense.suffix (start := 112) (count := 8) qQ50_120 pQ50_112

private noncomputable def vQ50_104 : Nat :=
  sevenBlock! Q 4312 7 5 0 104 8 vQ50_112

private theorem pQ50_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 7 5 0 vQ50_112 = vQ50_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_104 : Dense.pack (Q.drop 104) 4312 7 5 0 0 = vQ50_104 :=
  Dense.suffix (start := 104) (count := 8) qQ50_112 pQ50_104

private noncomputable def vQ50_96 : Nat :=
  sevenBlock! Q 4312 7 5 0 96 8 vQ50_104

private theorem pQ50_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 7 5 0 vQ50_104 = vQ50_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_96 : Dense.pack (Q.drop 96) 4312 7 5 0 0 = vQ50_96 :=
  Dense.suffix (start := 96) (count := 8) qQ50_104 pQ50_96

private noncomputable def vQ50_88 : Nat :=
  sevenBlock! Q 4312 7 5 0 88 8 vQ50_96

private theorem pQ50_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 7 5 0 vQ50_96 = vQ50_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_88 : Dense.pack (Q.drop 88) 4312 7 5 0 0 = vQ50_88 :=
  Dense.suffix (start := 88) (count := 8) qQ50_96 pQ50_88

private noncomputable def vQ50_80 : Nat :=
  sevenBlock! Q 4312 7 5 0 80 8 vQ50_88

private theorem pQ50_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 7 5 0 vQ50_88 = vQ50_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_80 : Dense.pack (Q.drop 80) 4312 7 5 0 0 = vQ50_80 :=
  Dense.suffix (start := 80) (count := 8) qQ50_88 pQ50_80

private noncomputable def vQ50_72 : Nat :=
  sevenBlock! Q 4312 7 5 0 72 8 vQ50_80

private theorem pQ50_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 7 5 0 vQ50_80 = vQ50_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_72 : Dense.pack (Q.drop 72) 4312 7 5 0 0 = vQ50_72 :=
  Dense.suffix (start := 72) (count := 8) qQ50_80 pQ50_72

private noncomputable def vQ50_64 : Nat :=
  sevenBlock! Q 4312 7 5 0 64 8 vQ50_72

private theorem pQ50_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 7 5 0 vQ50_72 = vQ50_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_64 : Dense.pack (Q.drop 64) 4312 7 5 0 0 = vQ50_64 :=
  Dense.suffix (start := 64) (count := 8) qQ50_72 pQ50_64

private noncomputable def vQ50_56 : Nat :=
  sevenBlock! Q 4312 7 5 0 56 8 vQ50_64

private theorem pQ50_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 7 5 0 vQ50_64 = vQ50_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_56 : Dense.pack (Q.drop 56) 4312 7 5 0 0 = vQ50_56 :=
  Dense.suffix (start := 56) (count := 8) qQ50_64 pQ50_56

private noncomputable def vQ50_48 : Nat :=
  sevenBlock! Q 4312 7 5 0 48 8 vQ50_56

private theorem pQ50_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 7 5 0 vQ50_56 = vQ50_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_48 : Dense.pack (Q.drop 48) 4312 7 5 0 0 = vQ50_48 :=
  Dense.suffix (start := 48) (count := 8) qQ50_56 pQ50_48

private noncomputable def vQ50_40 : Nat :=
  sevenBlock! Q 4312 7 5 0 40 8 vQ50_48

private theorem pQ50_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 7 5 0 vQ50_48 = vQ50_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_40 : Dense.pack (Q.drop 40) 4312 7 5 0 0 = vQ50_40 :=
  Dense.suffix (start := 40) (count := 8) qQ50_48 pQ50_40

private noncomputable def vQ50_32 : Nat :=
  sevenBlock! Q 4312 7 5 0 32 8 vQ50_40

private theorem pQ50_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 7 5 0 vQ50_40 = vQ50_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_32 : Dense.pack (Q.drop 32) 4312 7 5 0 0 = vQ50_32 :=
  Dense.suffix (start := 32) (count := 8) qQ50_40 pQ50_32

private noncomputable def vQ50_24 : Nat :=
  sevenBlock! Q 4312 7 5 0 24 8 vQ50_32

private theorem pQ50_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 7 5 0 vQ50_32 = vQ50_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_24 : Dense.pack (Q.drop 24) 4312 7 5 0 0 = vQ50_24 :=
  Dense.suffix (start := 24) (count := 8) qQ50_32 pQ50_24

private noncomputable def vQ50_16 : Nat :=
  sevenBlock! Q 4312 7 5 0 16 8 vQ50_24

private theorem pQ50_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 7 5 0 vQ50_24 = vQ50_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_16 : Dense.pack (Q.drop 16) 4312 7 5 0 0 = vQ50_16 :=
  Dense.suffix (start := 16) (count := 8) qQ50_24 pQ50_16

private noncomputable def vQ50_8 : Nat :=
  sevenBlock! Q 4312 7 5 0 8 8 vQ50_16

private theorem pQ50_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 7 5 0 vQ50_16 = vQ50_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_8 : Dense.pack (Q.drop 8) 4312 7 5 0 0 = vQ50_8 :=
  Dense.suffix (start := 8) (count := 8) qQ50_16 pQ50_8

private theorem pQ50_0 : Dense.pack (Q.take 8) 4312 7 5 0 vQ50_8 = vP50_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ50_0 : Dense.pack Q 4312 7 5 0 0 = vP50_0 :=
  Dense.first (count := 8) qQ50_8 pQ50_0

theorem joinedB50 : Dense.widePack P 4312 7 5 0 0 = Dense.widePack Q 4312 7 5 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP50_0.trans qQ50_0.symm

private noncomputable def vP51_168 : Nat :=
  sevenBlock! P 4312 20 5 1 168 5 0

private theorem qP51_168 : Dense.pack (P.drop 168) 4312 20 5 1 0 = vP51_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP51_160 : Nat :=
  sevenBlock! P 4312 20 5 1 160 8 vP51_168

private theorem pP51_160 :
    Dense.pack ((P.drop 160).take 8) 4312 20 5 1 vP51_168 = vP51_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_160 : Dense.pack (P.drop 160) 4312 20 5 1 0 = vP51_160 :=
  Dense.suffix (start := 160) (count := 8) qP51_168 pP51_160

private noncomputable def vP51_152 : Nat :=
  sevenBlock! P 4312 20 5 1 152 8 vP51_160

private theorem pP51_152 :
    Dense.pack ((P.drop 152).take 8) 4312 20 5 1 vP51_160 = vP51_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_152 : Dense.pack (P.drop 152) 4312 20 5 1 0 = vP51_152 :=
  Dense.suffix (start := 152) (count := 8) qP51_160 pP51_152

private noncomputable def vP51_144 : Nat :=
  sevenBlock! P 4312 20 5 1 144 8 vP51_152

private theorem pP51_144 :
    Dense.pack ((P.drop 144).take 8) 4312 20 5 1 vP51_152 = vP51_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_144 : Dense.pack (P.drop 144) 4312 20 5 1 0 = vP51_144 :=
  Dense.suffix (start := 144) (count := 8) qP51_152 pP51_144

private noncomputable def vP51_136 : Nat :=
  sevenBlock! P 4312 20 5 1 136 8 vP51_144

private theorem pP51_136 :
    Dense.pack ((P.drop 136).take 8) 4312 20 5 1 vP51_144 = vP51_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_136 : Dense.pack (P.drop 136) 4312 20 5 1 0 = vP51_136 :=
  Dense.suffix (start := 136) (count := 8) qP51_144 pP51_136

private noncomputable def vP51_128 : Nat :=
  sevenBlock! P 4312 20 5 1 128 8 vP51_136

private theorem pP51_128 :
    Dense.pack ((P.drop 128).take 8) 4312 20 5 1 vP51_136 = vP51_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_128 : Dense.pack (P.drop 128) 4312 20 5 1 0 = vP51_128 :=
  Dense.suffix (start := 128) (count := 8) qP51_136 pP51_128

private noncomputable def vP51_120 : Nat :=
  sevenBlock! P 4312 20 5 1 120 8 vP51_128

private theorem pP51_120 :
    Dense.pack ((P.drop 120).take 8) 4312 20 5 1 vP51_128 = vP51_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_120 : Dense.pack (P.drop 120) 4312 20 5 1 0 = vP51_120 :=
  Dense.suffix (start := 120) (count := 8) qP51_128 pP51_120

private noncomputable def vP51_112 : Nat :=
  sevenBlock! P 4312 20 5 1 112 8 vP51_120

private theorem pP51_112 :
    Dense.pack ((P.drop 112).take 8) 4312 20 5 1 vP51_120 = vP51_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_112 : Dense.pack (P.drop 112) 4312 20 5 1 0 = vP51_112 :=
  Dense.suffix (start := 112) (count := 8) qP51_120 pP51_112

private noncomputable def vP51_104 : Nat :=
  sevenBlock! P 4312 20 5 1 104 8 vP51_112

private theorem pP51_104 :
    Dense.pack ((P.drop 104).take 8) 4312 20 5 1 vP51_112 = vP51_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_104 : Dense.pack (P.drop 104) 4312 20 5 1 0 = vP51_104 :=
  Dense.suffix (start := 104) (count := 8) qP51_112 pP51_104

private noncomputable def vP51_96 : Nat :=
  sevenBlock! P 4312 20 5 1 96 8 vP51_104

private theorem pP51_96 :
    Dense.pack ((P.drop 96).take 8) 4312 20 5 1 vP51_104 = vP51_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_96 : Dense.pack (P.drop 96) 4312 20 5 1 0 = vP51_96 :=
  Dense.suffix (start := 96) (count := 8) qP51_104 pP51_96

private noncomputable def vP51_88 : Nat :=
  sevenBlock! P 4312 20 5 1 88 8 vP51_96

private theorem pP51_88 :
    Dense.pack ((P.drop 88).take 8) 4312 20 5 1 vP51_96 = vP51_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_88 : Dense.pack (P.drop 88) 4312 20 5 1 0 = vP51_88 :=
  Dense.suffix (start := 88) (count := 8) qP51_96 pP51_88

private noncomputable def vP51_80 : Nat :=
  sevenBlock! P 4312 20 5 1 80 8 vP51_88

private theorem pP51_80 :
    Dense.pack ((P.drop 80).take 8) 4312 20 5 1 vP51_88 = vP51_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_80 : Dense.pack (P.drop 80) 4312 20 5 1 0 = vP51_80 :=
  Dense.suffix (start := 80) (count := 8) qP51_88 pP51_80

private noncomputable def vP51_72 : Nat :=
  sevenBlock! P 4312 20 5 1 72 8 vP51_80

private theorem pP51_72 :
    Dense.pack ((P.drop 72).take 8) 4312 20 5 1 vP51_80 = vP51_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_72 : Dense.pack (P.drop 72) 4312 20 5 1 0 = vP51_72 :=
  Dense.suffix (start := 72) (count := 8) qP51_80 pP51_72

private noncomputable def vP51_64 : Nat :=
  sevenBlock! P 4312 20 5 1 64 8 vP51_72

private theorem pP51_64 :
    Dense.pack ((P.drop 64).take 8) 4312 20 5 1 vP51_72 = vP51_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_64 : Dense.pack (P.drop 64) 4312 20 5 1 0 = vP51_64 :=
  Dense.suffix (start := 64) (count := 8) qP51_72 pP51_64

private noncomputable def vP51_56 : Nat :=
  sevenBlock! P 4312 20 5 1 56 8 vP51_64

private theorem pP51_56 :
    Dense.pack ((P.drop 56).take 8) 4312 20 5 1 vP51_64 = vP51_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_56 : Dense.pack (P.drop 56) 4312 20 5 1 0 = vP51_56 :=
  Dense.suffix (start := 56) (count := 8) qP51_64 pP51_56

private noncomputable def vP51_48 : Nat :=
  sevenBlock! P 4312 20 5 1 48 8 vP51_56

private theorem pP51_48 :
    Dense.pack ((P.drop 48).take 8) 4312 20 5 1 vP51_56 = vP51_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_48 : Dense.pack (P.drop 48) 4312 20 5 1 0 = vP51_48 :=
  Dense.suffix (start := 48) (count := 8) qP51_56 pP51_48

private noncomputable def vP51_40 : Nat :=
  sevenBlock! P 4312 20 5 1 40 8 vP51_48

private theorem pP51_40 :
    Dense.pack ((P.drop 40).take 8) 4312 20 5 1 vP51_48 = vP51_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_40 : Dense.pack (P.drop 40) 4312 20 5 1 0 = vP51_40 :=
  Dense.suffix (start := 40) (count := 8) qP51_48 pP51_40

private noncomputable def vP51_32 : Nat :=
  sevenBlock! P 4312 20 5 1 32 8 vP51_40

private theorem pP51_32 :
    Dense.pack ((P.drop 32).take 8) 4312 20 5 1 vP51_40 = vP51_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_32 : Dense.pack (P.drop 32) 4312 20 5 1 0 = vP51_32 :=
  Dense.suffix (start := 32) (count := 8) qP51_40 pP51_32

private noncomputable def vP51_24 : Nat :=
  sevenBlock! P 4312 20 5 1 24 8 vP51_32

private theorem pP51_24 :
    Dense.pack ((P.drop 24).take 8) 4312 20 5 1 vP51_32 = vP51_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_24 : Dense.pack (P.drop 24) 4312 20 5 1 0 = vP51_24 :=
  Dense.suffix (start := 24) (count := 8) qP51_32 pP51_24

private noncomputable def vP51_16 : Nat :=
  sevenBlock! P 4312 20 5 1 16 8 vP51_24

private theorem pP51_16 :
    Dense.pack ((P.drop 16).take 8) 4312 20 5 1 vP51_24 = vP51_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_16 : Dense.pack (P.drop 16) 4312 20 5 1 0 = vP51_16 :=
  Dense.suffix (start := 16) (count := 8) qP51_24 pP51_16

private noncomputable def vP51_8 : Nat :=
  sevenBlock! P 4312 20 5 1 8 8 vP51_16

private theorem pP51_8 :
    Dense.pack ((P.drop 8).take 8) 4312 20 5 1 vP51_16 = vP51_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_8 : Dense.pack (P.drop 8) 4312 20 5 1 0 = vP51_8 :=
  Dense.suffix (start := 8) (count := 8) qP51_16 pP51_8

private noncomputable def vP51_0 : Nat :=
  sevenBlock! P 4312 20 5 1 0 8 vP51_8

private theorem pP51_0 : Dense.pack (P.take 8) 4312 20 5 1 vP51_8 = vP51_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP51_0 : Dense.pack P 4312 20 5 1 0 = vP51_0 :=
  Dense.first (count := 8) qP51_8 pP51_0

private noncomputable def vQ51_168 : Nat :=
  sevenBlock! Q 4312 20 5 1 168 5 0

private theorem qQ51_168 : Dense.pack (Q.drop 168) 4312 20 5 1 0 = vQ51_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ51_160 : Nat :=
  sevenBlock! Q 4312 20 5 1 160 8 vQ51_168

private theorem pQ51_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 20 5 1 vQ51_168 = vQ51_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_160 : Dense.pack (Q.drop 160) 4312 20 5 1 0 = vQ51_160 :=
  Dense.suffix (start := 160) (count := 8) qQ51_168 pQ51_160

private noncomputable def vQ51_152 : Nat :=
  sevenBlock! Q 4312 20 5 1 152 8 vQ51_160

private theorem pQ51_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 20 5 1 vQ51_160 = vQ51_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_152 : Dense.pack (Q.drop 152) 4312 20 5 1 0 = vQ51_152 :=
  Dense.suffix (start := 152) (count := 8) qQ51_160 pQ51_152

private noncomputable def vQ51_144 : Nat :=
  sevenBlock! Q 4312 20 5 1 144 8 vQ51_152

private theorem pQ51_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 20 5 1 vQ51_152 = vQ51_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_144 : Dense.pack (Q.drop 144) 4312 20 5 1 0 = vQ51_144 :=
  Dense.suffix (start := 144) (count := 8) qQ51_152 pQ51_144

private noncomputable def vQ51_136 : Nat :=
  sevenBlock! Q 4312 20 5 1 136 8 vQ51_144

private theorem pQ51_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 20 5 1 vQ51_144 = vQ51_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_136 : Dense.pack (Q.drop 136) 4312 20 5 1 0 = vQ51_136 :=
  Dense.suffix (start := 136) (count := 8) qQ51_144 pQ51_136

private noncomputable def vQ51_128 : Nat :=
  sevenBlock! Q 4312 20 5 1 128 8 vQ51_136

private theorem pQ51_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 20 5 1 vQ51_136 = vQ51_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_128 : Dense.pack (Q.drop 128) 4312 20 5 1 0 = vQ51_128 :=
  Dense.suffix (start := 128) (count := 8) qQ51_136 pQ51_128

private noncomputable def vQ51_120 : Nat :=
  sevenBlock! Q 4312 20 5 1 120 8 vQ51_128

private theorem pQ51_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 20 5 1 vQ51_128 = vQ51_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_120 : Dense.pack (Q.drop 120) 4312 20 5 1 0 = vQ51_120 :=
  Dense.suffix (start := 120) (count := 8) qQ51_128 pQ51_120

private noncomputable def vQ51_112 : Nat :=
  sevenBlock! Q 4312 20 5 1 112 8 vQ51_120

private theorem pQ51_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 20 5 1 vQ51_120 = vQ51_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_112 : Dense.pack (Q.drop 112) 4312 20 5 1 0 = vQ51_112 :=
  Dense.suffix (start := 112) (count := 8) qQ51_120 pQ51_112

private noncomputable def vQ51_104 : Nat :=
  sevenBlock! Q 4312 20 5 1 104 8 vQ51_112

private theorem pQ51_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 20 5 1 vQ51_112 = vQ51_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_104 : Dense.pack (Q.drop 104) 4312 20 5 1 0 = vQ51_104 :=
  Dense.suffix (start := 104) (count := 8) qQ51_112 pQ51_104

private noncomputable def vQ51_96 : Nat :=
  sevenBlock! Q 4312 20 5 1 96 8 vQ51_104

private theorem pQ51_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 20 5 1 vQ51_104 = vQ51_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_96 : Dense.pack (Q.drop 96) 4312 20 5 1 0 = vQ51_96 :=
  Dense.suffix (start := 96) (count := 8) qQ51_104 pQ51_96

private noncomputable def vQ51_88 : Nat :=
  sevenBlock! Q 4312 20 5 1 88 8 vQ51_96

private theorem pQ51_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 20 5 1 vQ51_96 = vQ51_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_88 : Dense.pack (Q.drop 88) 4312 20 5 1 0 = vQ51_88 :=
  Dense.suffix (start := 88) (count := 8) qQ51_96 pQ51_88

private noncomputable def vQ51_80 : Nat :=
  sevenBlock! Q 4312 20 5 1 80 8 vQ51_88

private theorem pQ51_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 20 5 1 vQ51_88 = vQ51_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_80 : Dense.pack (Q.drop 80) 4312 20 5 1 0 = vQ51_80 :=
  Dense.suffix (start := 80) (count := 8) qQ51_88 pQ51_80

private noncomputable def vQ51_72 : Nat :=
  sevenBlock! Q 4312 20 5 1 72 8 vQ51_80

private theorem pQ51_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 20 5 1 vQ51_80 = vQ51_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_72 : Dense.pack (Q.drop 72) 4312 20 5 1 0 = vQ51_72 :=
  Dense.suffix (start := 72) (count := 8) qQ51_80 pQ51_72

private noncomputable def vQ51_64 : Nat :=
  sevenBlock! Q 4312 20 5 1 64 8 vQ51_72

private theorem pQ51_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 20 5 1 vQ51_72 = vQ51_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_64 : Dense.pack (Q.drop 64) 4312 20 5 1 0 = vQ51_64 :=
  Dense.suffix (start := 64) (count := 8) qQ51_72 pQ51_64

private noncomputable def vQ51_56 : Nat :=
  sevenBlock! Q 4312 20 5 1 56 8 vQ51_64

private theorem pQ51_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 20 5 1 vQ51_64 = vQ51_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_56 : Dense.pack (Q.drop 56) 4312 20 5 1 0 = vQ51_56 :=
  Dense.suffix (start := 56) (count := 8) qQ51_64 pQ51_56

private noncomputable def vQ51_48 : Nat :=
  sevenBlock! Q 4312 20 5 1 48 8 vQ51_56

private theorem pQ51_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 20 5 1 vQ51_56 = vQ51_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_48 : Dense.pack (Q.drop 48) 4312 20 5 1 0 = vQ51_48 :=
  Dense.suffix (start := 48) (count := 8) qQ51_56 pQ51_48

private noncomputable def vQ51_40 : Nat :=
  sevenBlock! Q 4312 20 5 1 40 8 vQ51_48

private theorem pQ51_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 20 5 1 vQ51_48 = vQ51_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_40 : Dense.pack (Q.drop 40) 4312 20 5 1 0 = vQ51_40 :=
  Dense.suffix (start := 40) (count := 8) qQ51_48 pQ51_40

private noncomputable def vQ51_32 : Nat :=
  sevenBlock! Q 4312 20 5 1 32 8 vQ51_40

private theorem pQ51_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 20 5 1 vQ51_40 = vQ51_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_32 : Dense.pack (Q.drop 32) 4312 20 5 1 0 = vQ51_32 :=
  Dense.suffix (start := 32) (count := 8) qQ51_40 pQ51_32

private noncomputable def vQ51_24 : Nat :=
  sevenBlock! Q 4312 20 5 1 24 8 vQ51_32

private theorem pQ51_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 20 5 1 vQ51_32 = vQ51_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_24 : Dense.pack (Q.drop 24) 4312 20 5 1 0 = vQ51_24 :=
  Dense.suffix (start := 24) (count := 8) qQ51_32 pQ51_24

private noncomputable def vQ51_16 : Nat :=
  sevenBlock! Q 4312 20 5 1 16 8 vQ51_24

private theorem pQ51_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 20 5 1 vQ51_24 = vQ51_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_16 : Dense.pack (Q.drop 16) 4312 20 5 1 0 = vQ51_16 :=
  Dense.suffix (start := 16) (count := 8) qQ51_24 pQ51_16

private noncomputable def vQ51_8 : Nat :=
  sevenBlock! Q 4312 20 5 1 8 8 vQ51_16

private theorem pQ51_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 20 5 1 vQ51_16 = vQ51_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_8 : Dense.pack (Q.drop 8) 4312 20 5 1 0 = vQ51_8 :=
  Dense.suffix (start := 8) (count := 8) qQ51_16 pQ51_8

private theorem pQ51_0 : Dense.pack (Q.take 8) 4312 20 5 1 vQ51_8 = vP51_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ51_0 : Dense.pack Q 4312 20 5 1 0 = vP51_0 :=
  Dense.first (count := 8) qQ51_8 pQ51_0

theorem joinedB51 : Dense.widePack P 4312 20 5 1 0 = Dense.widePack Q 4312 20 5 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP51_0.trans qQ51_0.symm

private noncomputable def vP52_168 : Nat :=
  sevenBlock! P 4312 23 5 2 168 5 0

private theorem qP52_168 : Dense.pack (P.drop 168) 4312 23 5 2 0 = vP52_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP52_160 : Nat :=
  sevenBlock! P 4312 23 5 2 160 8 vP52_168

private theorem pP52_160 :
    Dense.pack ((P.drop 160).take 8) 4312 23 5 2 vP52_168 = vP52_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_160 : Dense.pack (P.drop 160) 4312 23 5 2 0 = vP52_160 :=
  Dense.suffix (start := 160) (count := 8) qP52_168 pP52_160

private noncomputable def vP52_152 : Nat :=
  sevenBlock! P 4312 23 5 2 152 8 vP52_160

private theorem pP52_152 :
    Dense.pack ((P.drop 152).take 8) 4312 23 5 2 vP52_160 = vP52_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_152 : Dense.pack (P.drop 152) 4312 23 5 2 0 = vP52_152 :=
  Dense.suffix (start := 152) (count := 8) qP52_160 pP52_152

private noncomputable def vP52_144 : Nat :=
  sevenBlock! P 4312 23 5 2 144 8 vP52_152

private theorem pP52_144 :
    Dense.pack ((P.drop 144).take 8) 4312 23 5 2 vP52_152 = vP52_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_144 : Dense.pack (P.drop 144) 4312 23 5 2 0 = vP52_144 :=
  Dense.suffix (start := 144) (count := 8) qP52_152 pP52_144

private noncomputable def vP52_136 : Nat :=
  sevenBlock! P 4312 23 5 2 136 8 vP52_144

private theorem pP52_136 :
    Dense.pack ((P.drop 136).take 8) 4312 23 5 2 vP52_144 = vP52_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_136 : Dense.pack (P.drop 136) 4312 23 5 2 0 = vP52_136 :=
  Dense.suffix (start := 136) (count := 8) qP52_144 pP52_136

private noncomputable def vP52_128 : Nat :=
  sevenBlock! P 4312 23 5 2 128 8 vP52_136

private theorem pP52_128 :
    Dense.pack ((P.drop 128).take 8) 4312 23 5 2 vP52_136 = vP52_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_128 : Dense.pack (P.drop 128) 4312 23 5 2 0 = vP52_128 :=
  Dense.suffix (start := 128) (count := 8) qP52_136 pP52_128

private noncomputable def vP52_120 : Nat :=
  sevenBlock! P 4312 23 5 2 120 8 vP52_128

private theorem pP52_120 :
    Dense.pack ((P.drop 120).take 8) 4312 23 5 2 vP52_128 = vP52_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_120 : Dense.pack (P.drop 120) 4312 23 5 2 0 = vP52_120 :=
  Dense.suffix (start := 120) (count := 8) qP52_128 pP52_120

private noncomputable def vP52_112 : Nat :=
  sevenBlock! P 4312 23 5 2 112 8 vP52_120

private theorem pP52_112 :
    Dense.pack ((P.drop 112).take 8) 4312 23 5 2 vP52_120 = vP52_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_112 : Dense.pack (P.drop 112) 4312 23 5 2 0 = vP52_112 :=
  Dense.suffix (start := 112) (count := 8) qP52_120 pP52_112

private noncomputable def vP52_104 : Nat :=
  sevenBlock! P 4312 23 5 2 104 8 vP52_112

private theorem pP52_104 :
    Dense.pack ((P.drop 104).take 8) 4312 23 5 2 vP52_112 = vP52_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_104 : Dense.pack (P.drop 104) 4312 23 5 2 0 = vP52_104 :=
  Dense.suffix (start := 104) (count := 8) qP52_112 pP52_104

private noncomputable def vP52_96 : Nat :=
  sevenBlock! P 4312 23 5 2 96 8 vP52_104

private theorem pP52_96 :
    Dense.pack ((P.drop 96).take 8) 4312 23 5 2 vP52_104 = vP52_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_96 : Dense.pack (P.drop 96) 4312 23 5 2 0 = vP52_96 :=
  Dense.suffix (start := 96) (count := 8) qP52_104 pP52_96

private noncomputable def vP52_88 : Nat :=
  sevenBlock! P 4312 23 5 2 88 8 vP52_96

private theorem pP52_88 :
    Dense.pack ((P.drop 88).take 8) 4312 23 5 2 vP52_96 = vP52_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_88 : Dense.pack (P.drop 88) 4312 23 5 2 0 = vP52_88 :=
  Dense.suffix (start := 88) (count := 8) qP52_96 pP52_88

private noncomputable def vP52_80 : Nat :=
  sevenBlock! P 4312 23 5 2 80 8 vP52_88

private theorem pP52_80 :
    Dense.pack ((P.drop 80).take 8) 4312 23 5 2 vP52_88 = vP52_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_80 : Dense.pack (P.drop 80) 4312 23 5 2 0 = vP52_80 :=
  Dense.suffix (start := 80) (count := 8) qP52_88 pP52_80

private noncomputable def vP52_72 : Nat :=
  sevenBlock! P 4312 23 5 2 72 8 vP52_80

private theorem pP52_72 :
    Dense.pack ((P.drop 72).take 8) 4312 23 5 2 vP52_80 = vP52_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_72 : Dense.pack (P.drop 72) 4312 23 5 2 0 = vP52_72 :=
  Dense.suffix (start := 72) (count := 8) qP52_80 pP52_72

private noncomputable def vP52_64 : Nat :=
  sevenBlock! P 4312 23 5 2 64 8 vP52_72

private theorem pP52_64 :
    Dense.pack ((P.drop 64).take 8) 4312 23 5 2 vP52_72 = vP52_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_64 : Dense.pack (P.drop 64) 4312 23 5 2 0 = vP52_64 :=
  Dense.suffix (start := 64) (count := 8) qP52_72 pP52_64

private noncomputable def vP52_56 : Nat :=
  sevenBlock! P 4312 23 5 2 56 8 vP52_64

private theorem pP52_56 :
    Dense.pack ((P.drop 56).take 8) 4312 23 5 2 vP52_64 = vP52_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_56 : Dense.pack (P.drop 56) 4312 23 5 2 0 = vP52_56 :=
  Dense.suffix (start := 56) (count := 8) qP52_64 pP52_56

private noncomputable def vP52_48 : Nat :=
  sevenBlock! P 4312 23 5 2 48 8 vP52_56

private theorem pP52_48 :
    Dense.pack ((P.drop 48).take 8) 4312 23 5 2 vP52_56 = vP52_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_48 : Dense.pack (P.drop 48) 4312 23 5 2 0 = vP52_48 :=
  Dense.suffix (start := 48) (count := 8) qP52_56 pP52_48

private noncomputable def vP52_40 : Nat :=
  sevenBlock! P 4312 23 5 2 40 8 vP52_48

private theorem pP52_40 :
    Dense.pack ((P.drop 40).take 8) 4312 23 5 2 vP52_48 = vP52_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_40 : Dense.pack (P.drop 40) 4312 23 5 2 0 = vP52_40 :=
  Dense.suffix (start := 40) (count := 8) qP52_48 pP52_40

private noncomputable def vP52_32 : Nat :=
  sevenBlock! P 4312 23 5 2 32 8 vP52_40

private theorem pP52_32 :
    Dense.pack ((P.drop 32).take 8) 4312 23 5 2 vP52_40 = vP52_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_32 : Dense.pack (P.drop 32) 4312 23 5 2 0 = vP52_32 :=
  Dense.suffix (start := 32) (count := 8) qP52_40 pP52_32

private noncomputable def vP52_24 : Nat :=
  sevenBlock! P 4312 23 5 2 24 8 vP52_32

private theorem pP52_24 :
    Dense.pack ((P.drop 24).take 8) 4312 23 5 2 vP52_32 = vP52_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_24 : Dense.pack (P.drop 24) 4312 23 5 2 0 = vP52_24 :=
  Dense.suffix (start := 24) (count := 8) qP52_32 pP52_24

private noncomputable def vP52_16 : Nat :=
  sevenBlock! P 4312 23 5 2 16 8 vP52_24

private theorem pP52_16 :
    Dense.pack ((P.drop 16).take 8) 4312 23 5 2 vP52_24 = vP52_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_16 : Dense.pack (P.drop 16) 4312 23 5 2 0 = vP52_16 :=
  Dense.suffix (start := 16) (count := 8) qP52_24 pP52_16

private noncomputable def vP52_8 : Nat :=
  sevenBlock! P 4312 23 5 2 8 8 vP52_16

private theorem pP52_8 :
    Dense.pack ((P.drop 8).take 8) 4312 23 5 2 vP52_16 = vP52_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_8 : Dense.pack (P.drop 8) 4312 23 5 2 0 = vP52_8 :=
  Dense.suffix (start := 8) (count := 8) qP52_16 pP52_8

private noncomputable def vP52_0 : Nat :=
  sevenBlock! P 4312 23 5 2 0 8 vP52_8

private theorem pP52_0 : Dense.pack (P.take 8) 4312 23 5 2 vP52_8 = vP52_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP52_0 : Dense.pack P 4312 23 5 2 0 = vP52_0 :=
  Dense.first (count := 8) qP52_8 pP52_0

private noncomputable def vQ52_168 : Nat :=
  sevenBlock! Q 4312 23 5 2 168 5 0

private theorem qQ52_168 : Dense.pack (Q.drop 168) 4312 23 5 2 0 = vQ52_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ52_160 : Nat :=
  sevenBlock! Q 4312 23 5 2 160 8 vQ52_168

private theorem pQ52_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 23 5 2 vQ52_168 = vQ52_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_160 : Dense.pack (Q.drop 160) 4312 23 5 2 0 = vQ52_160 :=
  Dense.suffix (start := 160) (count := 8) qQ52_168 pQ52_160

private noncomputable def vQ52_152 : Nat :=
  sevenBlock! Q 4312 23 5 2 152 8 vQ52_160

private theorem pQ52_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 23 5 2 vQ52_160 = vQ52_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_152 : Dense.pack (Q.drop 152) 4312 23 5 2 0 = vQ52_152 :=
  Dense.suffix (start := 152) (count := 8) qQ52_160 pQ52_152

private noncomputable def vQ52_144 : Nat :=
  sevenBlock! Q 4312 23 5 2 144 8 vQ52_152

private theorem pQ52_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 23 5 2 vQ52_152 = vQ52_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_144 : Dense.pack (Q.drop 144) 4312 23 5 2 0 = vQ52_144 :=
  Dense.suffix (start := 144) (count := 8) qQ52_152 pQ52_144

private noncomputable def vQ52_136 : Nat :=
  sevenBlock! Q 4312 23 5 2 136 8 vQ52_144

private theorem pQ52_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 23 5 2 vQ52_144 = vQ52_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_136 : Dense.pack (Q.drop 136) 4312 23 5 2 0 = vQ52_136 :=
  Dense.suffix (start := 136) (count := 8) qQ52_144 pQ52_136

private noncomputable def vQ52_128 : Nat :=
  sevenBlock! Q 4312 23 5 2 128 8 vQ52_136

private theorem pQ52_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 23 5 2 vQ52_136 = vQ52_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_128 : Dense.pack (Q.drop 128) 4312 23 5 2 0 = vQ52_128 :=
  Dense.suffix (start := 128) (count := 8) qQ52_136 pQ52_128

private noncomputable def vQ52_120 : Nat :=
  sevenBlock! Q 4312 23 5 2 120 8 vQ52_128

private theorem pQ52_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 23 5 2 vQ52_128 = vQ52_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_120 : Dense.pack (Q.drop 120) 4312 23 5 2 0 = vQ52_120 :=
  Dense.suffix (start := 120) (count := 8) qQ52_128 pQ52_120

private noncomputable def vQ52_112 : Nat :=
  sevenBlock! Q 4312 23 5 2 112 8 vQ52_120

private theorem pQ52_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 23 5 2 vQ52_120 = vQ52_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_112 : Dense.pack (Q.drop 112) 4312 23 5 2 0 = vQ52_112 :=
  Dense.suffix (start := 112) (count := 8) qQ52_120 pQ52_112

private noncomputable def vQ52_104 : Nat :=
  sevenBlock! Q 4312 23 5 2 104 8 vQ52_112

private theorem pQ52_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 23 5 2 vQ52_112 = vQ52_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_104 : Dense.pack (Q.drop 104) 4312 23 5 2 0 = vQ52_104 :=
  Dense.suffix (start := 104) (count := 8) qQ52_112 pQ52_104

private noncomputable def vQ52_96 : Nat :=
  sevenBlock! Q 4312 23 5 2 96 8 vQ52_104

private theorem pQ52_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 23 5 2 vQ52_104 = vQ52_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_96 : Dense.pack (Q.drop 96) 4312 23 5 2 0 = vQ52_96 :=
  Dense.suffix (start := 96) (count := 8) qQ52_104 pQ52_96

private noncomputable def vQ52_88 : Nat :=
  sevenBlock! Q 4312 23 5 2 88 8 vQ52_96

private theorem pQ52_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 23 5 2 vQ52_96 = vQ52_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_88 : Dense.pack (Q.drop 88) 4312 23 5 2 0 = vQ52_88 :=
  Dense.suffix (start := 88) (count := 8) qQ52_96 pQ52_88

private noncomputable def vQ52_80 : Nat :=
  sevenBlock! Q 4312 23 5 2 80 8 vQ52_88

private theorem pQ52_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 23 5 2 vQ52_88 = vQ52_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_80 : Dense.pack (Q.drop 80) 4312 23 5 2 0 = vQ52_80 :=
  Dense.suffix (start := 80) (count := 8) qQ52_88 pQ52_80

private noncomputable def vQ52_72 : Nat :=
  sevenBlock! Q 4312 23 5 2 72 8 vQ52_80

private theorem pQ52_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 23 5 2 vQ52_80 = vQ52_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_72 : Dense.pack (Q.drop 72) 4312 23 5 2 0 = vQ52_72 :=
  Dense.suffix (start := 72) (count := 8) qQ52_80 pQ52_72

private noncomputable def vQ52_64 : Nat :=
  sevenBlock! Q 4312 23 5 2 64 8 vQ52_72

private theorem pQ52_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 23 5 2 vQ52_72 = vQ52_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_64 : Dense.pack (Q.drop 64) 4312 23 5 2 0 = vQ52_64 :=
  Dense.suffix (start := 64) (count := 8) qQ52_72 pQ52_64

private noncomputable def vQ52_56 : Nat :=
  sevenBlock! Q 4312 23 5 2 56 8 vQ52_64

private theorem pQ52_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 23 5 2 vQ52_64 = vQ52_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_56 : Dense.pack (Q.drop 56) 4312 23 5 2 0 = vQ52_56 :=
  Dense.suffix (start := 56) (count := 8) qQ52_64 pQ52_56

private noncomputable def vQ52_48 : Nat :=
  sevenBlock! Q 4312 23 5 2 48 8 vQ52_56

private theorem pQ52_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 23 5 2 vQ52_56 = vQ52_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_48 : Dense.pack (Q.drop 48) 4312 23 5 2 0 = vQ52_48 :=
  Dense.suffix (start := 48) (count := 8) qQ52_56 pQ52_48

private noncomputable def vQ52_40 : Nat :=
  sevenBlock! Q 4312 23 5 2 40 8 vQ52_48

private theorem pQ52_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 23 5 2 vQ52_48 = vQ52_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_40 : Dense.pack (Q.drop 40) 4312 23 5 2 0 = vQ52_40 :=
  Dense.suffix (start := 40) (count := 8) qQ52_48 pQ52_40

private noncomputable def vQ52_32 : Nat :=
  sevenBlock! Q 4312 23 5 2 32 8 vQ52_40

private theorem pQ52_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 23 5 2 vQ52_40 = vQ52_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_32 : Dense.pack (Q.drop 32) 4312 23 5 2 0 = vQ52_32 :=
  Dense.suffix (start := 32) (count := 8) qQ52_40 pQ52_32

private noncomputable def vQ52_24 : Nat :=
  sevenBlock! Q 4312 23 5 2 24 8 vQ52_32

private theorem pQ52_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 23 5 2 vQ52_32 = vQ52_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_24 : Dense.pack (Q.drop 24) 4312 23 5 2 0 = vQ52_24 :=
  Dense.suffix (start := 24) (count := 8) qQ52_32 pQ52_24

private noncomputable def vQ52_16 : Nat :=
  sevenBlock! Q 4312 23 5 2 16 8 vQ52_24

private theorem pQ52_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 23 5 2 vQ52_24 = vQ52_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_16 : Dense.pack (Q.drop 16) 4312 23 5 2 0 = vQ52_16 :=
  Dense.suffix (start := 16) (count := 8) qQ52_24 pQ52_16

private noncomputable def vQ52_8 : Nat :=
  sevenBlock! Q 4312 23 5 2 8 8 vQ52_16

private theorem pQ52_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 23 5 2 vQ52_16 = vQ52_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_8 : Dense.pack (Q.drop 8) 4312 23 5 2 0 = vQ52_8 :=
  Dense.suffix (start := 8) (count := 8) qQ52_16 pQ52_8

private theorem pQ52_0 : Dense.pack (Q.take 8) 4312 23 5 2 vQ52_8 = vP52_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ52_0 : Dense.pack Q 4312 23 5 2 0 = vP52_0 :=
  Dense.first (count := 8) qQ52_8 pQ52_0

theorem joinedB52 : Dense.widePack P 4312 23 5 2 0 = Dense.widePack Q 4312 23 5 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP52_0.trans qQ52_0.symm

end Erdos699.Peaks.Eight.P3150Case172
