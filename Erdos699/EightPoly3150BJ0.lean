module

public import Erdos699.EightPoly3150BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks with first coordinate 0
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.P3150Case172
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP00_168 : Nat :=
  sevenBlock! P 4312 16 0 0 168 5 0

private theorem qP00_168 : Dense.pack (P.drop 168) 4312 16 0 0 0 = vP00_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP00_160 : Nat :=
  sevenBlock! P 4312 16 0 0 160 8 vP00_168

private theorem pP00_160 :
    Dense.pack ((P.drop 160).take 8) 4312 16 0 0 vP00_168 = vP00_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_160 : Dense.pack (P.drop 160) 4312 16 0 0 0 = vP00_160 :=
  Dense.suffix (start := 160) (count := 8) qP00_168 pP00_160

private noncomputable def vP00_152 : Nat :=
  sevenBlock! P 4312 16 0 0 152 8 vP00_160

private theorem pP00_152 :
    Dense.pack ((P.drop 152).take 8) 4312 16 0 0 vP00_160 = vP00_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_152 : Dense.pack (P.drop 152) 4312 16 0 0 0 = vP00_152 :=
  Dense.suffix (start := 152) (count := 8) qP00_160 pP00_152

private noncomputable def vP00_144 : Nat :=
  sevenBlock! P 4312 16 0 0 144 8 vP00_152

private theorem pP00_144 :
    Dense.pack ((P.drop 144).take 8) 4312 16 0 0 vP00_152 = vP00_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_144 : Dense.pack (P.drop 144) 4312 16 0 0 0 = vP00_144 :=
  Dense.suffix (start := 144) (count := 8) qP00_152 pP00_144

private noncomputable def vP00_136 : Nat :=
  sevenBlock! P 4312 16 0 0 136 8 vP00_144

private theorem pP00_136 :
    Dense.pack ((P.drop 136).take 8) 4312 16 0 0 vP00_144 = vP00_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_136 : Dense.pack (P.drop 136) 4312 16 0 0 0 = vP00_136 :=
  Dense.suffix (start := 136) (count := 8) qP00_144 pP00_136

private noncomputable def vP00_128 : Nat :=
  sevenBlock! P 4312 16 0 0 128 8 vP00_136

private theorem pP00_128 :
    Dense.pack ((P.drop 128).take 8) 4312 16 0 0 vP00_136 = vP00_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_128 : Dense.pack (P.drop 128) 4312 16 0 0 0 = vP00_128 :=
  Dense.suffix (start := 128) (count := 8) qP00_136 pP00_128

private noncomputable def vP00_120 : Nat :=
  sevenBlock! P 4312 16 0 0 120 8 vP00_128

private theorem pP00_120 :
    Dense.pack ((P.drop 120).take 8) 4312 16 0 0 vP00_128 = vP00_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_120 : Dense.pack (P.drop 120) 4312 16 0 0 0 = vP00_120 :=
  Dense.suffix (start := 120) (count := 8) qP00_128 pP00_120

private noncomputable def vP00_112 : Nat :=
  sevenBlock! P 4312 16 0 0 112 8 vP00_120

private theorem pP00_112 :
    Dense.pack ((P.drop 112).take 8) 4312 16 0 0 vP00_120 = vP00_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_112 : Dense.pack (P.drop 112) 4312 16 0 0 0 = vP00_112 :=
  Dense.suffix (start := 112) (count := 8) qP00_120 pP00_112

private noncomputable def vP00_104 : Nat :=
  sevenBlock! P 4312 16 0 0 104 8 vP00_112

private theorem pP00_104 :
    Dense.pack ((P.drop 104).take 8) 4312 16 0 0 vP00_112 = vP00_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_104 : Dense.pack (P.drop 104) 4312 16 0 0 0 = vP00_104 :=
  Dense.suffix (start := 104) (count := 8) qP00_112 pP00_104

private noncomputable def vP00_96 : Nat :=
  sevenBlock! P 4312 16 0 0 96 8 vP00_104

private theorem pP00_96 :
    Dense.pack ((P.drop 96).take 8) 4312 16 0 0 vP00_104 = vP00_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_96 : Dense.pack (P.drop 96) 4312 16 0 0 0 = vP00_96 :=
  Dense.suffix (start := 96) (count := 8) qP00_104 pP00_96

private noncomputable def vP00_88 : Nat :=
  sevenBlock! P 4312 16 0 0 88 8 vP00_96

private theorem pP00_88 :
    Dense.pack ((P.drop 88).take 8) 4312 16 0 0 vP00_96 = vP00_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_88 : Dense.pack (P.drop 88) 4312 16 0 0 0 = vP00_88 :=
  Dense.suffix (start := 88) (count := 8) qP00_96 pP00_88

private noncomputable def vP00_80 : Nat :=
  sevenBlock! P 4312 16 0 0 80 8 vP00_88

private theorem pP00_80 :
    Dense.pack ((P.drop 80).take 8) 4312 16 0 0 vP00_88 = vP00_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_80 : Dense.pack (P.drop 80) 4312 16 0 0 0 = vP00_80 :=
  Dense.suffix (start := 80) (count := 8) qP00_88 pP00_80

private noncomputable def vP00_72 : Nat :=
  sevenBlock! P 4312 16 0 0 72 8 vP00_80

private theorem pP00_72 :
    Dense.pack ((P.drop 72).take 8) 4312 16 0 0 vP00_80 = vP00_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_72 : Dense.pack (P.drop 72) 4312 16 0 0 0 = vP00_72 :=
  Dense.suffix (start := 72) (count := 8) qP00_80 pP00_72

private noncomputable def vP00_64 : Nat :=
  sevenBlock! P 4312 16 0 0 64 8 vP00_72

private theorem pP00_64 :
    Dense.pack ((P.drop 64).take 8) 4312 16 0 0 vP00_72 = vP00_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_64 : Dense.pack (P.drop 64) 4312 16 0 0 0 = vP00_64 :=
  Dense.suffix (start := 64) (count := 8) qP00_72 pP00_64

private noncomputable def vP00_56 : Nat :=
  sevenBlock! P 4312 16 0 0 56 8 vP00_64

private theorem pP00_56 :
    Dense.pack ((P.drop 56).take 8) 4312 16 0 0 vP00_64 = vP00_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_56 : Dense.pack (P.drop 56) 4312 16 0 0 0 = vP00_56 :=
  Dense.suffix (start := 56) (count := 8) qP00_64 pP00_56

private noncomputable def vP00_48 : Nat :=
  sevenBlock! P 4312 16 0 0 48 8 vP00_56

private theorem pP00_48 :
    Dense.pack ((P.drop 48).take 8) 4312 16 0 0 vP00_56 = vP00_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_48 : Dense.pack (P.drop 48) 4312 16 0 0 0 = vP00_48 :=
  Dense.suffix (start := 48) (count := 8) qP00_56 pP00_48

private noncomputable def vP00_40 : Nat :=
  sevenBlock! P 4312 16 0 0 40 8 vP00_48

private theorem pP00_40 :
    Dense.pack ((P.drop 40).take 8) 4312 16 0 0 vP00_48 = vP00_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_40 : Dense.pack (P.drop 40) 4312 16 0 0 0 = vP00_40 :=
  Dense.suffix (start := 40) (count := 8) qP00_48 pP00_40

private noncomputable def vP00_32 : Nat :=
  sevenBlock! P 4312 16 0 0 32 8 vP00_40

private theorem pP00_32 :
    Dense.pack ((P.drop 32).take 8) 4312 16 0 0 vP00_40 = vP00_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_32 : Dense.pack (P.drop 32) 4312 16 0 0 0 = vP00_32 :=
  Dense.suffix (start := 32) (count := 8) qP00_40 pP00_32

private noncomputable def vP00_24 : Nat :=
  sevenBlock! P 4312 16 0 0 24 8 vP00_32

private theorem pP00_24 :
    Dense.pack ((P.drop 24).take 8) 4312 16 0 0 vP00_32 = vP00_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_24 : Dense.pack (P.drop 24) 4312 16 0 0 0 = vP00_24 :=
  Dense.suffix (start := 24) (count := 8) qP00_32 pP00_24

private noncomputable def vP00_16 : Nat :=
  sevenBlock! P 4312 16 0 0 16 8 vP00_24

private theorem pP00_16 :
    Dense.pack ((P.drop 16).take 8) 4312 16 0 0 vP00_24 = vP00_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_16 : Dense.pack (P.drop 16) 4312 16 0 0 0 = vP00_16 :=
  Dense.suffix (start := 16) (count := 8) qP00_24 pP00_16

private noncomputable def vP00_8 : Nat :=
  sevenBlock! P 4312 16 0 0 8 8 vP00_16

private theorem pP00_8 :
    Dense.pack ((P.drop 8).take 8) 4312 16 0 0 vP00_16 = vP00_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_8 : Dense.pack (P.drop 8) 4312 16 0 0 0 = vP00_8 :=
  Dense.suffix (start := 8) (count := 8) qP00_16 pP00_8

private noncomputable def vP00_0 : Nat :=
  sevenBlock! P 4312 16 0 0 0 8 vP00_8

private theorem pP00_0 : Dense.pack (P.take 8) 4312 16 0 0 vP00_8 = vP00_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_0 : Dense.pack P 4312 16 0 0 0 = vP00_0 :=
  Dense.first (count := 8) qP00_8 pP00_0

private noncomputable def vQ00_168 : Nat :=
  sevenBlock! Q 4312 16 0 0 168 5 0

private theorem qQ00_168 : Dense.pack (Q.drop 168) 4312 16 0 0 0 = vQ00_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ00_160 : Nat :=
  sevenBlock! Q 4312 16 0 0 160 8 vQ00_168

private theorem pQ00_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 16 0 0 vQ00_168 = vQ00_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_160 : Dense.pack (Q.drop 160) 4312 16 0 0 0 = vQ00_160 :=
  Dense.suffix (start := 160) (count := 8) qQ00_168 pQ00_160

private noncomputable def vQ00_152 : Nat :=
  sevenBlock! Q 4312 16 0 0 152 8 vQ00_160

private theorem pQ00_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 16 0 0 vQ00_160 = vQ00_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_152 : Dense.pack (Q.drop 152) 4312 16 0 0 0 = vQ00_152 :=
  Dense.suffix (start := 152) (count := 8) qQ00_160 pQ00_152

private noncomputable def vQ00_144 : Nat :=
  sevenBlock! Q 4312 16 0 0 144 8 vQ00_152

private theorem pQ00_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 16 0 0 vQ00_152 = vQ00_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_144 : Dense.pack (Q.drop 144) 4312 16 0 0 0 = vQ00_144 :=
  Dense.suffix (start := 144) (count := 8) qQ00_152 pQ00_144

private noncomputable def vQ00_136 : Nat :=
  sevenBlock! Q 4312 16 0 0 136 8 vQ00_144

private theorem pQ00_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 16 0 0 vQ00_144 = vQ00_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_136 : Dense.pack (Q.drop 136) 4312 16 0 0 0 = vQ00_136 :=
  Dense.suffix (start := 136) (count := 8) qQ00_144 pQ00_136

private noncomputable def vQ00_128 : Nat :=
  sevenBlock! Q 4312 16 0 0 128 8 vQ00_136

private theorem pQ00_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 16 0 0 vQ00_136 = vQ00_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_128 : Dense.pack (Q.drop 128) 4312 16 0 0 0 = vQ00_128 :=
  Dense.suffix (start := 128) (count := 8) qQ00_136 pQ00_128

private noncomputable def vQ00_120 : Nat :=
  sevenBlock! Q 4312 16 0 0 120 8 vQ00_128

private theorem pQ00_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 16 0 0 vQ00_128 = vQ00_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_120 : Dense.pack (Q.drop 120) 4312 16 0 0 0 = vQ00_120 :=
  Dense.suffix (start := 120) (count := 8) qQ00_128 pQ00_120

private noncomputable def vQ00_112 : Nat :=
  sevenBlock! Q 4312 16 0 0 112 8 vQ00_120

private theorem pQ00_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 16 0 0 vQ00_120 = vQ00_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_112 : Dense.pack (Q.drop 112) 4312 16 0 0 0 = vQ00_112 :=
  Dense.suffix (start := 112) (count := 8) qQ00_120 pQ00_112

private noncomputable def vQ00_104 : Nat :=
  sevenBlock! Q 4312 16 0 0 104 8 vQ00_112

private theorem pQ00_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 16 0 0 vQ00_112 = vQ00_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_104 : Dense.pack (Q.drop 104) 4312 16 0 0 0 = vQ00_104 :=
  Dense.suffix (start := 104) (count := 8) qQ00_112 pQ00_104

private noncomputable def vQ00_96 : Nat :=
  sevenBlock! Q 4312 16 0 0 96 8 vQ00_104

private theorem pQ00_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 16 0 0 vQ00_104 = vQ00_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_96 : Dense.pack (Q.drop 96) 4312 16 0 0 0 = vQ00_96 :=
  Dense.suffix (start := 96) (count := 8) qQ00_104 pQ00_96

private noncomputable def vQ00_88 : Nat :=
  sevenBlock! Q 4312 16 0 0 88 8 vQ00_96

private theorem pQ00_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 16 0 0 vQ00_96 = vQ00_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_88 : Dense.pack (Q.drop 88) 4312 16 0 0 0 = vQ00_88 :=
  Dense.suffix (start := 88) (count := 8) qQ00_96 pQ00_88

private noncomputable def vQ00_80 : Nat :=
  sevenBlock! Q 4312 16 0 0 80 8 vQ00_88

private theorem pQ00_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 16 0 0 vQ00_88 = vQ00_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_80 : Dense.pack (Q.drop 80) 4312 16 0 0 0 = vQ00_80 :=
  Dense.suffix (start := 80) (count := 8) qQ00_88 pQ00_80

private noncomputable def vQ00_72 : Nat :=
  sevenBlock! Q 4312 16 0 0 72 8 vQ00_80

private theorem pQ00_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 16 0 0 vQ00_80 = vQ00_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_72 : Dense.pack (Q.drop 72) 4312 16 0 0 0 = vQ00_72 :=
  Dense.suffix (start := 72) (count := 8) qQ00_80 pQ00_72

private noncomputable def vQ00_64 : Nat :=
  sevenBlock! Q 4312 16 0 0 64 8 vQ00_72

private theorem pQ00_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 16 0 0 vQ00_72 = vQ00_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_64 : Dense.pack (Q.drop 64) 4312 16 0 0 0 = vQ00_64 :=
  Dense.suffix (start := 64) (count := 8) qQ00_72 pQ00_64

private noncomputable def vQ00_56 : Nat :=
  sevenBlock! Q 4312 16 0 0 56 8 vQ00_64

private theorem pQ00_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 16 0 0 vQ00_64 = vQ00_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_56 : Dense.pack (Q.drop 56) 4312 16 0 0 0 = vQ00_56 :=
  Dense.suffix (start := 56) (count := 8) qQ00_64 pQ00_56

private noncomputable def vQ00_48 : Nat :=
  sevenBlock! Q 4312 16 0 0 48 8 vQ00_56

private theorem pQ00_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 16 0 0 vQ00_56 = vQ00_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_48 : Dense.pack (Q.drop 48) 4312 16 0 0 0 = vQ00_48 :=
  Dense.suffix (start := 48) (count := 8) qQ00_56 pQ00_48

private noncomputable def vQ00_40 : Nat :=
  sevenBlock! Q 4312 16 0 0 40 8 vQ00_48

private theorem pQ00_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 16 0 0 vQ00_48 = vQ00_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_40 : Dense.pack (Q.drop 40) 4312 16 0 0 0 = vQ00_40 :=
  Dense.suffix (start := 40) (count := 8) qQ00_48 pQ00_40

private noncomputable def vQ00_32 : Nat :=
  sevenBlock! Q 4312 16 0 0 32 8 vQ00_40

private theorem pQ00_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 16 0 0 vQ00_40 = vQ00_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_32 : Dense.pack (Q.drop 32) 4312 16 0 0 0 = vQ00_32 :=
  Dense.suffix (start := 32) (count := 8) qQ00_40 pQ00_32

private noncomputable def vQ00_24 : Nat :=
  sevenBlock! Q 4312 16 0 0 24 8 vQ00_32

private theorem pQ00_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 16 0 0 vQ00_32 = vQ00_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_24 : Dense.pack (Q.drop 24) 4312 16 0 0 0 = vQ00_24 :=
  Dense.suffix (start := 24) (count := 8) qQ00_32 pQ00_24

private noncomputable def vQ00_16 : Nat :=
  sevenBlock! Q 4312 16 0 0 16 8 vQ00_24

private theorem pQ00_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 16 0 0 vQ00_24 = vQ00_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_16 : Dense.pack (Q.drop 16) 4312 16 0 0 0 = vQ00_16 :=
  Dense.suffix (start := 16) (count := 8) qQ00_24 pQ00_16

private noncomputable def vQ00_8 : Nat :=
  sevenBlock! Q 4312 16 0 0 8 8 vQ00_16

private theorem pQ00_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 16 0 0 vQ00_16 = vQ00_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_8 : Dense.pack (Q.drop 8) 4312 16 0 0 0 = vQ00_8 :=
  Dense.suffix (start := 8) (count := 8) qQ00_16 pQ00_8

private theorem pQ00_0 : Dense.pack (Q.take 8) 4312 16 0 0 vQ00_8 = vP00_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_0 : Dense.pack Q 4312 16 0 0 0 = vP00_0 :=
  Dense.first (count := 8) qQ00_8 pQ00_0

theorem joinedB00 : Dense.widePack P 4312 16 0 0 0 = Dense.widePack Q 4312 16 0 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP00_0.trans qQ00_0.symm

private noncomputable def vP01_168 : Nat :=
  sevenBlock! P 4312 13 0 1 168 5 0

private theorem qP01_168 : Dense.pack (P.drop 168) 4312 13 0 1 0 = vP01_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP01_160 : Nat :=
  sevenBlock! P 4312 13 0 1 160 8 vP01_168

private theorem pP01_160 :
    Dense.pack ((P.drop 160).take 8) 4312 13 0 1 vP01_168 = vP01_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_160 : Dense.pack (P.drop 160) 4312 13 0 1 0 = vP01_160 :=
  Dense.suffix (start := 160) (count := 8) qP01_168 pP01_160

private noncomputable def vP01_152 : Nat :=
  sevenBlock! P 4312 13 0 1 152 8 vP01_160

private theorem pP01_152 :
    Dense.pack ((P.drop 152).take 8) 4312 13 0 1 vP01_160 = vP01_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_152 : Dense.pack (P.drop 152) 4312 13 0 1 0 = vP01_152 :=
  Dense.suffix (start := 152) (count := 8) qP01_160 pP01_152

private noncomputable def vP01_144 : Nat :=
  sevenBlock! P 4312 13 0 1 144 8 vP01_152

private theorem pP01_144 :
    Dense.pack ((P.drop 144).take 8) 4312 13 0 1 vP01_152 = vP01_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_144 : Dense.pack (P.drop 144) 4312 13 0 1 0 = vP01_144 :=
  Dense.suffix (start := 144) (count := 8) qP01_152 pP01_144

private noncomputable def vP01_136 : Nat :=
  sevenBlock! P 4312 13 0 1 136 8 vP01_144

private theorem pP01_136 :
    Dense.pack ((P.drop 136).take 8) 4312 13 0 1 vP01_144 = vP01_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_136 : Dense.pack (P.drop 136) 4312 13 0 1 0 = vP01_136 :=
  Dense.suffix (start := 136) (count := 8) qP01_144 pP01_136

private noncomputable def vP01_128 : Nat :=
  sevenBlock! P 4312 13 0 1 128 8 vP01_136

private theorem pP01_128 :
    Dense.pack ((P.drop 128).take 8) 4312 13 0 1 vP01_136 = vP01_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_128 : Dense.pack (P.drop 128) 4312 13 0 1 0 = vP01_128 :=
  Dense.suffix (start := 128) (count := 8) qP01_136 pP01_128

private noncomputable def vP01_120 : Nat :=
  sevenBlock! P 4312 13 0 1 120 8 vP01_128

private theorem pP01_120 :
    Dense.pack ((P.drop 120).take 8) 4312 13 0 1 vP01_128 = vP01_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_120 : Dense.pack (P.drop 120) 4312 13 0 1 0 = vP01_120 :=
  Dense.suffix (start := 120) (count := 8) qP01_128 pP01_120

private noncomputable def vP01_112 : Nat :=
  sevenBlock! P 4312 13 0 1 112 8 vP01_120

private theorem pP01_112 :
    Dense.pack ((P.drop 112).take 8) 4312 13 0 1 vP01_120 = vP01_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_112 : Dense.pack (P.drop 112) 4312 13 0 1 0 = vP01_112 :=
  Dense.suffix (start := 112) (count := 8) qP01_120 pP01_112

private noncomputable def vP01_104 : Nat :=
  sevenBlock! P 4312 13 0 1 104 8 vP01_112

private theorem pP01_104 :
    Dense.pack ((P.drop 104).take 8) 4312 13 0 1 vP01_112 = vP01_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_104 : Dense.pack (P.drop 104) 4312 13 0 1 0 = vP01_104 :=
  Dense.suffix (start := 104) (count := 8) qP01_112 pP01_104

private noncomputable def vP01_96 : Nat :=
  sevenBlock! P 4312 13 0 1 96 8 vP01_104

private theorem pP01_96 :
    Dense.pack ((P.drop 96).take 8) 4312 13 0 1 vP01_104 = vP01_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_96 : Dense.pack (P.drop 96) 4312 13 0 1 0 = vP01_96 :=
  Dense.suffix (start := 96) (count := 8) qP01_104 pP01_96

private noncomputable def vP01_88 : Nat :=
  sevenBlock! P 4312 13 0 1 88 8 vP01_96

private theorem pP01_88 :
    Dense.pack ((P.drop 88).take 8) 4312 13 0 1 vP01_96 = vP01_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_88 : Dense.pack (P.drop 88) 4312 13 0 1 0 = vP01_88 :=
  Dense.suffix (start := 88) (count := 8) qP01_96 pP01_88

private noncomputable def vP01_80 : Nat :=
  sevenBlock! P 4312 13 0 1 80 8 vP01_88

private theorem pP01_80 :
    Dense.pack ((P.drop 80).take 8) 4312 13 0 1 vP01_88 = vP01_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_80 : Dense.pack (P.drop 80) 4312 13 0 1 0 = vP01_80 :=
  Dense.suffix (start := 80) (count := 8) qP01_88 pP01_80

private noncomputable def vP01_72 : Nat :=
  sevenBlock! P 4312 13 0 1 72 8 vP01_80

private theorem pP01_72 :
    Dense.pack ((P.drop 72).take 8) 4312 13 0 1 vP01_80 = vP01_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_72 : Dense.pack (P.drop 72) 4312 13 0 1 0 = vP01_72 :=
  Dense.suffix (start := 72) (count := 8) qP01_80 pP01_72

private noncomputable def vP01_64 : Nat :=
  sevenBlock! P 4312 13 0 1 64 8 vP01_72

private theorem pP01_64 :
    Dense.pack ((P.drop 64).take 8) 4312 13 0 1 vP01_72 = vP01_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_64 : Dense.pack (P.drop 64) 4312 13 0 1 0 = vP01_64 :=
  Dense.suffix (start := 64) (count := 8) qP01_72 pP01_64

private noncomputable def vP01_56 : Nat :=
  sevenBlock! P 4312 13 0 1 56 8 vP01_64

private theorem pP01_56 :
    Dense.pack ((P.drop 56).take 8) 4312 13 0 1 vP01_64 = vP01_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_56 : Dense.pack (P.drop 56) 4312 13 0 1 0 = vP01_56 :=
  Dense.suffix (start := 56) (count := 8) qP01_64 pP01_56

private noncomputable def vP01_48 : Nat :=
  sevenBlock! P 4312 13 0 1 48 8 vP01_56

private theorem pP01_48 :
    Dense.pack ((P.drop 48).take 8) 4312 13 0 1 vP01_56 = vP01_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_48 : Dense.pack (P.drop 48) 4312 13 0 1 0 = vP01_48 :=
  Dense.suffix (start := 48) (count := 8) qP01_56 pP01_48

private noncomputable def vP01_40 : Nat :=
  sevenBlock! P 4312 13 0 1 40 8 vP01_48

private theorem pP01_40 :
    Dense.pack ((P.drop 40).take 8) 4312 13 0 1 vP01_48 = vP01_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_40 : Dense.pack (P.drop 40) 4312 13 0 1 0 = vP01_40 :=
  Dense.suffix (start := 40) (count := 8) qP01_48 pP01_40

private noncomputable def vP01_32 : Nat :=
  sevenBlock! P 4312 13 0 1 32 8 vP01_40

private theorem pP01_32 :
    Dense.pack ((P.drop 32).take 8) 4312 13 0 1 vP01_40 = vP01_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_32 : Dense.pack (P.drop 32) 4312 13 0 1 0 = vP01_32 :=
  Dense.suffix (start := 32) (count := 8) qP01_40 pP01_32

private noncomputable def vP01_24 : Nat :=
  sevenBlock! P 4312 13 0 1 24 8 vP01_32

private theorem pP01_24 :
    Dense.pack ((P.drop 24).take 8) 4312 13 0 1 vP01_32 = vP01_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_24 : Dense.pack (P.drop 24) 4312 13 0 1 0 = vP01_24 :=
  Dense.suffix (start := 24) (count := 8) qP01_32 pP01_24

private noncomputable def vP01_16 : Nat :=
  sevenBlock! P 4312 13 0 1 16 8 vP01_24

private theorem pP01_16 :
    Dense.pack ((P.drop 16).take 8) 4312 13 0 1 vP01_24 = vP01_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_16 : Dense.pack (P.drop 16) 4312 13 0 1 0 = vP01_16 :=
  Dense.suffix (start := 16) (count := 8) qP01_24 pP01_16

private noncomputable def vP01_8 : Nat :=
  sevenBlock! P 4312 13 0 1 8 8 vP01_16

private theorem pP01_8 :
    Dense.pack ((P.drop 8).take 8) 4312 13 0 1 vP01_16 = vP01_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_8 : Dense.pack (P.drop 8) 4312 13 0 1 0 = vP01_8 :=
  Dense.suffix (start := 8) (count := 8) qP01_16 pP01_8

private noncomputable def vP01_0 : Nat :=
  sevenBlock! P 4312 13 0 1 0 8 vP01_8

private theorem pP01_0 : Dense.pack (P.take 8) 4312 13 0 1 vP01_8 = vP01_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_0 : Dense.pack P 4312 13 0 1 0 = vP01_0 :=
  Dense.first (count := 8) qP01_8 pP01_0

private noncomputable def vQ01_168 : Nat :=
  sevenBlock! Q 4312 13 0 1 168 5 0

private theorem qQ01_168 : Dense.pack (Q.drop 168) 4312 13 0 1 0 = vQ01_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ01_160 : Nat :=
  sevenBlock! Q 4312 13 0 1 160 8 vQ01_168

private theorem pQ01_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 13 0 1 vQ01_168 = vQ01_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_160 : Dense.pack (Q.drop 160) 4312 13 0 1 0 = vQ01_160 :=
  Dense.suffix (start := 160) (count := 8) qQ01_168 pQ01_160

private noncomputable def vQ01_152 : Nat :=
  sevenBlock! Q 4312 13 0 1 152 8 vQ01_160

private theorem pQ01_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 13 0 1 vQ01_160 = vQ01_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_152 : Dense.pack (Q.drop 152) 4312 13 0 1 0 = vQ01_152 :=
  Dense.suffix (start := 152) (count := 8) qQ01_160 pQ01_152

private noncomputable def vQ01_144 : Nat :=
  sevenBlock! Q 4312 13 0 1 144 8 vQ01_152

private theorem pQ01_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 13 0 1 vQ01_152 = vQ01_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_144 : Dense.pack (Q.drop 144) 4312 13 0 1 0 = vQ01_144 :=
  Dense.suffix (start := 144) (count := 8) qQ01_152 pQ01_144

private noncomputable def vQ01_136 : Nat :=
  sevenBlock! Q 4312 13 0 1 136 8 vQ01_144

private theorem pQ01_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 13 0 1 vQ01_144 = vQ01_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_136 : Dense.pack (Q.drop 136) 4312 13 0 1 0 = vQ01_136 :=
  Dense.suffix (start := 136) (count := 8) qQ01_144 pQ01_136

private noncomputable def vQ01_128 : Nat :=
  sevenBlock! Q 4312 13 0 1 128 8 vQ01_136

private theorem pQ01_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 13 0 1 vQ01_136 = vQ01_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_128 : Dense.pack (Q.drop 128) 4312 13 0 1 0 = vQ01_128 :=
  Dense.suffix (start := 128) (count := 8) qQ01_136 pQ01_128

private noncomputable def vQ01_120 : Nat :=
  sevenBlock! Q 4312 13 0 1 120 8 vQ01_128

private theorem pQ01_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 13 0 1 vQ01_128 = vQ01_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_120 : Dense.pack (Q.drop 120) 4312 13 0 1 0 = vQ01_120 :=
  Dense.suffix (start := 120) (count := 8) qQ01_128 pQ01_120

private noncomputable def vQ01_112 : Nat :=
  sevenBlock! Q 4312 13 0 1 112 8 vQ01_120

private theorem pQ01_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 13 0 1 vQ01_120 = vQ01_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_112 : Dense.pack (Q.drop 112) 4312 13 0 1 0 = vQ01_112 :=
  Dense.suffix (start := 112) (count := 8) qQ01_120 pQ01_112

private noncomputable def vQ01_104 : Nat :=
  sevenBlock! Q 4312 13 0 1 104 8 vQ01_112

private theorem pQ01_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 13 0 1 vQ01_112 = vQ01_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_104 : Dense.pack (Q.drop 104) 4312 13 0 1 0 = vQ01_104 :=
  Dense.suffix (start := 104) (count := 8) qQ01_112 pQ01_104

private noncomputable def vQ01_96 : Nat :=
  sevenBlock! Q 4312 13 0 1 96 8 vQ01_104

private theorem pQ01_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 13 0 1 vQ01_104 = vQ01_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_96 : Dense.pack (Q.drop 96) 4312 13 0 1 0 = vQ01_96 :=
  Dense.suffix (start := 96) (count := 8) qQ01_104 pQ01_96

private noncomputable def vQ01_88 : Nat :=
  sevenBlock! Q 4312 13 0 1 88 8 vQ01_96

private theorem pQ01_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 13 0 1 vQ01_96 = vQ01_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_88 : Dense.pack (Q.drop 88) 4312 13 0 1 0 = vQ01_88 :=
  Dense.suffix (start := 88) (count := 8) qQ01_96 pQ01_88

private noncomputable def vQ01_80 : Nat :=
  sevenBlock! Q 4312 13 0 1 80 8 vQ01_88

private theorem pQ01_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 13 0 1 vQ01_88 = vQ01_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_80 : Dense.pack (Q.drop 80) 4312 13 0 1 0 = vQ01_80 :=
  Dense.suffix (start := 80) (count := 8) qQ01_88 pQ01_80

private noncomputable def vQ01_72 : Nat :=
  sevenBlock! Q 4312 13 0 1 72 8 vQ01_80

private theorem pQ01_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 13 0 1 vQ01_80 = vQ01_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_72 : Dense.pack (Q.drop 72) 4312 13 0 1 0 = vQ01_72 :=
  Dense.suffix (start := 72) (count := 8) qQ01_80 pQ01_72

private noncomputable def vQ01_64 : Nat :=
  sevenBlock! Q 4312 13 0 1 64 8 vQ01_72

private theorem pQ01_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 13 0 1 vQ01_72 = vQ01_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_64 : Dense.pack (Q.drop 64) 4312 13 0 1 0 = vQ01_64 :=
  Dense.suffix (start := 64) (count := 8) qQ01_72 pQ01_64

private noncomputable def vQ01_56 : Nat :=
  sevenBlock! Q 4312 13 0 1 56 8 vQ01_64

private theorem pQ01_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 13 0 1 vQ01_64 = vQ01_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_56 : Dense.pack (Q.drop 56) 4312 13 0 1 0 = vQ01_56 :=
  Dense.suffix (start := 56) (count := 8) qQ01_64 pQ01_56

private noncomputable def vQ01_48 : Nat :=
  sevenBlock! Q 4312 13 0 1 48 8 vQ01_56

private theorem pQ01_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 13 0 1 vQ01_56 = vQ01_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_48 : Dense.pack (Q.drop 48) 4312 13 0 1 0 = vQ01_48 :=
  Dense.suffix (start := 48) (count := 8) qQ01_56 pQ01_48

private noncomputable def vQ01_40 : Nat :=
  sevenBlock! Q 4312 13 0 1 40 8 vQ01_48

private theorem pQ01_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 13 0 1 vQ01_48 = vQ01_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_40 : Dense.pack (Q.drop 40) 4312 13 0 1 0 = vQ01_40 :=
  Dense.suffix (start := 40) (count := 8) qQ01_48 pQ01_40

private noncomputable def vQ01_32 : Nat :=
  sevenBlock! Q 4312 13 0 1 32 8 vQ01_40

private theorem pQ01_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 13 0 1 vQ01_40 = vQ01_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_32 : Dense.pack (Q.drop 32) 4312 13 0 1 0 = vQ01_32 :=
  Dense.suffix (start := 32) (count := 8) qQ01_40 pQ01_32

private noncomputable def vQ01_24 : Nat :=
  sevenBlock! Q 4312 13 0 1 24 8 vQ01_32

private theorem pQ01_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 13 0 1 vQ01_32 = vQ01_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_24 : Dense.pack (Q.drop 24) 4312 13 0 1 0 = vQ01_24 :=
  Dense.suffix (start := 24) (count := 8) qQ01_32 pQ01_24

private noncomputable def vQ01_16 : Nat :=
  sevenBlock! Q 4312 13 0 1 16 8 vQ01_24

private theorem pQ01_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 13 0 1 vQ01_24 = vQ01_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_16 : Dense.pack (Q.drop 16) 4312 13 0 1 0 = vQ01_16 :=
  Dense.suffix (start := 16) (count := 8) qQ01_24 pQ01_16

private noncomputable def vQ01_8 : Nat :=
  sevenBlock! Q 4312 13 0 1 8 8 vQ01_16

private theorem pQ01_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 13 0 1 vQ01_16 = vQ01_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_8 : Dense.pack (Q.drop 8) 4312 13 0 1 0 = vQ01_8 :=
  Dense.suffix (start := 8) (count := 8) qQ01_16 pQ01_8

private theorem pQ01_0 : Dense.pack (Q.take 8) 4312 13 0 1 vQ01_8 = vP01_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_0 : Dense.pack Q 4312 13 0 1 0 = vP01_0 :=
  Dense.first (count := 8) qQ01_8 pQ01_0

theorem joinedB01 : Dense.widePack P 4312 13 0 1 0 = Dense.widePack Q 4312 13 0 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP01_0.trans qQ01_0.symm

private noncomputable def vP02_168 : Nat :=
  sevenBlock! P 4312 58 0 2 168 5 0

private theorem qP02_168 : Dense.pack (P.drop 168) 4312 58 0 2 0 = vP02_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP02_160 : Nat :=
  sevenBlock! P 4312 58 0 2 160 8 vP02_168

private theorem pP02_160 :
    Dense.pack ((P.drop 160).take 8) 4312 58 0 2 vP02_168 = vP02_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_160 : Dense.pack (P.drop 160) 4312 58 0 2 0 = vP02_160 :=
  Dense.suffix (start := 160) (count := 8) qP02_168 pP02_160

private noncomputable def vP02_152 : Nat :=
  sevenBlock! P 4312 58 0 2 152 8 vP02_160

private theorem pP02_152 :
    Dense.pack ((P.drop 152).take 8) 4312 58 0 2 vP02_160 = vP02_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_152 : Dense.pack (P.drop 152) 4312 58 0 2 0 = vP02_152 :=
  Dense.suffix (start := 152) (count := 8) qP02_160 pP02_152

private noncomputable def vP02_144 : Nat :=
  sevenBlock! P 4312 58 0 2 144 8 vP02_152

private theorem pP02_144 :
    Dense.pack ((P.drop 144).take 8) 4312 58 0 2 vP02_152 = vP02_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_144 : Dense.pack (P.drop 144) 4312 58 0 2 0 = vP02_144 :=
  Dense.suffix (start := 144) (count := 8) qP02_152 pP02_144

private noncomputable def vP02_136 : Nat :=
  sevenBlock! P 4312 58 0 2 136 8 vP02_144

private theorem pP02_136 :
    Dense.pack ((P.drop 136).take 8) 4312 58 0 2 vP02_144 = vP02_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_136 : Dense.pack (P.drop 136) 4312 58 0 2 0 = vP02_136 :=
  Dense.suffix (start := 136) (count := 8) qP02_144 pP02_136

private noncomputable def vP02_128 : Nat :=
  sevenBlock! P 4312 58 0 2 128 8 vP02_136

private theorem pP02_128 :
    Dense.pack ((P.drop 128).take 8) 4312 58 0 2 vP02_136 = vP02_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_128 : Dense.pack (P.drop 128) 4312 58 0 2 0 = vP02_128 :=
  Dense.suffix (start := 128) (count := 8) qP02_136 pP02_128

private noncomputable def vP02_120 : Nat :=
  sevenBlock! P 4312 58 0 2 120 8 vP02_128

private theorem pP02_120 :
    Dense.pack ((P.drop 120).take 8) 4312 58 0 2 vP02_128 = vP02_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_120 : Dense.pack (P.drop 120) 4312 58 0 2 0 = vP02_120 :=
  Dense.suffix (start := 120) (count := 8) qP02_128 pP02_120

private noncomputable def vP02_112 : Nat :=
  sevenBlock! P 4312 58 0 2 112 8 vP02_120

private theorem pP02_112 :
    Dense.pack ((P.drop 112).take 8) 4312 58 0 2 vP02_120 = vP02_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_112 : Dense.pack (P.drop 112) 4312 58 0 2 0 = vP02_112 :=
  Dense.suffix (start := 112) (count := 8) qP02_120 pP02_112

private noncomputable def vP02_104 : Nat :=
  sevenBlock! P 4312 58 0 2 104 8 vP02_112

private theorem pP02_104 :
    Dense.pack ((P.drop 104).take 8) 4312 58 0 2 vP02_112 = vP02_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_104 : Dense.pack (P.drop 104) 4312 58 0 2 0 = vP02_104 :=
  Dense.suffix (start := 104) (count := 8) qP02_112 pP02_104

private noncomputable def vP02_96 : Nat :=
  sevenBlock! P 4312 58 0 2 96 8 vP02_104

private theorem pP02_96 :
    Dense.pack ((P.drop 96).take 8) 4312 58 0 2 vP02_104 = vP02_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_96 : Dense.pack (P.drop 96) 4312 58 0 2 0 = vP02_96 :=
  Dense.suffix (start := 96) (count := 8) qP02_104 pP02_96

private noncomputable def vP02_88 : Nat :=
  sevenBlock! P 4312 58 0 2 88 8 vP02_96

private theorem pP02_88 :
    Dense.pack ((P.drop 88).take 8) 4312 58 0 2 vP02_96 = vP02_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_88 : Dense.pack (P.drop 88) 4312 58 0 2 0 = vP02_88 :=
  Dense.suffix (start := 88) (count := 8) qP02_96 pP02_88

private noncomputable def vP02_80 : Nat :=
  sevenBlock! P 4312 58 0 2 80 8 vP02_88

private theorem pP02_80 :
    Dense.pack ((P.drop 80).take 8) 4312 58 0 2 vP02_88 = vP02_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_80 : Dense.pack (P.drop 80) 4312 58 0 2 0 = vP02_80 :=
  Dense.suffix (start := 80) (count := 8) qP02_88 pP02_80

private noncomputable def vP02_72 : Nat :=
  sevenBlock! P 4312 58 0 2 72 8 vP02_80

private theorem pP02_72 :
    Dense.pack ((P.drop 72).take 8) 4312 58 0 2 vP02_80 = vP02_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_72 : Dense.pack (P.drop 72) 4312 58 0 2 0 = vP02_72 :=
  Dense.suffix (start := 72) (count := 8) qP02_80 pP02_72

private noncomputable def vP02_64 : Nat :=
  sevenBlock! P 4312 58 0 2 64 8 vP02_72

private theorem pP02_64 :
    Dense.pack ((P.drop 64).take 8) 4312 58 0 2 vP02_72 = vP02_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_64 : Dense.pack (P.drop 64) 4312 58 0 2 0 = vP02_64 :=
  Dense.suffix (start := 64) (count := 8) qP02_72 pP02_64

private noncomputable def vP02_56 : Nat :=
  sevenBlock! P 4312 58 0 2 56 8 vP02_64

private theorem pP02_56 :
    Dense.pack ((P.drop 56).take 8) 4312 58 0 2 vP02_64 = vP02_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_56 : Dense.pack (P.drop 56) 4312 58 0 2 0 = vP02_56 :=
  Dense.suffix (start := 56) (count := 8) qP02_64 pP02_56

private noncomputable def vP02_48 : Nat :=
  sevenBlock! P 4312 58 0 2 48 8 vP02_56

private theorem pP02_48 :
    Dense.pack ((P.drop 48).take 8) 4312 58 0 2 vP02_56 = vP02_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_48 : Dense.pack (P.drop 48) 4312 58 0 2 0 = vP02_48 :=
  Dense.suffix (start := 48) (count := 8) qP02_56 pP02_48

private noncomputable def vP02_40 : Nat :=
  sevenBlock! P 4312 58 0 2 40 8 vP02_48

private theorem pP02_40 :
    Dense.pack ((P.drop 40).take 8) 4312 58 0 2 vP02_48 = vP02_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_40 : Dense.pack (P.drop 40) 4312 58 0 2 0 = vP02_40 :=
  Dense.suffix (start := 40) (count := 8) qP02_48 pP02_40

private noncomputable def vP02_32 : Nat :=
  sevenBlock! P 4312 58 0 2 32 8 vP02_40

private theorem pP02_32 :
    Dense.pack ((P.drop 32).take 8) 4312 58 0 2 vP02_40 = vP02_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_32 : Dense.pack (P.drop 32) 4312 58 0 2 0 = vP02_32 :=
  Dense.suffix (start := 32) (count := 8) qP02_40 pP02_32

private noncomputable def vP02_24 : Nat :=
  sevenBlock! P 4312 58 0 2 24 8 vP02_32

private theorem pP02_24 :
    Dense.pack ((P.drop 24).take 8) 4312 58 0 2 vP02_32 = vP02_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_24 : Dense.pack (P.drop 24) 4312 58 0 2 0 = vP02_24 :=
  Dense.suffix (start := 24) (count := 8) qP02_32 pP02_24

private noncomputable def vP02_16 : Nat :=
  sevenBlock! P 4312 58 0 2 16 8 vP02_24

private theorem pP02_16 :
    Dense.pack ((P.drop 16).take 8) 4312 58 0 2 vP02_24 = vP02_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_16 : Dense.pack (P.drop 16) 4312 58 0 2 0 = vP02_16 :=
  Dense.suffix (start := 16) (count := 8) qP02_24 pP02_16

private noncomputable def vP02_8 : Nat :=
  sevenBlock! P 4312 58 0 2 8 8 vP02_16

private theorem pP02_8 :
    Dense.pack ((P.drop 8).take 8) 4312 58 0 2 vP02_16 = vP02_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_8 : Dense.pack (P.drop 8) 4312 58 0 2 0 = vP02_8 :=
  Dense.suffix (start := 8) (count := 8) qP02_16 pP02_8

private noncomputable def vP02_0 : Nat :=
  sevenBlock! P 4312 58 0 2 0 8 vP02_8

private theorem pP02_0 : Dense.pack (P.take 8) 4312 58 0 2 vP02_8 = vP02_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP02_0 : Dense.pack P 4312 58 0 2 0 = vP02_0 :=
  Dense.first (count := 8) qP02_8 pP02_0

private noncomputable def vQ02_168 : Nat :=
  sevenBlock! Q 4312 58 0 2 168 5 0

private theorem qQ02_168 : Dense.pack (Q.drop 168) 4312 58 0 2 0 = vQ02_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ02_160 : Nat :=
  sevenBlock! Q 4312 58 0 2 160 8 vQ02_168

private theorem pQ02_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 58 0 2 vQ02_168 = vQ02_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_160 : Dense.pack (Q.drop 160) 4312 58 0 2 0 = vQ02_160 :=
  Dense.suffix (start := 160) (count := 8) qQ02_168 pQ02_160

private noncomputable def vQ02_152 : Nat :=
  sevenBlock! Q 4312 58 0 2 152 8 vQ02_160

private theorem pQ02_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 58 0 2 vQ02_160 = vQ02_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_152 : Dense.pack (Q.drop 152) 4312 58 0 2 0 = vQ02_152 :=
  Dense.suffix (start := 152) (count := 8) qQ02_160 pQ02_152

private noncomputable def vQ02_144 : Nat :=
  sevenBlock! Q 4312 58 0 2 144 8 vQ02_152

private theorem pQ02_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 58 0 2 vQ02_152 = vQ02_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_144 : Dense.pack (Q.drop 144) 4312 58 0 2 0 = vQ02_144 :=
  Dense.suffix (start := 144) (count := 8) qQ02_152 pQ02_144

private noncomputable def vQ02_136 : Nat :=
  sevenBlock! Q 4312 58 0 2 136 8 vQ02_144

private theorem pQ02_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 58 0 2 vQ02_144 = vQ02_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_136 : Dense.pack (Q.drop 136) 4312 58 0 2 0 = vQ02_136 :=
  Dense.suffix (start := 136) (count := 8) qQ02_144 pQ02_136

private noncomputable def vQ02_128 : Nat :=
  sevenBlock! Q 4312 58 0 2 128 8 vQ02_136

private theorem pQ02_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 58 0 2 vQ02_136 = vQ02_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_128 : Dense.pack (Q.drop 128) 4312 58 0 2 0 = vQ02_128 :=
  Dense.suffix (start := 128) (count := 8) qQ02_136 pQ02_128

private noncomputable def vQ02_120 : Nat :=
  sevenBlock! Q 4312 58 0 2 120 8 vQ02_128

private theorem pQ02_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 58 0 2 vQ02_128 = vQ02_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_120 : Dense.pack (Q.drop 120) 4312 58 0 2 0 = vQ02_120 :=
  Dense.suffix (start := 120) (count := 8) qQ02_128 pQ02_120

private noncomputable def vQ02_112 : Nat :=
  sevenBlock! Q 4312 58 0 2 112 8 vQ02_120

private theorem pQ02_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 58 0 2 vQ02_120 = vQ02_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_112 : Dense.pack (Q.drop 112) 4312 58 0 2 0 = vQ02_112 :=
  Dense.suffix (start := 112) (count := 8) qQ02_120 pQ02_112

private noncomputable def vQ02_104 : Nat :=
  sevenBlock! Q 4312 58 0 2 104 8 vQ02_112

private theorem pQ02_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 58 0 2 vQ02_112 = vQ02_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_104 : Dense.pack (Q.drop 104) 4312 58 0 2 0 = vQ02_104 :=
  Dense.suffix (start := 104) (count := 8) qQ02_112 pQ02_104

private noncomputable def vQ02_96 : Nat :=
  sevenBlock! Q 4312 58 0 2 96 8 vQ02_104

private theorem pQ02_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 58 0 2 vQ02_104 = vQ02_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_96 : Dense.pack (Q.drop 96) 4312 58 0 2 0 = vQ02_96 :=
  Dense.suffix (start := 96) (count := 8) qQ02_104 pQ02_96

private noncomputable def vQ02_88 : Nat :=
  sevenBlock! Q 4312 58 0 2 88 8 vQ02_96

private theorem pQ02_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 58 0 2 vQ02_96 = vQ02_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_88 : Dense.pack (Q.drop 88) 4312 58 0 2 0 = vQ02_88 :=
  Dense.suffix (start := 88) (count := 8) qQ02_96 pQ02_88

private noncomputable def vQ02_80 : Nat :=
  sevenBlock! Q 4312 58 0 2 80 8 vQ02_88

private theorem pQ02_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 58 0 2 vQ02_88 = vQ02_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_80 : Dense.pack (Q.drop 80) 4312 58 0 2 0 = vQ02_80 :=
  Dense.suffix (start := 80) (count := 8) qQ02_88 pQ02_80

private noncomputable def vQ02_72 : Nat :=
  sevenBlock! Q 4312 58 0 2 72 8 vQ02_80

private theorem pQ02_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 58 0 2 vQ02_80 = vQ02_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_72 : Dense.pack (Q.drop 72) 4312 58 0 2 0 = vQ02_72 :=
  Dense.suffix (start := 72) (count := 8) qQ02_80 pQ02_72

private noncomputable def vQ02_64 : Nat :=
  sevenBlock! Q 4312 58 0 2 64 8 vQ02_72

private theorem pQ02_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 58 0 2 vQ02_72 = vQ02_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_64 : Dense.pack (Q.drop 64) 4312 58 0 2 0 = vQ02_64 :=
  Dense.suffix (start := 64) (count := 8) qQ02_72 pQ02_64

private noncomputable def vQ02_56 : Nat :=
  sevenBlock! Q 4312 58 0 2 56 8 vQ02_64

private theorem pQ02_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 58 0 2 vQ02_64 = vQ02_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_56 : Dense.pack (Q.drop 56) 4312 58 0 2 0 = vQ02_56 :=
  Dense.suffix (start := 56) (count := 8) qQ02_64 pQ02_56

private noncomputable def vQ02_48 : Nat :=
  sevenBlock! Q 4312 58 0 2 48 8 vQ02_56

private theorem pQ02_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 58 0 2 vQ02_56 = vQ02_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_48 : Dense.pack (Q.drop 48) 4312 58 0 2 0 = vQ02_48 :=
  Dense.suffix (start := 48) (count := 8) qQ02_56 pQ02_48

private noncomputable def vQ02_40 : Nat :=
  sevenBlock! Q 4312 58 0 2 40 8 vQ02_48

private theorem pQ02_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 58 0 2 vQ02_48 = vQ02_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_40 : Dense.pack (Q.drop 40) 4312 58 0 2 0 = vQ02_40 :=
  Dense.suffix (start := 40) (count := 8) qQ02_48 pQ02_40

private noncomputable def vQ02_32 : Nat :=
  sevenBlock! Q 4312 58 0 2 32 8 vQ02_40

private theorem pQ02_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 58 0 2 vQ02_40 = vQ02_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_32 : Dense.pack (Q.drop 32) 4312 58 0 2 0 = vQ02_32 :=
  Dense.suffix (start := 32) (count := 8) qQ02_40 pQ02_32

private noncomputable def vQ02_24 : Nat :=
  sevenBlock! Q 4312 58 0 2 24 8 vQ02_32

private theorem pQ02_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 58 0 2 vQ02_32 = vQ02_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_24 : Dense.pack (Q.drop 24) 4312 58 0 2 0 = vQ02_24 :=
  Dense.suffix (start := 24) (count := 8) qQ02_32 pQ02_24

private noncomputable def vQ02_16 : Nat :=
  sevenBlock! Q 4312 58 0 2 16 8 vQ02_24

private theorem pQ02_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 58 0 2 vQ02_24 = vQ02_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_16 : Dense.pack (Q.drop 16) 4312 58 0 2 0 = vQ02_16 :=
  Dense.suffix (start := 16) (count := 8) qQ02_24 pQ02_16

private noncomputable def vQ02_8 : Nat :=
  sevenBlock! Q 4312 58 0 2 8 8 vQ02_16

private theorem pQ02_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 58 0 2 vQ02_16 = vQ02_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_8 : Dense.pack (Q.drop 8) 4312 58 0 2 0 = vQ02_8 :=
  Dense.suffix (start := 8) (count := 8) qQ02_16 pQ02_8

private theorem pQ02_0 : Dense.pack (Q.take 8) 4312 58 0 2 vQ02_8 = vP02_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ02_0 : Dense.pack Q 4312 58 0 2 0 = vP02_0 :=
  Dense.first (count := 8) qQ02_8 pQ02_0

theorem joinedB02 : Dense.widePack P 4312 58 0 2 0 = Dense.widePack Q 4312 58 0 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP02_0.trans qQ02_0.symm

private noncomputable def vP03_168 : Nat :=
  sevenBlock! P 4312 25 0 3 168 5 0

private theorem qP03_168 : Dense.pack (P.drop 168) 4312 25 0 3 0 = vP03_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP03_160 : Nat :=
  sevenBlock! P 4312 25 0 3 160 8 vP03_168

private theorem pP03_160 :
    Dense.pack ((P.drop 160).take 8) 4312 25 0 3 vP03_168 = vP03_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_160 : Dense.pack (P.drop 160) 4312 25 0 3 0 = vP03_160 :=
  Dense.suffix (start := 160) (count := 8) qP03_168 pP03_160

private noncomputable def vP03_152 : Nat :=
  sevenBlock! P 4312 25 0 3 152 8 vP03_160

private theorem pP03_152 :
    Dense.pack ((P.drop 152).take 8) 4312 25 0 3 vP03_160 = vP03_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_152 : Dense.pack (P.drop 152) 4312 25 0 3 0 = vP03_152 :=
  Dense.suffix (start := 152) (count := 8) qP03_160 pP03_152

private noncomputable def vP03_144 : Nat :=
  sevenBlock! P 4312 25 0 3 144 8 vP03_152

private theorem pP03_144 :
    Dense.pack ((P.drop 144).take 8) 4312 25 0 3 vP03_152 = vP03_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_144 : Dense.pack (P.drop 144) 4312 25 0 3 0 = vP03_144 :=
  Dense.suffix (start := 144) (count := 8) qP03_152 pP03_144

private noncomputable def vP03_136 : Nat :=
  sevenBlock! P 4312 25 0 3 136 8 vP03_144

private theorem pP03_136 :
    Dense.pack ((P.drop 136).take 8) 4312 25 0 3 vP03_144 = vP03_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_136 : Dense.pack (P.drop 136) 4312 25 0 3 0 = vP03_136 :=
  Dense.suffix (start := 136) (count := 8) qP03_144 pP03_136

private noncomputable def vP03_128 : Nat :=
  sevenBlock! P 4312 25 0 3 128 8 vP03_136

private theorem pP03_128 :
    Dense.pack ((P.drop 128).take 8) 4312 25 0 3 vP03_136 = vP03_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_128 : Dense.pack (P.drop 128) 4312 25 0 3 0 = vP03_128 :=
  Dense.suffix (start := 128) (count := 8) qP03_136 pP03_128

private noncomputable def vP03_120 : Nat :=
  sevenBlock! P 4312 25 0 3 120 8 vP03_128

private theorem pP03_120 :
    Dense.pack ((P.drop 120).take 8) 4312 25 0 3 vP03_128 = vP03_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_120 : Dense.pack (P.drop 120) 4312 25 0 3 0 = vP03_120 :=
  Dense.suffix (start := 120) (count := 8) qP03_128 pP03_120

private noncomputable def vP03_112 : Nat :=
  sevenBlock! P 4312 25 0 3 112 8 vP03_120

private theorem pP03_112 :
    Dense.pack ((P.drop 112).take 8) 4312 25 0 3 vP03_120 = vP03_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_112 : Dense.pack (P.drop 112) 4312 25 0 3 0 = vP03_112 :=
  Dense.suffix (start := 112) (count := 8) qP03_120 pP03_112

private noncomputable def vP03_104 : Nat :=
  sevenBlock! P 4312 25 0 3 104 8 vP03_112

private theorem pP03_104 :
    Dense.pack ((P.drop 104).take 8) 4312 25 0 3 vP03_112 = vP03_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_104 : Dense.pack (P.drop 104) 4312 25 0 3 0 = vP03_104 :=
  Dense.suffix (start := 104) (count := 8) qP03_112 pP03_104

private noncomputable def vP03_96 : Nat :=
  sevenBlock! P 4312 25 0 3 96 8 vP03_104

private theorem pP03_96 :
    Dense.pack ((P.drop 96).take 8) 4312 25 0 3 vP03_104 = vP03_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_96 : Dense.pack (P.drop 96) 4312 25 0 3 0 = vP03_96 :=
  Dense.suffix (start := 96) (count := 8) qP03_104 pP03_96

private noncomputable def vP03_88 : Nat :=
  sevenBlock! P 4312 25 0 3 88 8 vP03_96

private theorem pP03_88 :
    Dense.pack ((P.drop 88).take 8) 4312 25 0 3 vP03_96 = vP03_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_88 : Dense.pack (P.drop 88) 4312 25 0 3 0 = vP03_88 :=
  Dense.suffix (start := 88) (count := 8) qP03_96 pP03_88

private noncomputable def vP03_80 : Nat :=
  sevenBlock! P 4312 25 0 3 80 8 vP03_88

private theorem pP03_80 :
    Dense.pack ((P.drop 80).take 8) 4312 25 0 3 vP03_88 = vP03_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_80 : Dense.pack (P.drop 80) 4312 25 0 3 0 = vP03_80 :=
  Dense.suffix (start := 80) (count := 8) qP03_88 pP03_80

private noncomputable def vP03_72 : Nat :=
  sevenBlock! P 4312 25 0 3 72 8 vP03_80

private theorem pP03_72 :
    Dense.pack ((P.drop 72).take 8) 4312 25 0 3 vP03_80 = vP03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_72 : Dense.pack (P.drop 72) 4312 25 0 3 0 = vP03_72 :=
  Dense.suffix (start := 72) (count := 8) qP03_80 pP03_72

private noncomputable def vP03_64 : Nat :=
  sevenBlock! P 4312 25 0 3 64 8 vP03_72

private theorem pP03_64 :
    Dense.pack ((P.drop 64).take 8) 4312 25 0 3 vP03_72 = vP03_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_64 : Dense.pack (P.drop 64) 4312 25 0 3 0 = vP03_64 :=
  Dense.suffix (start := 64) (count := 8) qP03_72 pP03_64

private noncomputable def vP03_56 : Nat :=
  sevenBlock! P 4312 25 0 3 56 8 vP03_64

private theorem pP03_56 :
    Dense.pack ((P.drop 56).take 8) 4312 25 0 3 vP03_64 = vP03_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_56 : Dense.pack (P.drop 56) 4312 25 0 3 0 = vP03_56 :=
  Dense.suffix (start := 56) (count := 8) qP03_64 pP03_56

private noncomputable def vP03_48 : Nat :=
  sevenBlock! P 4312 25 0 3 48 8 vP03_56

private theorem pP03_48 :
    Dense.pack ((P.drop 48).take 8) 4312 25 0 3 vP03_56 = vP03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_48 : Dense.pack (P.drop 48) 4312 25 0 3 0 = vP03_48 :=
  Dense.suffix (start := 48) (count := 8) qP03_56 pP03_48

private noncomputable def vP03_40 : Nat :=
  sevenBlock! P 4312 25 0 3 40 8 vP03_48

private theorem pP03_40 :
    Dense.pack ((P.drop 40).take 8) 4312 25 0 3 vP03_48 = vP03_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_40 : Dense.pack (P.drop 40) 4312 25 0 3 0 = vP03_40 :=
  Dense.suffix (start := 40) (count := 8) qP03_48 pP03_40

private noncomputable def vP03_32 : Nat :=
  sevenBlock! P 4312 25 0 3 32 8 vP03_40

private theorem pP03_32 :
    Dense.pack ((P.drop 32).take 8) 4312 25 0 3 vP03_40 = vP03_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_32 : Dense.pack (P.drop 32) 4312 25 0 3 0 = vP03_32 :=
  Dense.suffix (start := 32) (count := 8) qP03_40 pP03_32

private noncomputable def vP03_24 : Nat :=
  sevenBlock! P 4312 25 0 3 24 8 vP03_32

private theorem pP03_24 :
    Dense.pack ((P.drop 24).take 8) 4312 25 0 3 vP03_32 = vP03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_24 : Dense.pack (P.drop 24) 4312 25 0 3 0 = vP03_24 :=
  Dense.suffix (start := 24) (count := 8) qP03_32 pP03_24

private noncomputable def vP03_16 : Nat :=
  sevenBlock! P 4312 25 0 3 16 8 vP03_24

private theorem pP03_16 :
    Dense.pack ((P.drop 16).take 8) 4312 25 0 3 vP03_24 = vP03_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_16 : Dense.pack (P.drop 16) 4312 25 0 3 0 = vP03_16 :=
  Dense.suffix (start := 16) (count := 8) qP03_24 pP03_16

private noncomputable def vP03_8 : Nat :=
  sevenBlock! P 4312 25 0 3 8 8 vP03_16

private theorem pP03_8 :
    Dense.pack ((P.drop 8).take 8) 4312 25 0 3 vP03_16 = vP03_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_8 : Dense.pack (P.drop 8) 4312 25 0 3 0 = vP03_8 :=
  Dense.suffix (start := 8) (count := 8) qP03_16 pP03_8

private noncomputable def vP03_0 : Nat :=
  sevenBlock! P 4312 25 0 3 0 8 vP03_8

private theorem pP03_0 : Dense.pack (P.take 8) 4312 25 0 3 vP03_8 = vP03_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_0 : Dense.pack P 4312 25 0 3 0 = vP03_0 :=
  Dense.first (count := 8) qP03_8 pP03_0

private noncomputable def vQ03_168 : Nat :=
  sevenBlock! Q 4312 25 0 3 168 5 0

private theorem qQ03_168 : Dense.pack (Q.drop 168) 4312 25 0 3 0 = vQ03_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ03_160 : Nat :=
  sevenBlock! Q 4312 25 0 3 160 8 vQ03_168

private theorem pQ03_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 25 0 3 vQ03_168 = vQ03_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_160 : Dense.pack (Q.drop 160) 4312 25 0 3 0 = vQ03_160 :=
  Dense.suffix (start := 160) (count := 8) qQ03_168 pQ03_160

private noncomputable def vQ03_152 : Nat :=
  sevenBlock! Q 4312 25 0 3 152 8 vQ03_160

private theorem pQ03_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 25 0 3 vQ03_160 = vQ03_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_152 : Dense.pack (Q.drop 152) 4312 25 0 3 0 = vQ03_152 :=
  Dense.suffix (start := 152) (count := 8) qQ03_160 pQ03_152

private noncomputable def vQ03_144 : Nat :=
  sevenBlock! Q 4312 25 0 3 144 8 vQ03_152

private theorem pQ03_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 25 0 3 vQ03_152 = vQ03_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_144 : Dense.pack (Q.drop 144) 4312 25 0 3 0 = vQ03_144 :=
  Dense.suffix (start := 144) (count := 8) qQ03_152 pQ03_144

private noncomputable def vQ03_136 : Nat :=
  sevenBlock! Q 4312 25 0 3 136 8 vQ03_144

private theorem pQ03_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 25 0 3 vQ03_144 = vQ03_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_136 : Dense.pack (Q.drop 136) 4312 25 0 3 0 = vQ03_136 :=
  Dense.suffix (start := 136) (count := 8) qQ03_144 pQ03_136

private noncomputable def vQ03_128 : Nat :=
  sevenBlock! Q 4312 25 0 3 128 8 vQ03_136

private theorem pQ03_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 25 0 3 vQ03_136 = vQ03_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_128 : Dense.pack (Q.drop 128) 4312 25 0 3 0 = vQ03_128 :=
  Dense.suffix (start := 128) (count := 8) qQ03_136 pQ03_128

private noncomputable def vQ03_120 : Nat :=
  sevenBlock! Q 4312 25 0 3 120 8 vQ03_128

private theorem pQ03_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 25 0 3 vQ03_128 = vQ03_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_120 : Dense.pack (Q.drop 120) 4312 25 0 3 0 = vQ03_120 :=
  Dense.suffix (start := 120) (count := 8) qQ03_128 pQ03_120

private noncomputable def vQ03_112 : Nat :=
  sevenBlock! Q 4312 25 0 3 112 8 vQ03_120

private theorem pQ03_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 25 0 3 vQ03_120 = vQ03_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_112 : Dense.pack (Q.drop 112) 4312 25 0 3 0 = vQ03_112 :=
  Dense.suffix (start := 112) (count := 8) qQ03_120 pQ03_112

private noncomputable def vQ03_104 : Nat :=
  sevenBlock! Q 4312 25 0 3 104 8 vQ03_112

private theorem pQ03_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 25 0 3 vQ03_112 = vQ03_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_104 : Dense.pack (Q.drop 104) 4312 25 0 3 0 = vQ03_104 :=
  Dense.suffix (start := 104) (count := 8) qQ03_112 pQ03_104

private noncomputable def vQ03_96 : Nat :=
  sevenBlock! Q 4312 25 0 3 96 8 vQ03_104

private theorem pQ03_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 25 0 3 vQ03_104 = vQ03_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_96 : Dense.pack (Q.drop 96) 4312 25 0 3 0 = vQ03_96 :=
  Dense.suffix (start := 96) (count := 8) qQ03_104 pQ03_96

private noncomputable def vQ03_88 : Nat :=
  sevenBlock! Q 4312 25 0 3 88 8 vQ03_96

private theorem pQ03_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 25 0 3 vQ03_96 = vQ03_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_88 : Dense.pack (Q.drop 88) 4312 25 0 3 0 = vQ03_88 :=
  Dense.suffix (start := 88) (count := 8) qQ03_96 pQ03_88

private noncomputable def vQ03_80 : Nat :=
  sevenBlock! Q 4312 25 0 3 80 8 vQ03_88

private theorem pQ03_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 25 0 3 vQ03_88 = vQ03_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_80 : Dense.pack (Q.drop 80) 4312 25 0 3 0 = vQ03_80 :=
  Dense.suffix (start := 80) (count := 8) qQ03_88 pQ03_80

private noncomputable def vQ03_72 : Nat :=
  sevenBlock! Q 4312 25 0 3 72 8 vQ03_80

private theorem pQ03_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 25 0 3 vQ03_80 = vQ03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_72 : Dense.pack (Q.drop 72) 4312 25 0 3 0 = vQ03_72 :=
  Dense.suffix (start := 72) (count := 8) qQ03_80 pQ03_72

private noncomputable def vQ03_64 : Nat :=
  sevenBlock! Q 4312 25 0 3 64 8 vQ03_72

private theorem pQ03_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 25 0 3 vQ03_72 = vQ03_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_64 : Dense.pack (Q.drop 64) 4312 25 0 3 0 = vQ03_64 :=
  Dense.suffix (start := 64) (count := 8) qQ03_72 pQ03_64

private noncomputable def vQ03_56 : Nat :=
  sevenBlock! Q 4312 25 0 3 56 8 vQ03_64

private theorem pQ03_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 25 0 3 vQ03_64 = vQ03_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_56 : Dense.pack (Q.drop 56) 4312 25 0 3 0 = vQ03_56 :=
  Dense.suffix (start := 56) (count := 8) qQ03_64 pQ03_56

private noncomputable def vQ03_48 : Nat :=
  sevenBlock! Q 4312 25 0 3 48 8 vQ03_56

private theorem pQ03_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 25 0 3 vQ03_56 = vQ03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_48 : Dense.pack (Q.drop 48) 4312 25 0 3 0 = vQ03_48 :=
  Dense.suffix (start := 48) (count := 8) qQ03_56 pQ03_48

private noncomputable def vQ03_40 : Nat :=
  sevenBlock! Q 4312 25 0 3 40 8 vQ03_48

private theorem pQ03_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 25 0 3 vQ03_48 = vQ03_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_40 : Dense.pack (Q.drop 40) 4312 25 0 3 0 = vQ03_40 :=
  Dense.suffix (start := 40) (count := 8) qQ03_48 pQ03_40

private noncomputable def vQ03_32 : Nat :=
  sevenBlock! Q 4312 25 0 3 32 8 vQ03_40

private theorem pQ03_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 25 0 3 vQ03_40 = vQ03_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_32 : Dense.pack (Q.drop 32) 4312 25 0 3 0 = vQ03_32 :=
  Dense.suffix (start := 32) (count := 8) qQ03_40 pQ03_32

private noncomputable def vQ03_24 : Nat :=
  sevenBlock! Q 4312 25 0 3 24 8 vQ03_32

private theorem pQ03_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 25 0 3 vQ03_32 = vQ03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_24 : Dense.pack (Q.drop 24) 4312 25 0 3 0 = vQ03_24 :=
  Dense.suffix (start := 24) (count := 8) qQ03_32 pQ03_24

private noncomputable def vQ03_16 : Nat :=
  sevenBlock! Q 4312 25 0 3 16 8 vQ03_24

private theorem pQ03_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 25 0 3 vQ03_24 = vQ03_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_16 : Dense.pack (Q.drop 16) 4312 25 0 3 0 = vQ03_16 :=
  Dense.suffix (start := 16) (count := 8) qQ03_24 pQ03_16

private noncomputable def vQ03_8 : Nat :=
  sevenBlock! Q 4312 25 0 3 8 8 vQ03_16

private theorem pQ03_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 25 0 3 vQ03_16 = vQ03_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_8 : Dense.pack (Q.drop 8) 4312 25 0 3 0 = vQ03_8 :=
  Dense.suffix (start := 8) (count := 8) qQ03_16 pQ03_8

private theorem pQ03_0 : Dense.pack (Q.take 8) 4312 25 0 3 vQ03_8 = vP03_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_0 : Dense.pack Q 4312 25 0 3 0 = vP03_0 :=
  Dense.first (count := 8) qQ03_8 pQ03_0

theorem joinedB03 : Dense.widePack P 4312 25 0 3 0 = Dense.widePack Q 4312 25 0 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP03_0.trans qQ03_0.symm

private noncomputable def vP04_168 : Nat :=
  sevenBlock! P 4312 34 0 4 168 5 0

private theorem qP04_168 : Dense.pack (P.drop 168) 4312 34 0 4 0 = vP04_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP04_160 : Nat :=
  sevenBlock! P 4312 34 0 4 160 8 vP04_168

private theorem pP04_160 :
    Dense.pack ((P.drop 160).take 8) 4312 34 0 4 vP04_168 = vP04_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_160 : Dense.pack (P.drop 160) 4312 34 0 4 0 = vP04_160 :=
  Dense.suffix (start := 160) (count := 8) qP04_168 pP04_160

private noncomputable def vP04_152 : Nat :=
  sevenBlock! P 4312 34 0 4 152 8 vP04_160

private theorem pP04_152 :
    Dense.pack ((P.drop 152).take 8) 4312 34 0 4 vP04_160 = vP04_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_152 : Dense.pack (P.drop 152) 4312 34 0 4 0 = vP04_152 :=
  Dense.suffix (start := 152) (count := 8) qP04_160 pP04_152

private noncomputable def vP04_144 : Nat :=
  sevenBlock! P 4312 34 0 4 144 8 vP04_152

private theorem pP04_144 :
    Dense.pack ((P.drop 144).take 8) 4312 34 0 4 vP04_152 = vP04_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_144 : Dense.pack (P.drop 144) 4312 34 0 4 0 = vP04_144 :=
  Dense.suffix (start := 144) (count := 8) qP04_152 pP04_144

private noncomputable def vP04_136 : Nat :=
  sevenBlock! P 4312 34 0 4 136 8 vP04_144

private theorem pP04_136 :
    Dense.pack ((P.drop 136).take 8) 4312 34 0 4 vP04_144 = vP04_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_136 : Dense.pack (P.drop 136) 4312 34 0 4 0 = vP04_136 :=
  Dense.suffix (start := 136) (count := 8) qP04_144 pP04_136

private noncomputable def vP04_128 : Nat :=
  sevenBlock! P 4312 34 0 4 128 8 vP04_136

private theorem pP04_128 :
    Dense.pack ((P.drop 128).take 8) 4312 34 0 4 vP04_136 = vP04_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_128 : Dense.pack (P.drop 128) 4312 34 0 4 0 = vP04_128 :=
  Dense.suffix (start := 128) (count := 8) qP04_136 pP04_128

private noncomputable def vP04_120 : Nat :=
  sevenBlock! P 4312 34 0 4 120 8 vP04_128

private theorem pP04_120 :
    Dense.pack ((P.drop 120).take 8) 4312 34 0 4 vP04_128 = vP04_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_120 : Dense.pack (P.drop 120) 4312 34 0 4 0 = vP04_120 :=
  Dense.suffix (start := 120) (count := 8) qP04_128 pP04_120

private noncomputable def vP04_112 : Nat :=
  sevenBlock! P 4312 34 0 4 112 8 vP04_120

private theorem pP04_112 :
    Dense.pack ((P.drop 112).take 8) 4312 34 0 4 vP04_120 = vP04_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_112 : Dense.pack (P.drop 112) 4312 34 0 4 0 = vP04_112 :=
  Dense.suffix (start := 112) (count := 8) qP04_120 pP04_112

private noncomputable def vP04_104 : Nat :=
  sevenBlock! P 4312 34 0 4 104 8 vP04_112

private theorem pP04_104 :
    Dense.pack ((P.drop 104).take 8) 4312 34 0 4 vP04_112 = vP04_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_104 : Dense.pack (P.drop 104) 4312 34 0 4 0 = vP04_104 :=
  Dense.suffix (start := 104) (count := 8) qP04_112 pP04_104

private noncomputable def vP04_96 : Nat :=
  sevenBlock! P 4312 34 0 4 96 8 vP04_104

private theorem pP04_96 :
    Dense.pack ((P.drop 96).take 8) 4312 34 0 4 vP04_104 = vP04_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_96 : Dense.pack (P.drop 96) 4312 34 0 4 0 = vP04_96 :=
  Dense.suffix (start := 96) (count := 8) qP04_104 pP04_96

private noncomputable def vP04_88 : Nat :=
  sevenBlock! P 4312 34 0 4 88 8 vP04_96

private theorem pP04_88 :
    Dense.pack ((P.drop 88).take 8) 4312 34 0 4 vP04_96 = vP04_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_88 : Dense.pack (P.drop 88) 4312 34 0 4 0 = vP04_88 :=
  Dense.suffix (start := 88) (count := 8) qP04_96 pP04_88

private noncomputable def vP04_80 : Nat :=
  sevenBlock! P 4312 34 0 4 80 8 vP04_88

private theorem pP04_80 :
    Dense.pack ((P.drop 80).take 8) 4312 34 0 4 vP04_88 = vP04_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_80 : Dense.pack (P.drop 80) 4312 34 0 4 0 = vP04_80 :=
  Dense.suffix (start := 80) (count := 8) qP04_88 pP04_80

private noncomputable def vP04_72 : Nat :=
  sevenBlock! P 4312 34 0 4 72 8 vP04_80

private theorem pP04_72 :
    Dense.pack ((P.drop 72).take 8) 4312 34 0 4 vP04_80 = vP04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_72 : Dense.pack (P.drop 72) 4312 34 0 4 0 = vP04_72 :=
  Dense.suffix (start := 72) (count := 8) qP04_80 pP04_72

private noncomputable def vP04_64 : Nat :=
  sevenBlock! P 4312 34 0 4 64 8 vP04_72

private theorem pP04_64 :
    Dense.pack ((P.drop 64).take 8) 4312 34 0 4 vP04_72 = vP04_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_64 : Dense.pack (P.drop 64) 4312 34 0 4 0 = vP04_64 :=
  Dense.suffix (start := 64) (count := 8) qP04_72 pP04_64

private noncomputable def vP04_56 : Nat :=
  sevenBlock! P 4312 34 0 4 56 8 vP04_64

private theorem pP04_56 :
    Dense.pack ((P.drop 56).take 8) 4312 34 0 4 vP04_64 = vP04_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_56 : Dense.pack (P.drop 56) 4312 34 0 4 0 = vP04_56 :=
  Dense.suffix (start := 56) (count := 8) qP04_64 pP04_56

private noncomputable def vP04_48 : Nat :=
  sevenBlock! P 4312 34 0 4 48 8 vP04_56

private theorem pP04_48 :
    Dense.pack ((P.drop 48).take 8) 4312 34 0 4 vP04_56 = vP04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_48 : Dense.pack (P.drop 48) 4312 34 0 4 0 = vP04_48 :=
  Dense.suffix (start := 48) (count := 8) qP04_56 pP04_48

private noncomputable def vP04_40 : Nat :=
  sevenBlock! P 4312 34 0 4 40 8 vP04_48

private theorem pP04_40 :
    Dense.pack ((P.drop 40).take 8) 4312 34 0 4 vP04_48 = vP04_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_40 : Dense.pack (P.drop 40) 4312 34 0 4 0 = vP04_40 :=
  Dense.suffix (start := 40) (count := 8) qP04_48 pP04_40

private noncomputable def vP04_32 : Nat :=
  sevenBlock! P 4312 34 0 4 32 8 vP04_40

private theorem pP04_32 :
    Dense.pack ((P.drop 32).take 8) 4312 34 0 4 vP04_40 = vP04_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_32 : Dense.pack (P.drop 32) 4312 34 0 4 0 = vP04_32 :=
  Dense.suffix (start := 32) (count := 8) qP04_40 pP04_32

private noncomputable def vP04_24 : Nat :=
  sevenBlock! P 4312 34 0 4 24 8 vP04_32

private theorem pP04_24 :
    Dense.pack ((P.drop 24).take 8) 4312 34 0 4 vP04_32 = vP04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_24 : Dense.pack (P.drop 24) 4312 34 0 4 0 = vP04_24 :=
  Dense.suffix (start := 24) (count := 8) qP04_32 pP04_24

private noncomputable def vP04_16 : Nat :=
  sevenBlock! P 4312 34 0 4 16 8 vP04_24

private theorem pP04_16 :
    Dense.pack ((P.drop 16).take 8) 4312 34 0 4 vP04_24 = vP04_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_16 : Dense.pack (P.drop 16) 4312 34 0 4 0 = vP04_16 :=
  Dense.suffix (start := 16) (count := 8) qP04_24 pP04_16

private noncomputable def vP04_8 : Nat :=
  sevenBlock! P 4312 34 0 4 8 8 vP04_16

private theorem pP04_8 :
    Dense.pack ((P.drop 8).take 8) 4312 34 0 4 vP04_16 = vP04_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_8 : Dense.pack (P.drop 8) 4312 34 0 4 0 = vP04_8 :=
  Dense.suffix (start := 8) (count := 8) qP04_16 pP04_8

private noncomputable def vP04_0 : Nat :=
  sevenBlock! P 4312 34 0 4 0 8 vP04_8

private theorem pP04_0 : Dense.pack (P.take 8) 4312 34 0 4 vP04_8 = vP04_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_0 : Dense.pack P 4312 34 0 4 0 = vP04_0 :=
  Dense.first (count := 8) qP04_8 pP04_0

private noncomputable def vQ04_168 : Nat :=
  sevenBlock! Q 4312 34 0 4 168 5 0

private theorem qQ04_168 : Dense.pack (Q.drop 168) 4312 34 0 4 0 = vQ04_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ04_160 : Nat :=
  sevenBlock! Q 4312 34 0 4 160 8 vQ04_168

private theorem pQ04_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 34 0 4 vQ04_168 = vQ04_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_160 : Dense.pack (Q.drop 160) 4312 34 0 4 0 = vQ04_160 :=
  Dense.suffix (start := 160) (count := 8) qQ04_168 pQ04_160

private noncomputable def vQ04_152 : Nat :=
  sevenBlock! Q 4312 34 0 4 152 8 vQ04_160

private theorem pQ04_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 34 0 4 vQ04_160 = vQ04_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_152 : Dense.pack (Q.drop 152) 4312 34 0 4 0 = vQ04_152 :=
  Dense.suffix (start := 152) (count := 8) qQ04_160 pQ04_152

private noncomputable def vQ04_144 : Nat :=
  sevenBlock! Q 4312 34 0 4 144 8 vQ04_152

private theorem pQ04_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 34 0 4 vQ04_152 = vQ04_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_144 : Dense.pack (Q.drop 144) 4312 34 0 4 0 = vQ04_144 :=
  Dense.suffix (start := 144) (count := 8) qQ04_152 pQ04_144

private noncomputable def vQ04_136 : Nat :=
  sevenBlock! Q 4312 34 0 4 136 8 vQ04_144

private theorem pQ04_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 34 0 4 vQ04_144 = vQ04_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_136 : Dense.pack (Q.drop 136) 4312 34 0 4 0 = vQ04_136 :=
  Dense.suffix (start := 136) (count := 8) qQ04_144 pQ04_136

private noncomputable def vQ04_128 : Nat :=
  sevenBlock! Q 4312 34 0 4 128 8 vQ04_136

private theorem pQ04_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 34 0 4 vQ04_136 = vQ04_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_128 : Dense.pack (Q.drop 128) 4312 34 0 4 0 = vQ04_128 :=
  Dense.suffix (start := 128) (count := 8) qQ04_136 pQ04_128

private noncomputable def vQ04_120 : Nat :=
  sevenBlock! Q 4312 34 0 4 120 8 vQ04_128

private theorem pQ04_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 34 0 4 vQ04_128 = vQ04_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_120 : Dense.pack (Q.drop 120) 4312 34 0 4 0 = vQ04_120 :=
  Dense.suffix (start := 120) (count := 8) qQ04_128 pQ04_120

private noncomputable def vQ04_112 : Nat :=
  sevenBlock! Q 4312 34 0 4 112 8 vQ04_120

private theorem pQ04_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 34 0 4 vQ04_120 = vQ04_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_112 : Dense.pack (Q.drop 112) 4312 34 0 4 0 = vQ04_112 :=
  Dense.suffix (start := 112) (count := 8) qQ04_120 pQ04_112

private noncomputable def vQ04_104 : Nat :=
  sevenBlock! Q 4312 34 0 4 104 8 vQ04_112

private theorem pQ04_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 34 0 4 vQ04_112 = vQ04_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_104 : Dense.pack (Q.drop 104) 4312 34 0 4 0 = vQ04_104 :=
  Dense.suffix (start := 104) (count := 8) qQ04_112 pQ04_104

private noncomputable def vQ04_96 : Nat :=
  sevenBlock! Q 4312 34 0 4 96 8 vQ04_104

private theorem pQ04_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 34 0 4 vQ04_104 = vQ04_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_96 : Dense.pack (Q.drop 96) 4312 34 0 4 0 = vQ04_96 :=
  Dense.suffix (start := 96) (count := 8) qQ04_104 pQ04_96

private noncomputable def vQ04_88 : Nat :=
  sevenBlock! Q 4312 34 0 4 88 8 vQ04_96

private theorem pQ04_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 34 0 4 vQ04_96 = vQ04_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_88 : Dense.pack (Q.drop 88) 4312 34 0 4 0 = vQ04_88 :=
  Dense.suffix (start := 88) (count := 8) qQ04_96 pQ04_88

private noncomputable def vQ04_80 : Nat :=
  sevenBlock! Q 4312 34 0 4 80 8 vQ04_88

private theorem pQ04_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 34 0 4 vQ04_88 = vQ04_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_80 : Dense.pack (Q.drop 80) 4312 34 0 4 0 = vQ04_80 :=
  Dense.suffix (start := 80) (count := 8) qQ04_88 pQ04_80

private noncomputable def vQ04_72 : Nat :=
  sevenBlock! Q 4312 34 0 4 72 8 vQ04_80

private theorem pQ04_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 34 0 4 vQ04_80 = vQ04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_72 : Dense.pack (Q.drop 72) 4312 34 0 4 0 = vQ04_72 :=
  Dense.suffix (start := 72) (count := 8) qQ04_80 pQ04_72

private noncomputable def vQ04_64 : Nat :=
  sevenBlock! Q 4312 34 0 4 64 8 vQ04_72

private theorem pQ04_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 34 0 4 vQ04_72 = vQ04_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_64 : Dense.pack (Q.drop 64) 4312 34 0 4 0 = vQ04_64 :=
  Dense.suffix (start := 64) (count := 8) qQ04_72 pQ04_64

private noncomputable def vQ04_56 : Nat :=
  sevenBlock! Q 4312 34 0 4 56 8 vQ04_64

private theorem pQ04_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 34 0 4 vQ04_64 = vQ04_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_56 : Dense.pack (Q.drop 56) 4312 34 0 4 0 = vQ04_56 :=
  Dense.suffix (start := 56) (count := 8) qQ04_64 pQ04_56

private noncomputable def vQ04_48 : Nat :=
  sevenBlock! Q 4312 34 0 4 48 8 vQ04_56

private theorem pQ04_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 34 0 4 vQ04_56 = vQ04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_48 : Dense.pack (Q.drop 48) 4312 34 0 4 0 = vQ04_48 :=
  Dense.suffix (start := 48) (count := 8) qQ04_56 pQ04_48

private noncomputable def vQ04_40 : Nat :=
  sevenBlock! Q 4312 34 0 4 40 8 vQ04_48

private theorem pQ04_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 34 0 4 vQ04_48 = vQ04_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_40 : Dense.pack (Q.drop 40) 4312 34 0 4 0 = vQ04_40 :=
  Dense.suffix (start := 40) (count := 8) qQ04_48 pQ04_40

private noncomputable def vQ04_32 : Nat :=
  sevenBlock! Q 4312 34 0 4 32 8 vQ04_40

private theorem pQ04_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 34 0 4 vQ04_40 = vQ04_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_32 : Dense.pack (Q.drop 32) 4312 34 0 4 0 = vQ04_32 :=
  Dense.suffix (start := 32) (count := 8) qQ04_40 pQ04_32

private noncomputable def vQ04_24 : Nat :=
  sevenBlock! Q 4312 34 0 4 24 8 vQ04_32

private theorem pQ04_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 34 0 4 vQ04_32 = vQ04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_24 : Dense.pack (Q.drop 24) 4312 34 0 4 0 = vQ04_24 :=
  Dense.suffix (start := 24) (count := 8) qQ04_32 pQ04_24

private noncomputable def vQ04_16 : Nat :=
  sevenBlock! Q 4312 34 0 4 16 8 vQ04_24

private theorem pQ04_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 34 0 4 vQ04_24 = vQ04_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_16 : Dense.pack (Q.drop 16) 4312 34 0 4 0 = vQ04_16 :=
  Dense.suffix (start := 16) (count := 8) qQ04_24 pQ04_16

private noncomputable def vQ04_8 : Nat :=
  sevenBlock! Q 4312 34 0 4 8 8 vQ04_16

private theorem pQ04_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 34 0 4 vQ04_16 = vQ04_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_8 : Dense.pack (Q.drop 8) 4312 34 0 4 0 = vQ04_8 :=
  Dense.suffix (start := 8) (count := 8) qQ04_16 pQ04_8

private theorem pQ04_0 : Dense.pack (Q.take 8) 4312 34 0 4 vQ04_8 = vP04_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_0 : Dense.pack Q 4312 34 0 4 0 = vP04_0 :=
  Dense.first (count := 8) qQ04_8 pQ04_0

theorem joinedB04 : Dense.widePack P 4312 34 0 4 0 = Dense.widePack Q 4312 34 0 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP04_0.trans qQ04_0.symm

private noncomputable def vP05_168 : Nat :=
  sevenBlock! P 4312 7 0 5 168 5 0

private theorem qP05_168 : Dense.pack (P.drop 168) 4312 7 0 5 0 = vP05_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP05_160 : Nat :=
  sevenBlock! P 4312 7 0 5 160 8 vP05_168

private theorem pP05_160 :
    Dense.pack ((P.drop 160).take 8) 4312 7 0 5 vP05_168 = vP05_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_160 : Dense.pack (P.drop 160) 4312 7 0 5 0 = vP05_160 :=
  Dense.suffix (start := 160) (count := 8) qP05_168 pP05_160

private noncomputable def vP05_152 : Nat :=
  sevenBlock! P 4312 7 0 5 152 8 vP05_160

private theorem pP05_152 :
    Dense.pack ((P.drop 152).take 8) 4312 7 0 5 vP05_160 = vP05_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_152 : Dense.pack (P.drop 152) 4312 7 0 5 0 = vP05_152 :=
  Dense.suffix (start := 152) (count := 8) qP05_160 pP05_152

private noncomputable def vP05_144 : Nat :=
  sevenBlock! P 4312 7 0 5 144 8 vP05_152

private theorem pP05_144 :
    Dense.pack ((P.drop 144).take 8) 4312 7 0 5 vP05_152 = vP05_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_144 : Dense.pack (P.drop 144) 4312 7 0 5 0 = vP05_144 :=
  Dense.suffix (start := 144) (count := 8) qP05_152 pP05_144

private noncomputable def vP05_136 : Nat :=
  sevenBlock! P 4312 7 0 5 136 8 vP05_144

private theorem pP05_136 :
    Dense.pack ((P.drop 136).take 8) 4312 7 0 5 vP05_144 = vP05_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_136 : Dense.pack (P.drop 136) 4312 7 0 5 0 = vP05_136 :=
  Dense.suffix (start := 136) (count := 8) qP05_144 pP05_136

private noncomputable def vP05_128 : Nat :=
  sevenBlock! P 4312 7 0 5 128 8 vP05_136

private theorem pP05_128 :
    Dense.pack ((P.drop 128).take 8) 4312 7 0 5 vP05_136 = vP05_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_128 : Dense.pack (P.drop 128) 4312 7 0 5 0 = vP05_128 :=
  Dense.suffix (start := 128) (count := 8) qP05_136 pP05_128

private noncomputable def vP05_120 : Nat :=
  sevenBlock! P 4312 7 0 5 120 8 vP05_128

private theorem pP05_120 :
    Dense.pack ((P.drop 120).take 8) 4312 7 0 5 vP05_128 = vP05_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_120 : Dense.pack (P.drop 120) 4312 7 0 5 0 = vP05_120 :=
  Dense.suffix (start := 120) (count := 8) qP05_128 pP05_120

private noncomputable def vP05_112 : Nat :=
  sevenBlock! P 4312 7 0 5 112 8 vP05_120

private theorem pP05_112 :
    Dense.pack ((P.drop 112).take 8) 4312 7 0 5 vP05_120 = vP05_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_112 : Dense.pack (P.drop 112) 4312 7 0 5 0 = vP05_112 :=
  Dense.suffix (start := 112) (count := 8) qP05_120 pP05_112

private noncomputable def vP05_104 : Nat :=
  sevenBlock! P 4312 7 0 5 104 8 vP05_112

private theorem pP05_104 :
    Dense.pack ((P.drop 104).take 8) 4312 7 0 5 vP05_112 = vP05_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_104 : Dense.pack (P.drop 104) 4312 7 0 5 0 = vP05_104 :=
  Dense.suffix (start := 104) (count := 8) qP05_112 pP05_104

private noncomputable def vP05_96 : Nat :=
  sevenBlock! P 4312 7 0 5 96 8 vP05_104

private theorem pP05_96 :
    Dense.pack ((P.drop 96).take 8) 4312 7 0 5 vP05_104 = vP05_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_96 : Dense.pack (P.drop 96) 4312 7 0 5 0 = vP05_96 :=
  Dense.suffix (start := 96) (count := 8) qP05_104 pP05_96

private noncomputable def vP05_88 : Nat :=
  sevenBlock! P 4312 7 0 5 88 8 vP05_96

private theorem pP05_88 :
    Dense.pack ((P.drop 88).take 8) 4312 7 0 5 vP05_96 = vP05_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_88 : Dense.pack (P.drop 88) 4312 7 0 5 0 = vP05_88 :=
  Dense.suffix (start := 88) (count := 8) qP05_96 pP05_88

private noncomputable def vP05_80 : Nat :=
  sevenBlock! P 4312 7 0 5 80 8 vP05_88

private theorem pP05_80 :
    Dense.pack ((P.drop 80).take 8) 4312 7 0 5 vP05_88 = vP05_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_80 : Dense.pack (P.drop 80) 4312 7 0 5 0 = vP05_80 :=
  Dense.suffix (start := 80) (count := 8) qP05_88 pP05_80

private noncomputable def vP05_72 : Nat :=
  sevenBlock! P 4312 7 0 5 72 8 vP05_80

private theorem pP05_72 :
    Dense.pack ((P.drop 72).take 8) 4312 7 0 5 vP05_80 = vP05_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_72 : Dense.pack (P.drop 72) 4312 7 0 5 0 = vP05_72 :=
  Dense.suffix (start := 72) (count := 8) qP05_80 pP05_72

private noncomputable def vP05_64 : Nat :=
  sevenBlock! P 4312 7 0 5 64 8 vP05_72

private theorem pP05_64 :
    Dense.pack ((P.drop 64).take 8) 4312 7 0 5 vP05_72 = vP05_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_64 : Dense.pack (P.drop 64) 4312 7 0 5 0 = vP05_64 :=
  Dense.suffix (start := 64) (count := 8) qP05_72 pP05_64

private noncomputable def vP05_56 : Nat :=
  sevenBlock! P 4312 7 0 5 56 8 vP05_64

private theorem pP05_56 :
    Dense.pack ((P.drop 56).take 8) 4312 7 0 5 vP05_64 = vP05_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_56 : Dense.pack (P.drop 56) 4312 7 0 5 0 = vP05_56 :=
  Dense.suffix (start := 56) (count := 8) qP05_64 pP05_56

private noncomputable def vP05_48 : Nat :=
  sevenBlock! P 4312 7 0 5 48 8 vP05_56

private theorem pP05_48 :
    Dense.pack ((P.drop 48).take 8) 4312 7 0 5 vP05_56 = vP05_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_48 : Dense.pack (P.drop 48) 4312 7 0 5 0 = vP05_48 :=
  Dense.suffix (start := 48) (count := 8) qP05_56 pP05_48

private noncomputable def vP05_40 : Nat :=
  sevenBlock! P 4312 7 0 5 40 8 vP05_48

private theorem pP05_40 :
    Dense.pack ((P.drop 40).take 8) 4312 7 0 5 vP05_48 = vP05_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_40 : Dense.pack (P.drop 40) 4312 7 0 5 0 = vP05_40 :=
  Dense.suffix (start := 40) (count := 8) qP05_48 pP05_40

private noncomputable def vP05_32 : Nat :=
  sevenBlock! P 4312 7 0 5 32 8 vP05_40

private theorem pP05_32 :
    Dense.pack ((P.drop 32).take 8) 4312 7 0 5 vP05_40 = vP05_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_32 : Dense.pack (P.drop 32) 4312 7 0 5 0 = vP05_32 :=
  Dense.suffix (start := 32) (count := 8) qP05_40 pP05_32

private noncomputable def vP05_24 : Nat :=
  sevenBlock! P 4312 7 0 5 24 8 vP05_32

private theorem pP05_24 :
    Dense.pack ((P.drop 24).take 8) 4312 7 0 5 vP05_32 = vP05_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_24 : Dense.pack (P.drop 24) 4312 7 0 5 0 = vP05_24 :=
  Dense.suffix (start := 24) (count := 8) qP05_32 pP05_24

private noncomputable def vP05_16 : Nat :=
  sevenBlock! P 4312 7 0 5 16 8 vP05_24

private theorem pP05_16 :
    Dense.pack ((P.drop 16).take 8) 4312 7 0 5 vP05_24 = vP05_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_16 : Dense.pack (P.drop 16) 4312 7 0 5 0 = vP05_16 :=
  Dense.suffix (start := 16) (count := 8) qP05_24 pP05_16

private noncomputable def vP05_8 : Nat :=
  sevenBlock! P 4312 7 0 5 8 8 vP05_16

private theorem pP05_8 :
    Dense.pack ((P.drop 8).take 8) 4312 7 0 5 vP05_16 = vP05_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_8 : Dense.pack (P.drop 8) 4312 7 0 5 0 = vP05_8 :=
  Dense.suffix (start := 8) (count := 8) qP05_16 pP05_8

private noncomputable def vP05_0 : Nat :=
  sevenBlock! P 4312 7 0 5 0 8 vP05_8

private theorem pP05_0 : Dense.pack (P.take 8) 4312 7 0 5 vP05_8 = vP05_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_0 : Dense.pack P 4312 7 0 5 0 = vP05_0 :=
  Dense.first (count := 8) qP05_8 pP05_0

private noncomputable def vQ05_168 : Nat :=
  sevenBlock! Q 4312 7 0 5 168 5 0

private theorem qQ05_168 : Dense.pack (Q.drop 168) 4312 7 0 5 0 = vQ05_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ05_160 : Nat :=
  sevenBlock! Q 4312 7 0 5 160 8 vQ05_168

private theorem pQ05_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 7 0 5 vQ05_168 = vQ05_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_160 : Dense.pack (Q.drop 160) 4312 7 0 5 0 = vQ05_160 :=
  Dense.suffix (start := 160) (count := 8) qQ05_168 pQ05_160

private noncomputable def vQ05_152 : Nat :=
  sevenBlock! Q 4312 7 0 5 152 8 vQ05_160

private theorem pQ05_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 7 0 5 vQ05_160 = vQ05_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_152 : Dense.pack (Q.drop 152) 4312 7 0 5 0 = vQ05_152 :=
  Dense.suffix (start := 152) (count := 8) qQ05_160 pQ05_152

private noncomputable def vQ05_144 : Nat :=
  sevenBlock! Q 4312 7 0 5 144 8 vQ05_152

private theorem pQ05_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 7 0 5 vQ05_152 = vQ05_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_144 : Dense.pack (Q.drop 144) 4312 7 0 5 0 = vQ05_144 :=
  Dense.suffix (start := 144) (count := 8) qQ05_152 pQ05_144

private noncomputable def vQ05_136 : Nat :=
  sevenBlock! Q 4312 7 0 5 136 8 vQ05_144

private theorem pQ05_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 7 0 5 vQ05_144 = vQ05_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_136 : Dense.pack (Q.drop 136) 4312 7 0 5 0 = vQ05_136 :=
  Dense.suffix (start := 136) (count := 8) qQ05_144 pQ05_136

private noncomputable def vQ05_128 : Nat :=
  sevenBlock! Q 4312 7 0 5 128 8 vQ05_136

private theorem pQ05_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 7 0 5 vQ05_136 = vQ05_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_128 : Dense.pack (Q.drop 128) 4312 7 0 5 0 = vQ05_128 :=
  Dense.suffix (start := 128) (count := 8) qQ05_136 pQ05_128

private noncomputable def vQ05_120 : Nat :=
  sevenBlock! Q 4312 7 0 5 120 8 vQ05_128

private theorem pQ05_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 7 0 5 vQ05_128 = vQ05_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_120 : Dense.pack (Q.drop 120) 4312 7 0 5 0 = vQ05_120 :=
  Dense.suffix (start := 120) (count := 8) qQ05_128 pQ05_120

private noncomputable def vQ05_112 : Nat :=
  sevenBlock! Q 4312 7 0 5 112 8 vQ05_120

private theorem pQ05_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 7 0 5 vQ05_120 = vQ05_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_112 : Dense.pack (Q.drop 112) 4312 7 0 5 0 = vQ05_112 :=
  Dense.suffix (start := 112) (count := 8) qQ05_120 pQ05_112

private noncomputable def vQ05_104 : Nat :=
  sevenBlock! Q 4312 7 0 5 104 8 vQ05_112

private theorem pQ05_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 7 0 5 vQ05_112 = vQ05_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_104 : Dense.pack (Q.drop 104) 4312 7 0 5 0 = vQ05_104 :=
  Dense.suffix (start := 104) (count := 8) qQ05_112 pQ05_104

private noncomputable def vQ05_96 : Nat :=
  sevenBlock! Q 4312 7 0 5 96 8 vQ05_104

private theorem pQ05_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 7 0 5 vQ05_104 = vQ05_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_96 : Dense.pack (Q.drop 96) 4312 7 0 5 0 = vQ05_96 :=
  Dense.suffix (start := 96) (count := 8) qQ05_104 pQ05_96

private noncomputable def vQ05_88 : Nat :=
  sevenBlock! Q 4312 7 0 5 88 8 vQ05_96

private theorem pQ05_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 7 0 5 vQ05_96 = vQ05_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_88 : Dense.pack (Q.drop 88) 4312 7 0 5 0 = vQ05_88 :=
  Dense.suffix (start := 88) (count := 8) qQ05_96 pQ05_88

private noncomputable def vQ05_80 : Nat :=
  sevenBlock! Q 4312 7 0 5 80 8 vQ05_88

private theorem pQ05_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 7 0 5 vQ05_88 = vQ05_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_80 : Dense.pack (Q.drop 80) 4312 7 0 5 0 = vQ05_80 :=
  Dense.suffix (start := 80) (count := 8) qQ05_88 pQ05_80

private noncomputable def vQ05_72 : Nat :=
  sevenBlock! Q 4312 7 0 5 72 8 vQ05_80

private theorem pQ05_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 7 0 5 vQ05_80 = vQ05_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_72 : Dense.pack (Q.drop 72) 4312 7 0 5 0 = vQ05_72 :=
  Dense.suffix (start := 72) (count := 8) qQ05_80 pQ05_72

private noncomputable def vQ05_64 : Nat :=
  sevenBlock! Q 4312 7 0 5 64 8 vQ05_72

private theorem pQ05_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 7 0 5 vQ05_72 = vQ05_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_64 : Dense.pack (Q.drop 64) 4312 7 0 5 0 = vQ05_64 :=
  Dense.suffix (start := 64) (count := 8) qQ05_72 pQ05_64

private noncomputable def vQ05_56 : Nat :=
  sevenBlock! Q 4312 7 0 5 56 8 vQ05_64

private theorem pQ05_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 7 0 5 vQ05_64 = vQ05_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_56 : Dense.pack (Q.drop 56) 4312 7 0 5 0 = vQ05_56 :=
  Dense.suffix (start := 56) (count := 8) qQ05_64 pQ05_56

private noncomputable def vQ05_48 : Nat :=
  sevenBlock! Q 4312 7 0 5 48 8 vQ05_56

private theorem pQ05_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 7 0 5 vQ05_56 = vQ05_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_48 : Dense.pack (Q.drop 48) 4312 7 0 5 0 = vQ05_48 :=
  Dense.suffix (start := 48) (count := 8) qQ05_56 pQ05_48

private noncomputable def vQ05_40 : Nat :=
  sevenBlock! Q 4312 7 0 5 40 8 vQ05_48

private theorem pQ05_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 7 0 5 vQ05_48 = vQ05_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_40 : Dense.pack (Q.drop 40) 4312 7 0 5 0 = vQ05_40 :=
  Dense.suffix (start := 40) (count := 8) qQ05_48 pQ05_40

private noncomputable def vQ05_32 : Nat :=
  sevenBlock! Q 4312 7 0 5 32 8 vQ05_40

private theorem pQ05_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 7 0 5 vQ05_40 = vQ05_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_32 : Dense.pack (Q.drop 32) 4312 7 0 5 0 = vQ05_32 :=
  Dense.suffix (start := 32) (count := 8) qQ05_40 pQ05_32

private noncomputable def vQ05_24 : Nat :=
  sevenBlock! Q 4312 7 0 5 24 8 vQ05_32

private theorem pQ05_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 7 0 5 vQ05_32 = vQ05_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_24 : Dense.pack (Q.drop 24) 4312 7 0 5 0 = vQ05_24 :=
  Dense.suffix (start := 24) (count := 8) qQ05_32 pQ05_24

private noncomputable def vQ05_16 : Nat :=
  sevenBlock! Q 4312 7 0 5 16 8 vQ05_24

private theorem pQ05_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 7 0 5 vQ05_24 = vQ05_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_16 : Dense.pack (Q.drop 16) 4312 7 0 5 0 = vQ05_16 :=
  Dense.suffix (start := 16) (count := 8) qQ05_24 pQ05_16

private noncomputable def vQ05_8 : Nat :=
  sevenBlock! Q 4312 7 0 5 8 8 vQ05_16

private theorem pQ05_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 7 0 5 vQ05_16 = vQ05_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_8 : Dense.pack (Q.drop 8) 4312 7 0 5 0 = vQ05_8 :=
  Dense.suffix (start := 8) (count := 8) qQ05_16 pQ05_8

private theorem pQ05_0 : Dense.pack (Q.take 8) 4312 7 0 5 vQ05_8 = vP05_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_0 : Dense.pack Q 4312 7 0 5 0 = vP05_0 :=
  Dense.first (count := 8) qQ05_8 pQ05_0

theorem joinedB05 : Dense.widePack P 4312 7 0 5 0 = Dense.widePack Q 4312 7 0 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP05_0.trans qQ05_0.symm

private noncomputable def vP06_168 : Nat :=
  sevenBlock! P 4312 12 0 6 168 5 0

private theorem qP06_168 : Dense.pack (P.drop 168) 4312 12 0 6 0 = vP06_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP06_160 : Nat :=
  sevenBlock! P 4312 12 0 6 160 8 vP06_168

private theorem pP06_160 :
    Dense.pack ((P.drop 160).take 8) 4312 12 0 6 vP06_168 = vP06_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_160 : Dense.pack (P.drop 160) 4312 12 0 6 0 = vP06_160 :=
  Dense.suffix (start := 160) (count := 8) qP06_168 pP06_160

private noncomputable def vP06_152 : Nat :=
  sevenBlock! P 4312 12 0 6 152 8 vP06_160

private theorem pP06_152 :
    Dense.pack ((P.drop 152).take 8) 4312 12 0 6 vP06_160 = vP06_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_152 : Dense.pack (P.drop 152) 4312 12 0 6 0 = vP06_152 :=
  Dense.suffix (start := 152) (count := 8) qP06_160 pP06_152

private noncomputable def vP06_144 : Nat :=
  sevenBlock! P 4312 12 0 6 144 8 vP06_152

private theorem pP06_144 :
    Dense.pack ((P.drop 144).take 8) 4312 12 0 6 vP06_152 = vP06_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_144 : Dense.pack (P.drop 144) 4312 12 0 6 0 = vP06_144 :=
  Dense.suffix (start := 144) (count := 8) qP06_152 pP06_144

private noncomputable def vP06_136 : Nat :=
  sevenBlock! P 4312 12 0 6 136 8 vP06_144

private theorem pP06_136 :
    Dense.pack ((P.drop 136).take 8) 4312 12 0 6 vP06_144 = vP06_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_136 : Dense.pack (P.drop 136) 4312 12 0 6 0 = vP06_136 :=
  Dense.suffix (start := 136) (count := 8) qP06_144 pP06_136

private noncomputable def vP06_128 : Nat :=
  sevenBlock! P 4312 12 0 6 128 8 vP06_136

private theorem pP06_128 :
    Dense.pack ((P.drop 128).take 8) 4312 12 0 6 vP06_136 = vP06_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_128 : Dense.pack (P.drop 128) 4312 12 0 6 0 = vP06_128 :=
  Dense.suffix (start := 128) (count := 8) qP06_136 pP06_128

private noncomputable def vP06_120 : Nat :=
  sevenBlock! P 4312 12 0 6 120 8 vP06_128

private theorem pP06_120 :
    Dense.pack ((P.drop 120).take 8) 4312 12 0 6 vP06_128 = vP06_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_120 : Dense.pack (P.drop 120) 4312 12 0 6 0 = vP06_120 :=
  Dense.suffix (start := 120) (count := 8) qP06_128 pP06_120

private noncomputable def vP06_112 : Nat :=
  sevenBlock! P 4312 12 0 6 112 8 vP06_120

private theorem pP06_112 :
    Dense.pack ((P.drop 112).take 8) 4312 12 0 6 vP06_120 = vP06_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_112 : Dense.pack (P.drop 112) 4312 12 0 6 0 = vP06_112 :=
  Dense.suffix (start := 112) (count := 8) qP06_120 pP06_112

private noncomputable def vP06_104 : Nat :=
  sevenBlock! P 4312 12 0 6 104 8 vP06_112

private theorem pP06_104 :
    Dense.pack ((P.drop 104).take 8) 4312 12 0 6 vP06_112 = vP06_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_104 : Dense.pack (P.drop 104) 4312 12 0 6 0 = vP06_104 :=
  Dense.suffix (start := 104) (count := 8) qP06_112 pP06_104

private noncomputable def vP06_96 : Nat :=
  sevenBlock! P 4312 12 0 6 96 8 vP06_104

private theorem pP06_96 :
    Dense.pack ((P.drop 96).take 8) 4312 12 0 6 vP06_104 = vP06_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_96 : Dense.pack (P.drop 96) 4312 12 0 6 0 = vP06_96 :=
  Dense.suffix (start := 96) (count := 8) qP06_104 pP06_96

private noncomputable def vP06_88 : Nat :=
  sevenBlock! P 4312 12 0 6 88 8 vP06_96

private theorem pP06_88 :
    Dense.pack ((P.drop 88).take 8) 4312 12 0 6 vP06_96 = vP06_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_88 : Dense.pack (P.drop 88) 4312 12 0 6 0 = vP06_88 :=
  Dense.suffix (start := 88) (count := 8) qP06_96 pP06_88

private noncomputable def vP06_80 : Nat :=
  sevenBlock! P 4312 12 0 6 80 8 vP06_88

private theorem pP06_80 :
    Dense.pack ((P.drop 80).take 8) 4312 12 0 6 vP06_88 = vP06_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_80 : Dense.pack (P.drop 80) 4312 12 0 6 0 = vP06_80 :=
  Dense.suffix (start := 80) (count := 8) qP06_88 pP06_80

private noncomputable def vP06_72 : Nat :=
  sevenBlock! P 4312 12 0 6 72 8 vP06_80

private theorem pP06_72 :
    Dense.pack ((P.drop 72).take 8) 4312 12 0 6 vP06_80 = vP06_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_72 : Dense.pack (P.drop 72) 4312 12 0 6 0 = vP06_72 :=
  Dense.suffix (start := 72) (count := 8) qP06_80 pP06_72

private noncomputable def vP06_64 : Nat :=
  sevenBlock! P 4312 12 0 6 64 8 vP06_72

private theorem pP06_64 :
    Dense.pack ((P.drop 64).take 8) 4312 12 0 6 vP06_72 = vP06_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_64 : Dense.pack (P.drop 64) 4312 12 0 6 0 = vP06_64 :=
  Dense.suffix (start := 64) (count := 8) qP06_72 pP06_64

private noncomputable def vP06_56 : Nat :=
  sevenBlock! P 4312 12 0 6 56 8 vP06_64

private theorem pP06_56 :
    Dense.pack ((P.drop 56).take 8) 4312 12 0 6 vP06_64 = vP06_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_56 : Dense.pack (P.drop 56) 4312 12 0 6 0 = vP06_56 :=
  Dense.suffix (start := 56) (count := 8) qP06_64 pP06_56

private noncomputable def vP06_48 : Nat :=
  sevenBlock! P 4312 12 0 6 48 8 vP06_56

private theorem pP06_48 :
    Dense.pack ((P.drop 48).take 8) 4312 12 0 6 vP06_56 = vP06_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_48 : Dense.pack (P.drop 48) 4312 12 0 6 0 = vP06_48 :=
  Dense.suffix (start := 48) (count := 8) qP06_56 pP06_48

private noncomputable def vP06_40 : Nat :=
  sevenBlock! P 4312 12 0 6 40 8 vP06_48

private theorem pP06_40 :
    Dense.pack ((P.drop 40).take 8) 4312 12 0 6 vP06_48 = vP06_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_40 : Dense.pack (P.drop 40) 4312 12 0 6 0 = vP06_40 :=
  Dense.suffix (start := 40) (count := 8) qP06_48 pP06_40

private noncomputable def vP06_32 : Nat :=
  sevenBlock! P 4312 12 0 6 32 8 vP06_40

private theorem pP06_32 :
    Dense.pack ((P.drop 32).take 8) 4312 12 0 6 vP06_40 = vP06_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_32 : Dense.pack (P.drop 32) 4312 12 0 6 0 = vP06_32 :=
  Dense.suffix (start := 32) (count := 8) qP06_40 pP06_32

private noncomputable def vP06_24 : Nat :=
  sevenBlock! P 4312 12 0 6 24 8 vP06_32

private theorem pP06_24 :
    Dense.pack ((P.drop 24).take 8) 4312 12 0 6 vP06_32 = vP06_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_24 : Dense.pack (P.drop 24) 4312 12 0 6 0 = vP06_24 :=
  Dense.suffix (start := 24) (count := 8) qP06_32 pP06_24

private noncomputable def vP06_16 : Nat :=
  sevenBlock! P 4312 12 0 6 16 8 vP06_24

private theorem pP06_16 :
    Dense.pack ((P.drop 16).take 8) 4312 12 0 6 vP06_24 = vP06_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_16 : Dense.pack (P.drop 16) 4312 12 0 6 0 = vP06_16 :=
  Dense.suffix (start := 16) (count := 8) qP06_24 pP06_16

private noncomputable def vP06_8 : Nat :=
  sevenBlock! P 4312 12 0 6 8 8 vP06_16

private theorem pP06_8 :
    Dense.pack ((P.drop 8).take 8) 4312 12 0 6 vP06_16 = vP06_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_8 : Dense.pack (P.drop 8) 4312 12 0 6 0 = vP06_8 :=
  Dense.suffix (start := 8) (count := 8) qP06_16 pP06_8

private noncomputable def vP06_0 : Nat :=
  sevenBlock! P 4312 12 0 6 0 8 vP06_8

private theorem pP06_0 : Dense.pack (P.take 8) 4312 12 0 6 vP06_8 = vP06_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_0 : Dense.pack P 4312 12 0 6 0 = vP06_0 :=
  Dense.first (count := 8) qP06_8 pP06_0

private noncomputable def vQ06_168 : Nat :=
  sevenBlock! Q 4312 12 0 6 168 5 0

private theorem qQ06_168 : Dense.pack (Q.drop 168) 4312 12 0 6 0 = vQ06_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ06_160 : Nat :=
  sevenBlock! Q 4312 12 0 6 160 8 vQ06_168

private theorem pQ06_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 12 0 6 vQ06_168 = vQ06_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_160 : Dense.pack (Q.drop 160) 4312 12 0 6 0 = vQ06_160 :=
  Dense.suffix (start := 160) (count := 8) qQ06_168 pQ06_160

private noncomputable def vQ06_152 : Nat :=
  sevenBlock! Q 4312 12 0 6 152 8 vQ06_160

private theorem pQ06_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 12 0 6 vQ06_160 = vQ06_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_152 : Dense.pack (Q.drop 152) 4312 12 0 6 0 = vQ06_152 :=
  Dense.suffix (start := 152) (count := 8) qQ06_160 pQ06_152

private noncomputable def vQ06_144 : Nat :=
  sevenBlock! Q 4312 12 0 6 144 8 vQ06_152

private theorem pQ06_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 12 0 6 vQ06_152 = vQ06_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_144 : Dense.pack (Q.drop 144) 4312 12 0 6 0 = vQ06_144 :=
  Dense.suffix (start := 144) (count := 8) qQ06_152 pQ06_144

private noncomputable def vQ06_136 : Nat :=
  sevenBlock! Q 4312 12 0 6 136 8 vQ06_144

private theorem pQ06_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 12 0 6 vQ06_144 = vQ06_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_136 : Dense.pack (Q.drop 136) 4312 12 0 6 0 = vQ06_136 :=
  Dense.suffix (start := 136) (count := 8) qQ06_144 pQ06_136

private noncomputable def vQ06_128 : Nat :=
  sevenBlock! Q 4312 12 0 6 128 8 vQ06_136

private theorem pQ06_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 12 0 6 vQ06_136 = vQ06_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_128 : Dense.pack (Q.drop 128) 4312 12 0 6 0 = vQ06_128 :=
  Dense.suffix (start := 128) (count := 8) qQ06_136 pQ06_128

private noncomputable def vQ06_120 : Nat :=
  sevenBlock! Q 4312 12 0 6 120 8 vQ06_128

private theorem pQ06_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 12 0 6 vQ06_128 = vQ06_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_120 : Dense.pack (Q.drop 120) 4312 12 0 6 0 = vQ06_120 :=
  Dense.suffix (start := 120) (count := 8) qQ06_128 pQ06_120

private noncomputable def vQ06_112 : Nat :=
  sevenBlock! Q 4312 12 0 6 112 8 vQ06_120

private theorem pQ06_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 12 0 6 vQ06_120 = vQ06_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_112 : Dense.pack (Q.drop 112) 4312 12 0 6 0 = vQ06_112 :=
  Dense.suffix (start := 112) (count := 8) qQ06_120 pQ06_112

private noncomputable def vQ06_104 : Nat :=
  sevenBlock! Q 4312 12 0 6 104 8 vQ06_112

private theorem pQ06_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 12 0 6 vQ06_112 = vQ06_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_104 : Dense.pack (Q.drop 104) 4312 12 0 6 0 = vQ06_104 :=
  Dense.suffix (start := 104) (count := 8) qQ06_112 pQ06_104

private noncomputable def vQ06_96 : Nat :=
  sevenBlock! Q 4312 12 0 6 96 8 vQ06_104

private theorem pQ06_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 12 0 6 vQ06_104 = vQ06_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_96 : Dense.pack (Q.drop 96) 4312 12 0 6 0 = vQ06_96 :=
  Dense.suffix (start := 96) (count := 8) qQ06_104 pQ06_96

private noncomputable def vQ06_88 : Nat :=
  sevenBlock! Q 4312 12 0 6 88 8 vQ06_96

private theorem pQ06_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 12 0 6 vQ06_96 = vQ06_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_88 : Dense.pack (Q.drop 88) 4312 12 0 6 0 = vQ06_88 :=
  Dense.suffix (start := 88) (count := 8) qQ06_96 pQ06_88

private noncomputable def vQ06_80 : Nat :=
  sevenBlock! Q 4312 12 0 6 80 8 vQ06_88

private theorem pQ06_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 12 0 6 vQ06_88 = vQ06_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_80 : Dense.pack (Q.drop 80) 4312 12 0 6 0 = vQ06_80 :=
  Dense.suffix (start := 80) (count := 8) qQ06_88 pQ06_80

private noncomputable def vQ06_72 : Nat :=
  sevenBlock! Q 4312 12 0 6 72 8 vQ06_80

private theorem pQ06_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 12 0 6 vQ06_80 = vQ06_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_72 : Dense.pack (Q.drop 72) 4312 12 0 6 0 = vQ06_72 :=
  Dense.suffix (start := 72) (count := 8) qQ06_80 pQ06_72

private noncomputable def vQ06_64 : Nat :=
  sevenBlock! Q 4312 12 0 6 64 8 vQ06_72

private theorem pQ06_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 12 0 6 vQ06_72 = vQ06_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_64 : Dense.pack (Q.drop 64) 4312 12 0 6 0 = vQ06_64 :=
  Dense.suffix (start := 64) (count := 8) qQ06_72 pQ06_64

private noncomputable def vQ06_56 : Nat :=
  sevenBlock! Q 4312 12 0 6 56 8 vQ06_64

private theorem pQ06_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 12 0 6 vQ06_64 = vQ06_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_56 : Dense.pack (Q.drop 56) 4312 12 0 6 0 = vQ06_56 :=
  Dense.suffix (start := 56) (count := 8) qQ06_64 pQ06_56

private noncomputable def vQ06_48 : Nat :=
  sevenBlock! Q 4312 12 0 6 48 8 vQ06_56

private theorem pQ06_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 12 0 6 vQ06_56 = vQ06_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_48 : Dense.pack (Q.drop 48) 4312 12 0 6 0 = vQ06_48 :=
  Dense.suffix (start := 48) (count := 8) qQ06_56 pQ06_48

private noncomputable def vQ06_40 : Nat :=
  sevenBlock! Q 4312 12 0 6 40 8 vQ06_48

private theorem pQ06_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 12 0 6 vQ06_48 = vQ06_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_40 : Dense.pack (Q.drop 40) 4312 12 0 6 0 = vQ06_40 :=
  Dense.suffix (start := 40) (count := 8) qQ06_48 pQ06_40

private noncomputable def vQ06_32 : Nat :=
  sevenBlock! Q 4312 12 0 6 32 8 vQ06_40

private theorem pQ06_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 12 0 6 vQ06_40 = vQ06_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_32 : Dense.pack (Q.drop 32) 4312 12 0 6 0 = vQ06_32 :=
  Dense.suffix (start := 32) (count := 8) qQ06_40 pQ06_32

private noncomputable def vQ06_24 : Nat :=
  sevenBlock! Q 4312 12 0 6 24 8 vQ06_32

private theorem pQ06_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 12 0 6 vQ06_32 = vQ06_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_24 : Dense.pack (Q.drop 24) 4312 12 0 6 0 = vQ06_24 :=
  Dense.suffix (start := 24) (count := 8) qQ06_32 pQ06_24

private noncomputable def vQ06_16 : Nat :=
  sevenBlock! Q 4312 12 0 6 16 8 vQ06_24

private theorem pQ06_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 12 0 6 vQ06_24 = vQ06_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_16 : Dense.pack (Q.drop 16) 4312 12 0 6 0 = vQ06_16 :=
  Dense.suffix (start := 16) (count := 8) qQ06_24 pQ06_16

private noncomputable def vQ06_8 : Nat :=
  sevenBlock! Q 4312 12 0 6 8 8 vQ06_16

private theorem pQ06_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 12 0 6 vQ06_16 = vQ06_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_8 : Dense.pack (Q.drop 8) 4312 12 0 6 0 = vQ06_8 :=
  Dense.suffix (start := 8) (count := 8) qQ06_16 pQ06_8

private theorem pQ06_0 : Dense.pack (Q.take 8) 4312 12 0 6 vQ06_8 = vP06_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_0 : Dense.pack Q 4312 12 0 6 0 = vP06_0 :=
  Dense.first (count := 8) qQ06_8 pQ06_0

theorem joinedB06 : Dense.widePack P 4312 12 0 6 0 = Dense.widePack Q 4312 12 0 6 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP06_0.trans qQ06_0.symm

private noncomputable def vP07_168 : Nat :=
  sevenBlock! P 4312 5 0 7 168 5 0

private theorem qP07_168 : Dense.pack (P.drop 168) 4312 5 0 7 0 = vP07_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP07_160 : Nat :=
  sevenBlock! P 4312 5 0 7 160 8 vP07_168

private theorem pP07_160 :
    Dense.pack ((P.drop 160).take 8) 4312 5 0 7 vP07_168 = vP07_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_160 : Dense.pack (P.drop 160) 4312 5 0 7 0 = vP07_160 :=
  Dense.suffix (start := 160) (count := 8) qP07_168 pP07_160

private noncomputable def vP07_152 : Nat :=
  sevenBlock! P 4312 5 0 7 152 8 vP07_160

private theorem pP07_152 :
    Dense.pack ((P.drop 152).take 8) 4312 5 0 7 vP07_160 = vP07_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_152 : Dense.pack (P.drop 152) 4312 5 0 7 0 = vP07_152 :=
  Dense.suffix (start := 152) (count := 8) qP07_160 pP07_152

private noncomputable def vP07_144 : Nat :=
  sevenBlock! P 4312 5 0 7 144 8 vP07_152

private theorem pP07_144 :
    Dense.pack ((P.drop 144).take 8) 4312 5 0 7 vP07_152 = vP07_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_144 : Dense.pack (P.drop 144) 4312 5 0 7 0 = vP07_144 :=
  Dense.suffix (start := 144) (count := 8) qP07_152 pP07_144

private noncomputable def vP07_136 : Nat :=
  sevenBlock! P 4312 5 0 7 136 8 vP07_144

private theorem pP07_136 :
    Dense.pack ((P.drop 136).take 8) 4312 5 0 7 vP07_144 = vP07_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_136 : Dense.pack (P.drop 136) 4312 5 0 7 0 = vP07_136 :=
  Dense.suffix (start := 136) (count := 8) qP07_144 pP07_136

private noncomputable def vP07_128 : Nat :=
  sevenBlock! P 4312 5 0 7 128 8 vP07_136

private theorem pP07_128 :
    Dense.pack ((P.drop 128).take 8) 4312 5 0 7 vP07_136 = vP07_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_128 : Dense.pack (P.drop 128) 4312 5 0 7 0 = vP07_128 :=
  Dense.suffix (start := 128) (count := 8) qP07_136 pP07_128

private noncomputable def vP07_120 : Nat :=
  sevenBlock! P 4312 5 0 7 120 8 vP07_128

private theorem pP07_120 :
    Dense.pack ((P.drop 120).take 8) 4312 5 0 7 vP07_128 = vP07_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_120 : Dense.pack (P.drop 120) 4312 5 0 7 0 = vP07_120 :=
  Dense.suffix (start := 120) (count := 8) qP07_128 pP07_120

private noncomputable def vP07_112 : Nat :=
  sevenBlock! P 4312 5 0 7 112 8 vP07_120

private theorem pP07_112 :
    Dense.pack ((P.drop 112).take 8) 4312 5 0 7 vP07_120 = vP07_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_112 : Dense.pack (P.drop 112) 4312 5 0 7 0 = vP07_112 :=
  Dense.suffix (start := 112) (count := 8) qP07_120 pP07_112

private noncomputable def vP07_104 : Nat :=
  sevenBlock! P 4312 5 0 7 104 8 vP07_112

private theorem pP07_104 :
    Dense.pack ((P.drop 104).take 8) 4312 5 0 7 vP07_112 = vP07_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_104 : Dense.pack (P.drop 104) 4312 5 0 7 0 = vP07_104 :=
  Dense.suffix (start := 104) (count := 8) qP07_112 pP07_104

private noncomputable def vP07_96 : Nat :=
  sevenBlock! P 4312 5 0 7 96 8 vP07_104

private theorem pP07_96 :
    Dense.pack ((P.drop 96).take 8) 4312 5 0 7 vP07_104 = vP07_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_96 : Dense.pack (P.drop 96) 4312 5 0 7 0 = vP07_96 :=
  Dense.suffix (start := 96) (count := 8) qP07_104 pP07_96

private noncomputable def vP07_88 : Nat :=
  sevenBlock! P 4312 5 0 7 88 8 vP07_96

private theorem pP07_88 :
    Dense.pack ((P.drop 88).take 8) 4312 5 0 7 vP07_96 = vP07_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_88 : Dense.pack (P.drop 88) 4312 5 0 7 0 = vP07_88 :=
  Dense.suffix (start := 88) (count := 8) qP07_96 pP07_88

private noncomputable def vP07_80 : Nat :=
  sevenBlock! P 4312 5 0 7 80 8 vP07_88

private theorem pP07_80 :
    Dense.pack ((P.drop 80).take 8) 4312 5 0 7 vP07_88 = vP07_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_80 : Dense.pack (P.drop 80) 4312 5 0 7 0 = vP07_80 :=
  Dense.suffix (start := 80) (count := 8) qP07_88 pP07_80

private noncomputable def vP07_72 : Nat :=
  sevenBlock! P 4312 5 0 7 72 8 vP07_80

private theorem pP07_72 :
    Dense.pack ((P.drop 72).take 8) 4312 5 0 7 vP07_80 = vP07_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_72 : Dense.pack (P.drop 72) 4312 5 0 7 0 = vP07_72 :=
  Dense.suffix (start := 72) (count := 8) qP07_80 pP07_72

private noncomputable def vP07_64 : Nat :=
  sevenBlock! P 4312 5 0 7 64 8 vP07_72

private theorem pP07_64 :
    Dense.pack ((P.drop 64).take 8) 4312 5 0 7 vP07_72 = vP07_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_64 : Dense.pack (P.drop 64) 4312 5 0 7 0 = vP07_64 :=
  Dense.suffix (start := 64) (count := 8) qP07_72 pP07_64

private noncomputable def vP07_56 : Nat :=
  sevenBlock! P 4312 5 0 7 56 8 vP07_64

private theorem pP07_56 :
    Dense.pack ((P.drop 56).take 8) 4312 5 0 7 vP07_64 = vP07_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_56 : Dense.pack (P.drop 56) 4312 5 0 7 0 = vP07_56 :=
  Dense.suffix (start := 56) (count := 8) qP07_64 pP07_56

private noncomputable def vP07_48 : Nat :=
  sevenBlock! P 4312 5 0 7 48 8 vP07_56

private theorem pP07_48 :
    Dense.pack ((P.drop 48).take 8) 4312 5 0 7 vP07_56 = vP07_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_48 : Dense.pack (P.drop 48) 4312 5 0 7 0 = vP07_48 :=
  Dense.suffix (start := 48) (count := 8) qP07_56 pP07_48

private noncomputable def vP07_40 : Nat :=
  sevenBlock! P 4312 5 0 7 40 8 vP07_48

private theorem pP07_40 :
    Dense.pack ((P.drop 40).take 8) 4312 5 0 7 vP07_48 = vP07_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_40 : Dense.pack (P.drop 40) 4312 5 0 7 0 = vP07_40 :=
  Dense.suffix (start := 40) (count := 8) qP07_48 pP07_40

private noncomputable def vP07_32 : Nat :=
  sevenBlock! P 4312 5 0 7 32 8 vP07_40

private theorem pP07_32 :
    Dense.pack ((P.drop 32).take 8) 4312 5 0 7 vP07_40 = vP07_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_32 : Dense.pack (P.drop 32) 4312 5 0 7 0 = vP07_32 :=
  Dense.suffix (start := 32) (count := 8) qP07_40 pP07_32

private noncomputable def vP07_24 : Nat :=
  sevenBlock! P 4312 5 0 7 24 8 vP07_32

private theorem pP07_24 :
    Dense.pack ((P.drop 24).take 8) 4312 5 0 7 vP07_32 = vP07_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_24 : Dense.pack (P.drop 24) 4312 5 0 7 0 = vP07_24 :=
  Dense.suffix (start := 24) (count := 8) qP07_32 pP07_24

private noncomputable def vP07_16 : Nat :=
  sevenBlock! P 4312 5 0 7 16 8 vP07_24

private theorem pP07_16 :
    Dense.pack ((P.drop 16).take 8) 4312 5 0 7 vP07_24 = vP07_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_16 : Dense.pack (P.drop 16) 4312 5 0 7 0 = vP07_16 :=
  Dense.suffix (start := 16) (count := 8) qP07_24 pP07_16

private noncomputable def vP07_8 : Nat :=
  sevenBlock! P 4312 5 0 7 8 8 vP07_16

private theorem pP07_8 :
    Dense.pack ((P.drop 8).take 8) 4312 5 0 7 vP07_16 = vP07_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_8 : Dense.pack (P.drop 8) 4312 5 0 7 0 = vP07_8 :=
  Dense.suffix (start := 8) (count := 8) qP07_16 pP07_8

private noncomputable def vP07_0 : Nat :=
  sevenBlock! P 4312 5 0 7 0 8 vP07_8

private theorem pP07_0 : Dense.pack (P.take 8) 4312 5 0 7 vP07_8 = vP07_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_0 : Dense.pack P 4312 5 0 7 0 = vP07_0 :=
  Dense.first (count := 8) qP07_8 pP07_0

private noncomputable def vQ07_168 : Nat :=
  sevenBlock! Q 4312 5 0 7 168 5 0

private theorem qQ07_168 : Dense.pack (Q.drop 168) 4312 5 0 7 0 = vQ07_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ07_160 : Nat :=
  sevenBlock! Q 4312 5 0 7 160 8 vQ07_168

private theorem pQ07_160 :
    Dense.pack ((Q.drop 160).take 8) 4312 5 0 7 vQ07_168 = vQ07_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_160 : Dense.pack (Q.drop 160) 4312 5 0 7 0 = vQ07_160 :=
  Dense.suffix (start := 160) (count := 8) qQ07_168 pQ07_160

private noncomputable def vQ07_152 : Nat :=
  sevenBlock! Q 4312 5 0 7 152 8 vQ07_160

private theorem pQ07_152 :
    Dense.pack ((Q.drop 152).take 8) 4312 5 0 7 vQ07_160 = vQ07_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_152 : Dense.pack (Q.drop 152) 4312 5 0 7 0 = vQ07_152 :=
  Dense.suffix (start := 152) (count := 8) qQ07_160 pQ07_152

private noncomputable def vQ07_144 : Nat :=
  sevenBlock! Q 4312 5 0 7 144 8 vQ07_152

private theorem pQ07_144 :
    Dense.pack ((Q.drop 144).take 8) 4312 5 0 7 vQ07_152 = vQ07_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_144 : Dense.pack (Q.drop 144) 4312 5 0 7 0 = vQ07_144 :=
  Dense.suffix (start := 144) (count := 8) qQ07_152 pQ07_144

private noncomputable def vQ07_136 : Nat :=
  sevenBlock! Q 4312 5 0 7 136 8 vQ07_144

private theorem pQ07_136 :
    Dense.pack ((Q.drop 136).take 8) 4312 5 0 7 vQ07_144 = vQ07_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_136 : Dense.pack (Q.drop 136) 4312 5 0 7 0 = vQ07_136 :=
  Dense.suffix (start := 136) (count := 8) qQ07_144 pQ07_136

private noncomputable def vQ07_128 : Nat :=
  sevenBlock! Q 4312 5 0 7 128 8 vQ07_136

private theorem pQ07_128 :
    Dense.pack ((Q.drop 128).take 8) 4312 5 0 7 vQ07_136 = vQ07_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_128 : Dense.pack (Q.drop 128) 4312 5 0 7 0 = vQ07_128 :=
  Dense.suffix (start := 128) (count := 8) qQ07_136 pQ07_128

private noncomputable def vQ07_120 : Nat :=
  sevenBlock! Q 4312 5 0 7 120 8 vQ07_128

private theorem pQ07_120 :
    Dense.pack ((Q.drop 120).take 8) 4312 5 0 7 vQ07_128 = vQ07_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_120 : Dense.pack (Q.drop 120) 4312 5 0 7 0 = vQ07_120 :=
  Dense.suffix (start := 120) (count := 8) qQ07_128 pQ07_120

private noncomputable def vQ07_112 : Nat :=
  sevenBlock! Q 4312 5 0 7 112 8 vQ07_120

private theorem pQ07_112 :
    Dense.pack ((Q.drop 112).take 8) 4312 5 0 7 vQ07_120 = vQ07_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_112 : Dense.pack (Q.drop 112) 4312 5 0 7 0 = vQ07_112 :=
  Dense.suffix (start := 112) (count := 8) qQ07_120 pQ07_112

private noncomputable def vQ07_104 : Nat :=
  sevenBlock! Q 4312 5 0 7 104 8 vQ07_112

private theorem pQ07_104 :
    Dense.pack ((Q.drop 104).take 8) 4312 5 0 7 vQ07_112 = vQ07_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_104 : Dense.pack (Q.drop 104) 4312 5 0 7 0 = vQ07_104 :=
  Dense.suffix (start := 104) (count := 8) qQ07_112 pQ07_104

private noncomputable def vQ07_96 : Nat :=
  sevenBlock! Q 4312 5 0 7 96 8 vQ07_104

private theorem pQ07_96 :
    Dense.pack ((Q.drop 96).take 8) 4312 5 0 7 vQ07_104 = vQ07_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_96 : Dense.pack (Q.drop 96) 4312 5 0 7 0 = vQ07_96 :=
  Dense.suffix (start := 96) (count := 8) qQ07_104 pQ07_96

private noncomputable def vQ07_88 : Nat :=
  sevenBlock! Q 4312 5 0 7 88 8 vQ07_96

private theorem pQ07_88 :
    Dense.pack ((Q.drop 88).take 8) 4312 5 0 7 vQ07_96 = vQ07_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_88 : Dense.pack (Q.drop 88) 4312 5 0 7 0 = vQ07_88 :=
  Dense.suffix (start := 88) (count := 8) qQ07_96 pQ07_88

private noncomputable def vQ07_80 : Nat :=
  sevenBlock! Q 4312 5 0 7 80 8 vQ07_88

private theorem pQ07_80 :
    Dense.pack ((Q.drop 80).take 8) 4312 5 0 7 vQ07_88 = vQ07_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_80 : Dense.pack (Q.drop 80) 4312 5 0 7 0 = vQ07_80 :=
  Dense.suffix (start := 80) (count := 8) qQ07_88 pQ07_80

private noncomputable def vQ07_72 : Nat :=
  sevenBlock! Q 4312 5 0 7 72 8 vQ07_80

private theorem pQ07_72 :
    Dense.pack ((Q.drop 72).take 8) 4312 5 0 7 vQ07_80 = vQ07_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_72 : Dense.pack (Q.drop 72) 4312 5 0 7 0 = vQ07_72 :=
  Dense.suffix (start := 72) (count := 8) qQ07_80 pQ07_72

private noncomputable def vQ07_64 : Nat :=
  sevenBlock! Q 4312 5 0 7 64 8 vQ07_72

private theorem pQ07_64 :
    Dense.pack ((Q.drop 64).take 8) 4312 5 0 7 vQ07_72 = vQ07_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_64 : Dense.pack (Q.drop 64) 4312 5 0 7 0 = vQ07_64 :=
  Dense.suffix (start := 64) (count := 8) qQ07_72 pQ07_64

private noncomputable def vQ07_56 : Nat :=
  sevenBlock! Q 4312 5 0 7 56 8 vQ07_64

private theorem pQ07_56 :
    Dense.pack ((Q.drop 56).take 8) 4312 5 0 7 vQ07_64 = vQ07_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_56 : Dense.pack (Q.drop 56) 4312 5 0 7 0 = vQ07_56 :=
  Dense.suffix (start := 56) (count := 8) qQ07_64 pQ07_56

private noncomputable def vQ07_48 : Nat :=
  sevenBlock! Q 4312 5 0 7 48 8 vQ07_56

private theorem pQ07_48 :
    Dense.pack ((Q.drop 48).take 8) 4312 5 0 7 vQ07_56 = vQ07_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_48 : Dense.pack (Q.drop 48) 4312 5 0 7 0 = vQ07_48 :=
  Dense.suffix (start := 48) (count := 8) qQ07_56 pQ07_48

private noncomputable def vQ07_40 : Nat :=
  sevenBlock! Q 4312 5 0 7 40 8 vQ07_48

private theorem pQ07_40 :
    Dense.pack ((Q.drop 40).take 8) 4312 5 0 7 vQ07_48 = vQ07_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_40 : Dense.pack (Q.drop 40) 4312 5 0 7 0 = vQ07_40 :=
  Dense.suffix (start := 40) (count := 8) qQ07_48 pQ07_40

private noncomputable def vQ07_32 : Nat :=
  sevenBlock! Q 4312 5 0 7 32 8 vQ07_40

private theorem pQ07_32 :
    Dense.pack ((Q.drop 32).take 8) 4312 5 0 7 vQ07_40 = vQ07_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_32 : Dense.pack (Q.drop 32) 4312 5 0 7 0 = vQ07_32 :=
  Dense.suffix (start := 32) (count := 8) qQ07_40 pQ07_32

private noncomputable def vQ07_24 : Nat :=
  sevenBlock! Q 4312 5 0 7 24 8 vQ07_32

private theorem pQ07_24 :
    Dense.pack ((Q.drop 24).take 8) 4312 5 0 7 vQ07_32 = vQ07_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_24 : Dense.pack (Q.drop 24) 4312 5 0 7 0 = vQ07_24 :=
  Dense.suffix (start := 24) (count := 8) qQ07_32 pQ07_24

private noncomputable def vQ07_16 : Nat :=
  sevenBlock! Q 4312 5 0 7 16 8 vQ07_24

private theorem pQ07_16 :
    Dense.pack ((Q.drop 16).take 8) 4312 5 0 7 vQ07_24 = vQ07_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_16 : Dense.pack (Q.drop 16) 4312 5 0 7 0 = vQ07_16 :=
  Dense.suffix (start := 16) (count := 8) qQ07_24 pQ07_16

private noncomputable def vQ07_8 : Nat :=
  sevenBlock! Q 4312 5 0 7 8 8 vQ07_16

private theorem pQ07_8 :
    Dense.pack ((Q.drop 8).take 8) 4312 5 0 7 vQ07_16 = vQ07_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_8 : Dense.pack (Q.drop 8) 4312 5 0 7 0 = vQ07_8 :=
  Dense.suffix (start := 8) (count := 8) qQ07_16 pQ07_8

private theorem pQ07_0 : Dense.pack (Q.take 8) 4312 5 0 7 vQ07_8 = vP07_0 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_0 : Dense.pack Q 4312 5 0 7 0 = vP07_0 :=
  Dense.first (count := 8) qQ07_8 pQ07_0

theorem joinedB07 : Dense.widePack P 4312 5 0 7 0 = Dense.widePack Q 4312 5 0 7 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq]
  exact qP07_0.trans qQ07_0.symm

end Erdos699.Peaks.Eight.P3150Case172
