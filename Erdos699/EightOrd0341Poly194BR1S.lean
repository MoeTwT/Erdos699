module

public import Erdos699.EightOrd0341Poly194BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 1 for the smaller multiplicities of form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP10_192 : Nat :=
  sevenBlock! P 10765 33 1 0 192 3 0

private theorem qP10_192 : Dense.pack (P.drop 192) 10765 33 1 0 0 = vP10_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP10_184 : Nat :=
  sevenBlock! P 10765 33 1 0 184 8 vP10_192

private theorem pP10_184 :
    Dense.pack ((P.drop 184).take 8) 10765 33 1 0 vP10_192 = vP10_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_184 : Dense.pack (P.drop 184) 10765 33 1 0 0 = vP10_184 :=
  Dense.suffix (start := 184) (count := 8) qP10_192 pP10_184

private noncomputable def vP10_176 : Nat :=
  sevenBlock! P 10765 33 1 0 176 8 vP10_184

private theorem pP10_176 :
    Dense.pack ((P.drop 176).take 8) 10765 33 1 0 vP10_184 = vP10_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_176 : Dense.pack (P.drop 176) 10765 33 1 0 0 = vP10_176 :=
  Dense.suffix (start := 176) (count := 8) qP10_184 pP10_176

private noncomputable def vP10_168 : Nat :=
  sevenBlock! P 10765 33 1 0 168 8 vP10_176

private theorem pP10_168 :
    Dense.pack ((P.drop 168).take 8) 10765 33 1 0 vP10_176 = vP10_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_168 : Dense.pack (P.drop 168) 10765 33 1 0 0 = vP10_168 :=
  Dense.suffix (start := 168) (count := 8) qP10_176 pP10_168

private noncomputable def vP10_160 : Nat :=
  sevenBlock! P 10765 33 1 0 160 8 vP10_168

private theorem pP10_160 :
    Dense.pack ((P.drop 160).take 8) 10765 33 1 0 vP10_168 = vP10_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_160 : Dense.pack (P.drop 160) 10765 33 1 0 0 = vP10_160 :=
  Dense.suffix (start := 160) (count := 8) qP10_168 pP10_160

private noncomputable def vP10_152 : Nat :=
  sevenBlock! P 10765 33 1 0 152 8 vP10_160

private theorem pP10_152 :
    Dense.pack ((P.drop 152).take 8) 10765 33 1 0 vP10_160 = vP10_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_152 : Dense.pack (P.drop 152) 10765 33 1 0 0 = vP10_152 :=
  Dense.suffix (start := 152) (count := 8) qP10_160 pP10_152

private noncomputable def vP10_144 : Nat :=
  sevenBlock! P 10765 33 1 0 144 8 vP10_152

private theorem pP10_144 :
    Dense.pack ((P.drop 144).take 8) 10765 33 1 0 vP10_152 = vP10_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_144 : Dense.pack (P.drop 144) 10765 33 1 0 0 = vP10_144 :=
  Dense.suffix (start := 144) (count := 8) qP10_152 pP10_144

private noncomputable def vP10_136 : Nat :=
  sevenBlock! P 10765 33 1 0 136 8 vP10_144

private theorem pP10_136 :
    Dense.pack ((P.drop 136).take 8) 10765 33 1 0 vP10_144 = vP10_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_136 : Dense.pack (P.drop 136) 10765 33 1 0 0 = vP10_136 :=
  Dense.suffix (start := 136) (count := 8) qP10_144 pP10_136

private noncomputable def vP10_128 : Nat :=
  sevenBlock! P 10765 33 1 0 128 8 vP10_136

private theorem pP10_128 :
    Dense.pack ((P.drop 128).take 8) 10765 33 1 0 vP10_136 = vP10_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_128 : Dense.pack (P.drop 128) 10765 33 1 0 0 = vP10_128 :=
  Dense.suffix (start := 128) (count := 8) qP10_136 pP10_128

private noncomputable def vP10_120 : Nat :=
  sevenBlock! P 10765 33 1 0 120 8 vP10_128

private theorem pP10_120 :
    Dense.pack ((P.drop 120).take 8) 10765 33 1 0 vP10_128 = vP10_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_120 : Dense.pack (P.drop 120) 10765 33 1 0 0 = vP10_120 :=
  Dense.suffix (start := 120) (count := 8) qP10_128 pP10_120

private noncomputable def vP10_112 : Nat :=
  sevenBlock! P 10765 33 1 0 112 8 vP10_120

private theorem pP10_112 :
    Dense.pack ((P.drop 112).take 8) 10765 33 1 0 vP10_120 = vP10_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_112 : Dense.pack (P.drop 112) 10765 33 1 0 0 = vP10_112 :=
  Dense.suffix (start := 112) (count := 8) qP10_120 pP10_112

private noncomputable def vP10_104 : Nat :=
  sevenBlock! P 10765 33 1 0 104 8 vP10_112

private theorem pP10_104 :
    Dense.pack ((P.drop 104).take 8) 10765 33 1 0 vP10_112 = vP10_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_104 : Dense.pack (P.drop 104) 10765 33 1 0 0 = vP10_104 :=
  Dense.suffix (start := 104) (count := 8) qP10_112 pP10_104

private noncomputable def vP10_96 : Nat :=
  sevenBlock! P 10765 33 1 0 96 8 vP10_104

private theorem pP10_96 :
    Dense.pack ((P.drop 96).take 8) 10765 33 1 0 vP10_104 = vP10_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_96 : Dense.pack (P.drop 96) 10765 33 1 0 0 = vP10_96 :=
  Dense.suffix (start := 96) (count := 8) qP10_104 pP10_96

private noncomputable def vP10_88 : Nat :=
  sevenBlock! P 10765 33 1 0 88 8 vP10_96

private theorem pP10_88 :
    Dense.pack ((P.drop 88).take 8) 10765 33 1 0 vP10_96 = vP10_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_88 : Dense.pack (P.drop 88) 10765 33 1 0 0 = vP10_88 :=
  Dense.suffix (start := 88) (count := 8) qP10_96 pP10_88

private noncomputable def vP10_80 : Nat :=
  sevenBlock! P 10765 33 1 0 80 8 vP10_88

private theorem pP10_80 :
    Dense.pack ((P.drop 80).take 8) 10765 33 1 0 vP10_88 = vP10_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_80 : Dense.pack (P.drop 80) 10765 33 1 0 0 = vP10_80 :=
  Dense.suffix (start := 80) (count := 8) qP10_88 pP10_80

private noncomputable def vP10_72 : Nat :=
  sevenBlock! P 10765 33 1 0 72 8 vP10_80

private theorem pP10_72 :
    Dense.pack ((P.drop 72).take 8) 10765 33 1 0 vP10_80 = vP10_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_72 : Dense.pack (P.drop 72) 10765 33 1 0 0 = vP10_72 :=
  Dense.suffix (start := 72) (count := 8) qP10_80 pP10_72

private noncomputable def vP10_64 : Nat :=
  sevenBlock! P 10765 33 1 0 64 8 vP10_72

private theorem pP10_64 :
    Dense.pack ((P.drop 64).take 8) 10765 33 1 0 vP10_72 = vP10_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_64 : Dense.pack (P.drop 64) 10765 33 1 0 0 = vP10_64 :=
  Dense.suffix (start := 64) (count := 8) qP10_72 pP10_64

private noncomputable def vP10_56 : Nat :=
  sevenBlock! P 10765 33 1 0 56 8 vP10_64

private theorem pP10_56 :
    Dense.pack ((P.drop 56).take 8) 10765 33 1 0 vP10_64 = vP10_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_56 : Dense.pack (P.drop 56) 10765 33 1 0 0 = vP10_56 :=
  Dense.suffix (start := 56) (count := 8) qP10_64 pP10_56

private noncomputable def vP10_48 : Nat :=
  sevenBlock! P 10765 33 1 0 48 8 vP10_56

private theorem pP10_48 :
    Dense.pack ((P.drop 48).take 8) 10765 33 1 0 vP10_56 = vP10_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_48 : Dense.pack (P.drop 48) 10765 33 1 0 0 = vP10_48 :=
  Dense.suffix (start := 48) (count := 8) qP10_56 pP10_48

private noncomputable def vP10_40 : Nat :=
  sevenBlock! P 10765 33 1 0 40 8 vP10_48

private theorem pP10_40 :
    Dense.pack ((P.drop 40).take 8) 10765 33 1 0 vP10_48 = vP10_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_40 : Dense.pack (P.drop 40) 10765 33 1 0 0 = vP10_40 :=
  Dense.suffix (start := 40) (count := 8) qP10_48 pP10_40

private noncomputable def vP10_32 : Nat :=
  sevenBlock! P 10765 33 1 0 32 8 vP10_40

private theorem pP10_32 :
    Dense.pack ((P.drop 32).take 8) 10765 33 1 0 vP10_40 = vP10_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_32 : Dense.pack (P.drop 32) 10765 33 1 0 0 = vP10_32 :=
  Dense.suffix (start := 32) (count := 8) qP10_40 pP10_32

private noncomputable def vP10_24 : Nat :=
  sevenBlock! P 10765 33 1 0 24 8 vP10_32

private theorem pP10_24 :
    Dense.pack ((P.drop 24).take 8) 10765 33 1 0 vP10_32 = vP10_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_24 : Dense.pack (P.drop 24) 10765 33 1 0 0 = vP10_24 :=
  Dense.suffix (start := 24) (count := 8) qP10_32 pP10_24

private noncomputable def vP10_16 : Nat :=
  sevenBlock! P 10765 33 1 0 16 8 vP10_24

private theorem pP10_16 :
    Dense.pack ((P.drop 16).take 8) 10765 33 1 0 vP10_24 = vP10_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_16 : Dense.pack (P.drop 16) 10765 33 1 0 0 = vP10_16 :=
  Dense.suffix (start := 16) (count := 8) qP10_24 pP10_16

private noncomputable def vP10_8 : Nat :=
  sevenBlock! P 10765 33 1 0 8 8 vP10_16

private theorem pP10_8 :
    Dense.pack ((P.drop 8).take 8) 10765 33 1 0 vP10_16 = vP10_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_8 : Dense.pack (P.drop 8) 10765 33 1 0 0 = vP10_8 :=
  Dense.suffix (start := 8) (count := 8) qP10_16 pP10_8

private noncomputable def result10 : Nat :=
  sevenBlock! P 10765 33 1 0 0 8 vP10_8

private theorem pP10_0 :
    Dense.pack (P.take 8) 10765 33 1 0 vP10_8 = result10 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP10_0 : Dense.pack P 10765 33 1 0 0 = result10 :=
  Dense.first (count := 8) qP10_8 pP10_0

private noncomputable def vQ10_192 : Nat :=
  sevenBlock! Q 10765 33 1 0 192 3 0

private theorem qQ10_192 : Dense.pack (Q.drop 192) 10765 33 1 0 0 = vQ10_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ10_184 : Nat :=
  sevenBlock! Q 10765 33 1 0 184 8 vQ10_192

private theorem pQ10_184 :
    Dense.pack ((Q.drop 184).take 8) 10765 33 1 0 vQ10_192 = vQ10_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_184 : Dense.pack (Q.drop 184) 10765 33 1 0 0 = vQ10_184 :=
  Dense.suffix (start := 184) (count := 8) qQ10_192 pQ10_184

private noncomputable def vQ10_176 : Nat :=
  sevenBlock! Q 10765 33 1 0 176 8 vQ10_184

private theorem pQ10_176 :
    Dense.pack ((Q.drop 176).take 8) 10765 33 1 0 vQ10_184 = vQ10_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_176 : Dense.pack (Q.drop 176) 10765 33 1 0 0 = vQ10_176 :=
  Dense.suffix (start := 176) (count := 8) qQ10_184 pQ10_176

private noncomputable def vQ10_168 : Nat :=
  sevenBlock! Q 10765 33 1 0 168 8 vQ10_176

private theorem pQ10_168 :
    Dense.pack ((Q.drop 168).take 8) 10765 33 1 0 vQ10_176 = vQ10_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_168 : Dense.pack (Q.drop 168) 10765 33 1 0 0 = vQ10_168 :=
  Dense.suffix (start := 168) (count := 8) qQ10_176 pQ10_168

private noncomputable def vQ10_160 : Nat :=
  sevenBlock! Q 10765 33 1 0 160 8 vQ10_168

private theorem pQ10_160 :
    Dense.pack ((Q.drop 160).take 8) 10765 33 1 0 vQ10_168 = vQ10_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_160 : Dense.pack (Q.drop 160) 10765 33 1 0 0 = vQ10_160 :=
  Dense.suffix (start := 160) (count := 8) qQ10_168 pQ10_160

private noncomputable def vQ10_152 : Nat :=
  sevenBlock! Q 10765 33 1 0 152 8 vQ10_160

private theorem pQ10_152 :
    Dense.pack ((Q.drop 152).take 8) 10765 33 1 0 vQ10_160 = vQ10_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_152 : Dense.pack (Q.drop 152) 10765 33 1 0 0 = vQ10_152 :=
  Dense.suffix (start := 152) (count := 8) qQ10_160 pQ10_152

private noncomputable def vQ10_144 : Nat :=
  sevenBlock! Q 10765 33 1 0 144 8 vQ10_152

private theorem pQ10_144 :
    Dense.pack ((Q.drop 144).take 8) 10765 33 1 0 vQ10_152 = vQ10_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_144 : Dense.pack (Q.drop 144) 10765 33 1 0 0 = vQ10_144 :=
  Dense.suffix (start := 144) (count := 8) qQ10_152 pQ10_144

private noncomputable def vQ10_136 : Nat :=
  sevenBlock! Q 10765 33 1 0 136 8 vQ10_144

private theorem pQ10_136 :
    Dense.pack ((Q.drop 136).take 8) 10765 33 1 0 vQ10_144 = vQ10_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_136 : Dense.pack (Q.drop 136) 10765 33 1 0 0 = vQ10_136 :=
  Dense.suffix (start := 136) (count := 8) qQ10_144 pQ10_136

private noncomputable def vQ10_128 : Nat :=
  sevenBlock! Q 10765 33 1 0 128 8 vQ10_136

private theorem pQ10_128 :
    Dense.pack ((Q.drop 128).take 8) 10765 33 1 0 vQ10_136 = vQ10_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_128 : Dense.pack (Q.drop 128) 10765 33 1 0 0 = vQ10_128 :=
  Dense.suffix (start := 128) (count := 8) qQ10_136 pQ10_128

private noncomputable def vQ10_120 : Nat :=
  sevenBlock! Q 10765 33 1 0 120 8 vQ10_128

private theorem pQ10_120 :
    Dense.pack ((Q.drop 120).take 8) 10765 33 1 0 vQ10_128 = vQ10_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_120 : Dense.pack (Q.drop 120) 10765 33 1 0 0 = vQ10_120 :=
  Dense.suffix (start := 120) (count := 8) qQ10_128 pQ10_120

private noncomputable def vQ10_112 : Nat :=
  sevenBlock! Q 10765 33 1 0 112 8 vQ10_120

private theorem pQ10_112 :
    Dense.pack ((Q.drop 112).take 8) 10765 33 1 0 vQ10_120 = vQ10_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_112 : Dense.pack (Q.drop 112) 10765 33 1 0 0 = vQ10_112 :=
  Dense.suffix (start := 112) (count := 8) qQ10_120 pQ10_112

private noncomputable def vQ10_104 : Nat :=
  sevenBlock! Q 10765 33 1 0 104 8 vQ10_112

private theorem pQ10_104 :
    Dense.pack ((Q.drop 104).take 8) 10765 33 1 0 vQ10_112 = vQ10_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_104 : Dense.pack (Q.drop 104) 10765 33 1 0 0 = vQ10_104 :=
  Dense.suffix (start := 104) (count := 8) qQ10_112 pQ10_104

private noncomputable def vQ10_96 : Nat :=
  sevenBlock! Q 10765 33 1 0 96 8 vQ10_104

private theorem pQ10_96 :
    Dense.pack ((Q.drop 96).take 8) 10765 33 1 0 vQ10_104 = vQ10_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_96 : Dense.pack (Q.drop 96) 10765 33 1 0 0 = vQ10_96 :=
  Dense.suffix (start := 96) (count := 8) qQ10_104 pQ10_96

private noncomputable def vQ10_88 : Nat :=
  sevenBlock! Q 10765 33 1 0 88 8 vQ10_96

private theorem pQ10_88 :
    Dense.pack ((Q.drop 88).take 8) 10765 33 1 0 vQ10_96 = vQ10_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_88 : Dense.pack (Q.drop 88) 10765 33 1 0 0 = vQ10_88 :=
  Dense.suffix (start := 88) (count := 8) qQ10_96 pQ10_88

private noncomputable def vQ10_80 : Nat :=
  sevenBlock! Q 10765 33 1 0 80 8 vQ10_88

private theorem pQ10_80 :
    Dense.pack ((Q.drop 80).take 8) 10765 33 1 0 vQ10_88 = vQ10_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_80 : Dense.pack (Q.drop 80) 10765 33 1 0 0 = vQ10_80 :=
  Dense.suffix (start := 80) (count := 8) qQ10_88 pQ10_80

private noncomputable def vQ10_72 : Nat :=
  sevenBlock! Q 10765 33 1 0 72 8 vQ10_80

private theorem pQ10_72 :
    Dense.pack ((Q.drop 72).take 8) 10765 33 1 0 vQ10_80 = vQ10_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_72 : Dense.pack (Q.drop 72) 10765 33 1 0 0 = vQ10_72 :=
  Dense.suffix (start := 72) (count := 8) qQ10_80 pQ10_72

private noncomputable def vQ10_64 : Nat :=
  sevenBlock! Q 10765 33 1 0 64 8 vQ10_72

private theorem pQ10_64 :
    Dense.pack ((Q.drop 64).take 8) 10765 33 1 0 vQ10_72 = vQ10_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_64 : Dense.pack (Q.drop 64) 10765 33 1 0 0 = vQ10_64 :=
  Dense.suffix (start := 64) (count := 8) qQ10_72 pQ10_64

private noncomputable def vQ10_56 : Nat :=
  sevenBlock! Q 10765 33 1 0 56 8 vQ10_64

private theorem pQ10_56 :
    Dense.pack ((Q.drop 56).take 8) 10765 33 1 0 vQ10_64 = vQ10_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_56 : Dense.pack (Q.drop 56) 10765 33 1 0 0 = vQ10_56 :=
  Dense.suffix (start := 56) (count := 8) qQ10_64 pQ10_56

private noncomputable def vQ10_48 : Nat :=
  sevenBlock! Q 10765 33 1 0 48 8 vQ10_56

private theorem pQ10_48 :
    Dense.pack ((Q.drop 48).take 8) 10765 33 1 0 vQ10_56 = vQ10_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_48 : Dense.pack (Q.drop 48) 10765 33 1 0 0 = vQ10_48 :=
  Dense.suffix (start := 48) (count := 8) qQ10_56 pQ10_48

private noncomputable def vQ10_40 : Nat :=
  sevenBlock! Q 10765 33 1 0 40 8 vQ10_48

private theorem pQ10_40 :
    Dense.pack ((Q.drop 40).take 8) 10765 33 1 0 vQ10_48 = vQ10_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_40 : Dense.pack (Q.drop 40) 10765 33 1 0 0 = vQ10_40 :=
  Dense.suffix (start := 40) (count := 8) qQ10_48 pQ10_40

private noncomputable def vQ10_32 : Nat :=
  sevenBlock! Q 10765 33 1 0 32 8 vQ10_40

private theorem pQ10_32 :
    Dense.pack ((Q.drop 32).take 8) 10765 33 1 0 vQ10_40 = vQ10_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_32 : Dense.pack (Q.drop 32) 10765 33 1 0 0 = vQ10_32 :=
  Dense.suffix (start := 32) (count := 8) qQ10_40 pQ10_32

private noncomputable def vQ10_24 : Nat :=
  sevenBlock! Q 10765 33 1 0 24 8 vQ10_32

private theorem pQ10_24 :
    Dense.pack ((Q.drop 24).take 8) 10765 33 1 0 vQ10_32 = vQ10_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_24 : Dense.pack (Q.drop 24) 10765 33 1 0 0 = vQ10_24 :=
  Dense.suffix (start := 24) (count := 8) qQ10_32 pQ10_24

private noncomputable def vQ10_16 : Nat :=
  sevenBlock! Q 10765 33 1 0 16 8 vQ10_24

private theorem pQ10_16 :
    Dense.pack ((Q.drop 16).take 8) 10765 33 1 0 vQ10_24 = vQ10_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_16 : Dense.pack (Q.drop 16) 10765 33 1 0 0 = vQ10_16 :=
  Dense.suffix (start := 16) (count := 8) qQ10_24 pQ10_16

private noncomputable def vQ10_8 : Nat :=
  sevenBlock! Q 10765 33 1 0 8 8 vQ10_16

private theorem pQ10_8 :
    Dense.pack ((Q.drop 8).take 8) 10765 33 1 0 vQ10_16 = vQ10_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_8 : Dense.pack (Q.drop 8) 10765 33 1 0 0 = vQ10_8 :=
  Dense.suffix (start := 8) (count := 8) qQ10_16 pQ10_8

private theorem pQ10_0 :
    Dense.pack (Q.take 8) 10765 33 1 0 vQ10_8 = result10 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ10_0 : Dense.pack Q 10765 33 1 0 0 = result10 :=
  Dense.first (count := 8) qQ10_8 pQ10_0

theorem lightB10 : Dense.widePack P 10765 33 1 0 0 = Dense.widePack Q 10765 33 1 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP10_0,qQ10_0]

private noncomputable def vP12_192 : Nat :=
  sevenBlock! P 10765 11 1 2 192 3 0

private theorem qP12_192 : Dense.pack (P.drop 192) 10765 11 1 2 0 = vP12_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP12_180 : Nat :=
  sevenBlock! P 10765 11 1 2 180 12 vP12_192

private theorem pP12_180 :
    Dense.pack ((P.drop 180).take 12) 10765 11 1 2 vP12_192 = vP12_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_180 : Dense.pack (P.drop 180) 10765 11 1 2 0 = vP12_180 :=
  Dense.suffix (start := 180) (count := 12) qP12_192 pP12_180

private noncomputable def vP12_168 : Nat :=
  sevenBlock! P 10765 11 1 2 168 12 vP12_180

private theorem pP12_168 :
    Dense.pack ((P.drop 168).take 12) 10765 11 1 2 vP12_180 = vP12_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_168 : Dense.pack (P.drop 168) 10765 11 1 2 0 = vP12_168 :=
  Dense.suffix (start := 168) (count := 12) qP12_180 pP12_168

private noncomputable def vP12_156 : Nat :=
  sevenBlock! P 10765 11 1 2 156 12 vP12_168

private theorem pP12_156 :
    Dense.pack ((P.drop 156).take 12) 10765 11 1 2 vP12_168 = vP12_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_156 : Dense.pack (P.drop 156) 10765 11 1 2 0 = vP12_156 :=
  Dense.suffix (start := 156) (count := 12) qP12_168 pP12_156

private noncomputable def vP12_144 : Nat :=
  sevenBlock! P 10765 11 1 2 144 12 vP12_156

private theorem pP12_144 :
    Dense.pack ((P.drop 144).take 12) 10765 11 1 2 vP12_156 = vP12_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_144 : Dense.pack (P.drop 144) 10765 11 1 2 0 = vP12_144 :=
  Dense.suffix (start := 144) (count := 12) qP12_156 pP12_144

private noncomputable def vP12_132 : Nat :=
  sevenBlock! P 10765 11 1 2 132 12 vP12_144

private theorem pP12_132 :
    Dense.pack ((P.drop 132).take 12) 10765 11 1 2 vP12_144 = vP12_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_132 : Dense.pack (P.drop 132) 10765 11 1 2 0 = vP12_132 :=
  Dense.suffix (start := 132) (count := 12) qP12_144 pP12_132

private noncomputable def vP12_120 : Nat :=
  sevenBlock! P 10765 11 1 2 120 12 vP12_132

private theorem pP12_120 :
    Dense.pack ((P.drop 120).take 12) 10765 11 1 2 vP12_132 = vP12_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_120 : Dense.pack (P.drop 120) 10765 11 1 2 0 = vP12_120 :=
  Dense.suffix (start := 120) (count := 12) qP12_132 pP12_120

private noncomputable def vP12_108 : Nat :=
  sevenBlock! P 10765 11 1 2 108 12 vP12_120

private theorem pP12_108 :
    Dense.pack ((P.drop 108).take 12) 10765 11 1 2 vP12_120 = vP12_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_108 : Dense.pack (P.drop 108) 10765 11 1 2 0 = vP12_108 :=
  Dense.suffix (start := 108) (count := 12) qP12_120 pP12_108

private noncomputable def vP12_96 : Nat :=
  sevenBlock! P 10765 11 1 2 96 12 vP12_108

private theorem pP12_96 :
    Dense.pack ((P.drop 96).take 12) 10765 11 1 2 vP12_108 = vP12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_96 : Dense.pack (P.drop 96) 10765 11 1 2 0 = vP12_96 :=
  Dense.suffix (start := 96) (count := 12) qP12_108 pP12_96

private noncomputable def vP12_84 : Nat :=
  sevenBlock! P 10765 11 1 2 84 12 vP12_96

private theorem pP12_84 :
    Dense.pack ((P.drop 84).take 12) 10765 11 1 2 vP12_96 = vP12_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_84 : Dense.pack (P.drop 84) 10765 11 1 2 0 = vP12_84 :=
  Dense.suffix (start := 84) (count := 12) qP12_96 pP12_84

private noncomputable def vP12_72 : Nat :=
  sevenBlock! P 10765 11 1 2 72 12 vP12_84

private theorem pP12_72 :
    Dense.pack ((P.drop 72).take 12) 10765 11 1 2 vP12_84 = vP12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_72 : Dense.pack (P.drop 72) 10765 11 1 2 0 = vP12_72 :=
  Dense.suffix (start := 72) (count := 12) qP12_84 pP12_72

private noncomputable def vP12_60 : Nat :=
  sevenBlock! P 10765 11 1 2 60 12 vP12_72

private theorem pP12_60 :
    Dense.pack ((P.drop 60).take 12) 10765 11 1 2 vP12_72 = vP12_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_60 : Dense.pack (P.drop 60) 10765 11 1 2 0 = vP12_60 :=
  Dense.suffix (start := 60) (count := 12) qP12_72 pP12_60

private noncomputable def vP12_48 : Nat :=
  sevenBlock! P 10765 11 1 2 48 12 vP12_60

private theorem pP12_48 :
    Dense.pack ((P.drop 48).take 12) 10765 11 1 2 vP12_60 = vP12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_48 : Dense.pack (P.drop 48) 10765 11 1 2 0 = vP12_48 :=
  Dense.suffix (start := 48) (count := 12) qP12_60 pP12_48

private noncomputable def vP12_36 : Nat :=
  sevenBlock! P 10765 11 1 2 36 12 vP12_48

private theorem pP12_36 :
    Dense.pack ((P.drop 36).take 12) 10765 11 1 2 vP12_48 = vP12_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_36 : Dense.pack (P.drop 36) 10765 11 1 2 0 = vP12_36 :=
  Dense.suffix (start := 36) (count := 12) qP12_48 pP12_36

private noncomputable def vP12_24 : Nat :=
  sevenBlock! P 10765 11 1 2 24 12 vP12_36

private theorem pP12_24 :
    Dense.pack ((P.drop 24).take 12) 10765 11 1 2 vP12_36 = vP12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_24 : Dense.pack (P.drop 24) 10765 11 1 2 0 = vP12_24 :=
  Dense.suffix (start := 24) (count := 12) qP12_36 pP12_24

private noncomputable def vP12_12 : Nat :=
  sevenBlock! P 10765 11 1 2 12 12 vP12_24

private theorem pP12_12 :
    Dense.pack ((P.drop 12).take 12) 10765 11 1 2 vP12_24 = vP12_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_12 : Dense.pack (P.drop 12) 10765 11 1 2 0 = vP12_12 :=
  Dense.suffix (start := 12) (count := 12) qP12_24 pP12_12

private noncomputable def result12 : Nat :=
  sevenBlock! P 10765 11 1 2 0 12 vP12_12

private theorem pP12_0 :
    Dense.pack (P.take 12) 10765 11 1 2 vP12_12 = result12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP12_0 : Dense.pack P 10765 11 1 2 0 = result12 :=
  Dense.first (count := 12) qP12_12 pP12_0

private noncomputable def vQ12_192 : Nat :=
  sevenBlock! Q 10765 11 1 2 192 3 0

private theorem qQ12_192 : Dense.pack (Q.drop 192) 10765 11 1 2 0 = vQ12_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ12_180 : Nat :=
  sevenBlock! Q 10765 11 1 2 180 12 vQ12_192

private theorem pQ12_180 :
    Dense.pack ((Q.drop 180).take 12) 10765 11 1 2 vQ12_192 = vQ12_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_180 : Dense.pack (Q.drop 180) 10765 11 1 2 0 = vQ12_180 :=
  Dense.suffix (start := 180) (count := 12) qQ12_192 pQ12_180

private noncomputable def vQ12_168 : Nat :=
  sevenBlock! Q 10765 11 1 2 168 12 vQ12_180

private theorem pQ12_168 :
    Dense.pack ((Q.drop 168).take 12) 10765 11 1 2 vQ12_180 = vQ12_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_168 : Dense.pack (Q.drop 168) 10765 11 1 2 0 = vQ12_168 :=
  Dense.suffix (start := 168) (count := 12) qQ12_180 pQ12_168

private noncomputable def vQ12_156 : Nat :=
  sevenBlock! Q 10765 11 1 2 156 12 vQ12_168

private theorem pQ12_156 :
    Dense.pack ((Q.drop 156).take 12) 10765 11 1 2 vQ12_168 = vQ12_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_156 : Dense.pack (Q.drop 156) 10765 11 1 2 0 = vQ12_156 :=
  Dense.suffix (start := 156) (count := 12) qQ12_168 pQ12_156

private noncomputable def vQ12_144 : Nat :=
  sevenBlock! Q 10765 11 1 2 144 12 vQ12_156

private theorem pQ12_144 :
    Dense.pack ((Q.drop 144).take 12) 10765 11 1 2 vQ12_156 = vQ12_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_144 : Dense.pack (Q.drop 144) 10765 11 1 2 0 = vQ12_144 :=
  Dense.suffix (start := 144) (count := 12) qQ12_156 pQ12_144

private noncomputable def vQ12_132 : Nat :=
  sevenBlock! Q 10765 11 1 2 132 12 vQ12_144

private theorem pQ12_132 :
    Dense.pack ((Q.drop 132).take 12) 10765 11 1 2 vQ12_144 = vQ12_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_132 : Dense.pack (Q.drop 132) 10765 11 1 2 0 = vQ12_132 :=
  Dense.suffix (start := 132) (count := 12) qQ12_144 pQ12_132

private noncomputable def vQ12_120 : Nat :=
  sevenBlock! Q 10765 11 1 2 120 12 vQ12_132

private theorem pQ12_120 :
    Dense.pack ((Q.drop 120).take 12) 10765 11 1 2 vQ12_132 = vQ12_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_120 : Dense.pack (Q.drop 120) 10765 11 1 2 0 = vQ12_120 :=
  Dense.suffix (start := 120) (count := 12) qQ12_132 pQ12_120

private noncomputable def vQ12_108 : Nat :=
  sevenBlock! Q 10765 11 1 2 108 12 vQ12_120

private theorem pQ12_108 :
    Dense.pack ((Q.drop 108).take 12) 10765 11 1 2 vQ12_120 = vQ12_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_108 : Dense.pack (Q.drop 108) 10765 11 1 2 0 = vQ12_108 :=
  Dense.suffix (start := 108) (count := 12) qQ12_120 pQ12_108

private noncomputable def vQ12_96 : Nat :=
  sevenBlock! Q 10765 11 1 2 96 12 vQ12_108

private theorem pQ12_96 :
    Dense.pack ((Q.drop 96).take 12) 10765 11 1 2 vQ12_108 = vQ12_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_96 : Dense.pack (Q.drop 96) 10765 11 1 2 0 = vQ12_96 :=
  Dense.suffix (start := 96) (count := 12) qQ12_108 pQ12_96

private noncomputable def vQ12_84 : Nat :=
  sevenBlock! Q 10765 11 1 2 84 12 vQ12_96

private theorem pQ12_84 :
    Dense.pack ((Q.drop 84).take 12) 10765 11 1 2 vQ12_96 = vQ12_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_84 : Dense.pack (Q.drop 84) 10765 11 1 2 0 = vQ12_84 :=
  Dense.suffix (start := 84) (count := 12) qQ12_96 pQ12_84

private noncomputable def vQ12_72 : Nat :=
  sevenBlock! Q 10765 11 1 2 72 12 vQ12_84

private theorem pQ12_72 :
    Dense.pack ((Q.drop 72).take 12) 10765 11 1 2 vQ12_84 = vQ12_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_72 : Dense.pack (Q.drop 72) 10765 11 1 2 0 = vQ12_72 :=
  Dense.suffix (start := 72) (count := 12) qQ12_84 pQ12_72

private noncomputable def vQ12_60 : Nat :=
  sevenBlock! Q 10765 11 1 2 60 12 vQ12_72

private theorem pQ12_60 :
    Dense.pack ((Q.drop 60).take 12) 10765 11 1 2 vQ12_72 = vQ12_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_60 : Dense.pack (Q.drop 60) 10765 11 1 2 0 = vQ12_60 :=
  Dense.suffix (start := 60) (count := 12) qQ12_72 pQ12_60

private noncomputable def vQ12_48 : Nat :=
  sevenBlock! Q 10765 11 1 2 48 12 vQ12_60

private theorem pQ12_48 :
    Dense.pack ((Q.drop 48).take 12) 10765 11 1 2 vQ12_60 = vQ12_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_48 : Dense.pack (Q.drop 48) 10765 11 1 2 0 = vQ12_48 :=
  Dense.suffix (start := 48) (count := 12) qQ12_60 pQ12_48

private noncomputable def vQ12_36 : Nat :=
  sevenBlock! Q 10765 11 1 2 36 12 vQ12_48

private theorem pQ12_36 :
    Dense.pack ((Q.drop 36).take 12) 10765 11 1 2 vQ12_48 = vQ12_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_36 : Dense.pack (Q.drop 36) 10765 11 1 2 0 = vQ12_36 :=
  Dense.suffix (start := 36) (count := 12) qQ12_48 pQ12_36

private noncomputable def vQ12_24 : Nat :=
  sevenBlock! Q 10765 11 1 2 24 12 vQ12_36

private theorem pQ12_24 :
    Dense.pack ((Q.drop 24).take 12) 10765 11 1 2 vQ12_36 = vQ12_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_24 : Dense.pack (Q.drop 24) 10765 11 1 2 0 = vQ12_24 :=
  Dense.suffix (start := 24) (count := 12) qQ12_36 pQ12_24

private noncomputable def vQ12_12 : Nat :=
  sevenBlock! Q 10765 11 1 2 12 12 vQ12_24

private theorem pQ12_12 :
    Dense.pack ((Q.drop 12).take 12) 10765 11 1 2 vQ12_24 = vQ12_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_12 : Dense.pack (Q.drop 12) 10765 11 1 2 0 = vQ12_12 :=
  Dense.suffix (start := 12) (count := 12) qQ12_24 pQ12_12

private theorem pQ12_0 :
    Dense.pack (Q.take 12) 10765 11 1 2 vQ12_12 = result12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ12_0 : Dense.pack Q 10765 11 1 2 0 = result12 :=
  Dense.first (count := 12) qQ12_12 pQ12_0

theorem lightB12 : Dense.widePack P 10765 11 1 2 0 = Dense.widePack Q 10765 11 1 2 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP12_0,qQ12_0]

private noncomputable def vP13_192 : Nat :=
  sevenBlock! P 10765 19 1 3 192 3 0

private theorem qP13_192 : Dense.pack (P.drop 192) 10765 19 1 3 0 = vP13_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP13_180 : Nat :=
  sevenBlock! P 10765 19 1 3 180 12 vP13_192

private theorem pP13_180 :
    Dense.pack ((P.drop 180).take 12) 10765 19 1 3 vP13_192 = vP13_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_180 : Dense.pack (P.drop 180) 10765 19 1 3 0 = vP13_180 :=
  Dense.suffix (start := 180) (count := 12) qP13_192 pP13_180

private noncomputable def vP13_168 : Nat :=
  sevenBlock! P 10765 19 1 3 168 12 vP13_180

private theorem pP13_168 :
    Dense.pack ((P.drop 168).take 12) 10765 19 1 3 vP13_180 = vP13_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_168 : Dense.pack (P.drop 168) 10765 19 1 3 0 = vP13_168 :=
  Dense.suffix (start := 168) (count := 12) qP13_180 pP13_168

private noncomputable def vP13_156 : Nat :=
  sevenBlock! P 10765 19 1 3 156 12 vP13_168

private theorem pP13_156 :
    Dense.pack ((P.drop 156).take 12) 10765 19 1 3 vP13_168 = vP13_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_156 : Dense.pack (P.drop 156) 10765 19 1 3 0 = vP13_156 :=
  Dense.suffix (start := 156) (count := 12) qP13_168 pP13_156

private noncomputable def vP13_144 : Nat :=
  sevenBlock! P 10765 19 1 3 144 12 vP13_156

private theorem pP13_144 :
    Dense.pack ((P.drop 144).take 12) 10765 19 1 3 vP13_156 = vP13_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_144 : Dense.pack (P.drop 144) 10765 19 1 3 0 = vP13_144 :=
  Dense.suffix (start := 144) (count := 12) qP13_156 pP13_144

private noncomputable def vP13_132 : Nat :=
  sevenBlock! P 10765 19 1 3 132 12 vP13_144

private theorem pP13_132 :
    Dense.pack ((P.drop 132).take 12) 10765 19 1 3 vP13_144 = vP13_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_132 : Dense.pack (P.drop 132) 10765 19 1 3 0 = vP13_132 :=
  Dense.suffix (start := 132) (count := 12) qP13_144 pP13_132

private noncomputable def vP13_120 : Nat :=
  sevenBlock! P 10765 19 1 3 120 12 vP13_132

private theorem pP13_120 :
    Dense.pack ((P.drop 120).take 12) 10765 19 1 3 vP13_132 = vP13_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_120 : Dense.pack (P.drop 120) 10765 19 1 3 0 = vP13_120 :=
  Dense.suffix (start := 120) (count := 12) qP13_132 pP13_120

private noncomputable def vP13_108 : Nat :=
  sevenBlock! P 10765 19 1 3 108 12 vP13_120

private theorem pP13_108 :
    Dense.pack ((P.drop 108).take 12) 10765 19 1 3 vP13_120 = vP13_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_108 : Dense.pack (P.drop 108) 10765 19 1 3 0 = vP13_108 :=
  Dense.suffix (start := 108) (count := 12) qP13_120 pP13_108

private noncomputable def vP13_96 : Nat :=
  sevenBlock! P 10765 19 1 3 96 12 vP13_108

private theorem pP13_96 :
    Dense.pack ((P.drop 96).take 12) 10765 19 1 3 vP13_108 = vP13_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_96 : Dense.pack (P.drop 96) 10765 19 1 3 0 = vP13_96 :=
  Dense.suffix (start := 96) (count := 12) qP13_108 pP13_96

private noncomputable def vP13_84 : Nat :=
  sevenBlock! P 10765 19 1 3 84 12 vP13_96

private theorem pP13_84 :
    Dense.pack ((P.drop 84).take 12) 10765 19 1 3 vP13_96 = vP13_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_84 : Dense.pack (P.drop 84) 10765 19 1 3 0 = vP13_84 :=
  Dense.suffix (start := 84) (count := 12) qP13_96 pP13_84

private noncomputable def vP13_72 : Nat :=
  sevenBlock! P 10765 19 1 3 72 12 vP13_84

private theorem pP13_72 :
    Dense.pack ((P.drop 72).take 12) 10765 19 1 3 vP13_84 = vP13_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_72 : Dense.pack (P.drop 72) 10765 19 1 3 0 = vP13_72 :=
  Dense.suffix (start := 72) (count := 12) qP13_84 pP13_72

private noncomputable def vP13_60 : Nat :=
  sevenBlock! P 10765 19 1 3 60 12 vP13_72

private theorem pP13_60 :
    Dense.pack ((P.drop 60).take 12) 10765 19 1 3 vP13_72 = vP13_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_60 : Dense.pack (P.drop 60) 10765 19 1 3 0 = vP13_60 :=
  Dense.suffix (start := 60) (count := 12) qP13_72 pP13_60

private noncomputable def vP13_48 : Nat :=
  sevenBlock! P 10765 19 1 3 48 12 vP13_60

private theorem pP13_48 :
    Dense.pack ((P.drop 48).take 12) 10765 19 1 3 vP13_60 = vP13_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_48 : Dense.pack (P.drop 48) 10765 19 1 3 0 = vP13_48 :=
  Dense.suffix (start := 48) (count := 12) qP13_60 pP13_48

private noncomputable def vP13_36 : Nat :=
  sevenBlock! P 10765 19 1 3 36 12 vP13_48

private theorem pP13_36 :
    Dense.pack ((P.drop 36).take 12) 10765 19 1 3 vP13_48 = vP13_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_36 : Dense.pack (P.drop 36) 10765 19 1 3 0 = vP13_36 :=
  Dense.suffix (start := 36) (count := 12) qP13_48 pP13_36

private noncomputable def vP13_24 : Nat :=
  sevenBlock! P 10765 19 1 3 24 12 vP13_36

private theorem pP13_24 :
    Dense.pack ((P.drop 24).take 12) 10765 19 1 3 vP13_36 = vP13_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_24 : Dense.pack (P.drop 24) 10765 19 1 3 0 = vP13_24 :=
  Dense.suffix (start := 24) (count := 12) qP13_36 pP13_24

private noncomputable def vP13_12 : Nat :=
  sevenBlock! P 10765 19 1 3 12 12 vP13_24

private theorem pP13_12 :
    Dense.pack ((P.drop 12).take 12) 10765 19 1 3 vP13_24 = vP13_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_12 : Dense.pack (P.drop 12) 10765 19 1 3 0 = vP13_12 :=
  Dense.suffix (start := 12) (count := 12) qP13_24 pP13_12

private noncomputable def result13 : Nat :=
  sevenBlock! P 10765 19 1 3 0 12 vP13_12

private theorem pP13_0 :
    Dense.pack (P.take 12) 10765 19 1 3 vP13_12 = result13 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP13_0 : Dense.pack P 10765 19 1 3 0 = result13 :=
  Dense.first (count := 12) qP13_12 pP13_0

private noncomputable def vQ13_192 : Nat :=
  sevenBlock! Q 10765 19 1 3 192 3 0

private theorem qQ13_192 : Dense.pack (Q.drop 192) 10765 19 1 3 0 = vQ13_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ13_180 : Nat :=
  sevenBlock! Q 10765 19 1 3 180 12 vQ13_192

private theorem pQ13_180 :
    Dense.pack ((Q.drop 180).take 12) 10765 19 1 3 vQ13_192 = vQ13_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_180 : Dense.pack (Q.drop 180) 10765 19 1 3 0 = vQ13_180 :=
  Dense.suffix (start := 180) (count := 12) qQ13_192 pQ13_180

private noncomputable def vQ13_168 : Nat :=
  sevenBlock! Q 10765 19 1 3 168 12 vQ13_180

private theorem pQ13_168 :
    Dense.pack ((Q.drop 168).take 12) 10765 19 1 3 vQ13_180 = vQ13_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_168 : Dense.pack (Q.drop 168) 10765 19 1 3 0 = vQ13_168 :=
  Dense.suffix (start := 168) (count := 12) qQ13_180 pQ13_168

private noncomputable def vQ13_156 : Nat :=
  sevenBlock! Q 10765 19 1 3 156 12 vQ13_168

private theorem pQ13_156 :
    Dense.pack ((Q.drop 156).take 12) 10765 19 1 3 vQ13_168 = vQ13_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_156 : Dense.pack (Q.drop 156) 10765 19 1 3 0 = vQ13_156 :=
  Dense.suffix (start := 156) (count := 12) qQ13_168 pQ13_156

private noncomputable def vQ13_144 : Nat :=
  sevenBlock! Q 10765 19 1 3 144 12 vQ13_156

private theorem pQ13_144 :
    Dense.pack ((Q.drop 144).take 12) 10765 19 1 3 vQ13_156 = vQ13_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_144 : Dense.pack (Q.drop 144) 10765 19 1 3 0 = vQ13_144 :=
  Dense.suffix (start := 144) (count := 12) qQ13_156 pQ13_144

private noncomputable def vQ13_132 : Nat :=
  sevenBlock! Q 10765 19 1 3 132 12 vQ13_144

private theorem pQ13_132 :
    Dense.pack ((Q.drop 132).take 12) 10765 19 1 3 vQ13_144 = vQ13_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_132 : Dense.pack (Q.drop 132) 10765 19 1 3 0 = vQ13_132 :=
  Dense.suffix (start := 132) (count := 12) qQ13_144 pQ13_132

private noncomputable def vQ13_120 : Nat :=
  sevenBlock! Q 10765 19 1 3 120 12 vQ13_132

private theorem pQ13_120 :
    Dense.pack ((Q.drop 120).take 12) 10765 19 1 3 vQ13_132 = vQ13_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_120 : Dense.pack (Q.drop 120) 10765 19 1 3 0 = vQ13_120 :=
  Dense.suffix (start := 120) (count := 12) qQ13_132 pQ13_120

private noncomputable def vQ13_108 : Nat :=
  sevenBlock! Q 10765 19 1 3 108 12 vQ13_120

private theorem pQ13_108 :
    Dense.pack ((Q.drop 108).take 12) 10765 19 1 3 vQ13_120 = vQ13_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_108 : Dense.pack (Q.drop 108) 10765 19 1 3 0 = vQ13_108 :=
  Dense.suffix (start := 108) (count := 12) qQ13_120 pQ13_108

private noncomputable def vQ13_96 : Nat :=
  sevenBlock! Q 10765 19 1 3 96 12 vQ13_108

private theorem pQ13_96 :
    Dense.pack ((Q.drop 96).take 12) 10765 19 1 3 vQ13_108 = vQ13_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_96 : Dense.pack (Q.drop 96) 10765 19 1 3 0 = vQ13_96 :=
  Dense.suffix (start := 96) (count := 12) qQ13_108 pQ13_96

private noncomputable def vQ13_84 : Nat :=
  sevenBlock! Q 10765 19 1 3 84 12 vQ13_96

private theorem pQ13_84 :
    Dense.pack ((Q.drop 84).take 12) 10765 19 1 3 vQ13_96 = vQ13_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_84 : Dense.pack (Q.drop 84) 10765 19 1 3 0 = vQ13_84 :=
  Dense.suffix (start := 84) (count := 12) qQ13_96 pQ13_84

private noncomputable def vQ13_72 : Nat :=
  sevenBlock! Q 10765 19 1 3 72 12 vQ13_84

private theorem pQ13_72 :
    Dense.pack ((Q.drop 72).take 12) 10765 19 1 3 vQ13_84 = vQ13_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_72 : Dense.pack (Q.drop 72) 10765 19 1 3 0 = vQ13_72 :=
  Dense.suffix (start := 72) (count := 12) qQ13_84 pQ13_72

private noncomputable def vQ13_60 : Nat :=
  sevenBlock! Q 10765 19 1 3 60 12 vQ13_72

private theorem pQ13_60 :
    Dense.pack ((Q.drop 60).take 12) 10765 19 1 3 vQ13_72 = vQ13_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_60 : Dense.pack (Q.drop 60) 10765 19 1 3 0 = vQ13_60 :=
  Dense.suffix (start := 60) (count := 12) qQ13_72 pQ13_60

private noncomputable def vQ13_48 : Nat :=
  sevenBlock! Q 10765 19 1 3 48 12 vQ13_60

private theorem pQ13_48 :
    Dense.pack ((Q.drop 48).take 12) 10765 19 1 3 vQ13_60 = vQ13_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_48 : Dense.pack (Q.drop 48) 10765 19 1 3 0 = vQ13_48 :=
  Dense.suffix (start := 48) (count := 12) qQ13_60 pQ13_48

private noncomputable def vQ13_36 : Nat :=
  sevenBlock! Q 10765 19 1 3 36 12 vQ13_48

private theorem pQ13_36 :
    Dense.pack ((Q.drop 36).take 12) 10765 19 1 3 vQ13_48 = vQ13_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_36 : Dense.pack (Q.drop 36) 10765 19 1 3 0 = vQ13_36 :=
  Dense.suffix (start := 36) (count := 12) qQ13_48 pQ13_36

private noncomputable def vQ13_24 : Nat :=
  sevenBlock! Q 10765 19 1 3 24 12 vQ13_36

private theorem pQ13_24 :
    Dense.pack ((Q.drop 24).take 12) 10765 19 1 3 vQ13_36 = vQ13_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_24 : Dense.pack (Q.drop 24) 10765 19 1 3 0 = vQ13_24 :=
  Dense.suffix (start := 24) (count := 12) qQ13_36 pQ13_24

private noncomputable def vQ13_12 : Nat :=
  sevenBlock! Q 10765 19 1 3 12 12 vQ13_24

private theorem pQ13_12 :
    Dense.pack ((Q.drop 12).take 12) 10765 19 1 3 vQ13_24 = vQ13_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_12 : Dense.pack (Q.drop 12) 10765 19 1 3 0 = vQ13_12 :=
  Dense.suffix (start := 12) (count := 12) qQ13_24 pQ13_12

private theorem pQ13_0 :
    Dense.pack (Q.take 12) 10765 19 1 3 vQ13_12 = result13 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ13_0 : Dense.pack Q 10765 19 1 3 0 = result13 :=
  Dense.first (count := 12) qQ13_12 pQ13_0

theorem lightB13 : Dense.widePack P 10765 19 1 3 0 = Dense.widePack Q 10765 19 1 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP13_0,qQ13_0]

private noncomputable def vP14_192 : Nat :=
  sevenBlock! P 10765 31 1 4 192 3 0

private theorem qP14_192 : Dense.pack (P.drop 192) 10765 31 1 4 0 = vP14_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP14_184 : Nat :=
  sevenBlock! P 10765 31 1 4 184 8 vP14_192

private theorem pP14_184 :
    Dense.pack ((P.drop 184).take 8) 10765 31 1 4 vP14_192 = vP14_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_184 : Dense.pack (P.drop 184) 10765 31 1 4 0 = vP14_184 :=
  Dense.suffix (start := 184) (count := 8) qP14_192 pP14_184

private noncomputable def vP14_176 : Nat :=
  sevenBlock! P 10765 31 1 4 176 8 vP14_184

private theorem pP14_176 :
    Dense.pack ((P.drop 176).take 8) 10765 31 1 4 vP14_184 = vP14_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_176 : Dense.pack (P.drop 176) 10765 31 1 4 0 = vP14_176 :=
  Dense.suffix (start := 176) (count := 8) qP14_184 pP14_176

private noncomputable def vP14_168 : Nat :=
  sevenBlock! P 10765 31 1 4 168 8 vP14_176

private theorem pP14_168 :
    Dense.pack ((P.drop 168).take 8) 10765 31 1 4 vP14_176 = vP14_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_168 : Dense.pack (P.drop 168) 10765 31 1 4 0 = vP14_168 :=
  Dense.suffix (start := 168) (count := 8) qP14_176 pP14_168

private noncomputable def vP14_160 : Nat :=
  sevenBlock! P 10765 31 1 4 160 8 vP14_168

private theorem pP14_160 :
    Dense.pack ((P.drop 160).take 8) 10765 31 1 4 vP14_168 = vP14_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_160 : Dense.pack (P.drop 160) 10765 31 1 4 0 = vP14_160 :=
  Dense.suffix (start := 160) (count := 8) qP14_168 pP14_160

private noncomputable def vP14_152 : Nat :=
  sevenBlock! P 10765 31 1 4 152 8 vP14_160

private theorem pP14_152 :
    Dense.pack ((P.drop 152).take 8) 10765 31 1 4 vP14_160 = vP14_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_152 : Dense.pack (P.drop 152) 10765 31 1 4 0 = vP14_152 :=
  Dense.suffix (start := 152) (count := 8) qP14_160 pP14_152

private noncomputable def vP14_144 : Nat :=
  sevenBlock! P 10765 31 1 4 144 8 vP14_152

private theorem pP14_144 :
    Dense.pack ((P.drop 144).take 8) 10765 31 1 4 vP14_152 = vP14_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_144 : Dense.pack (P.drop 144) 10765 31 1 4 0 = vP14_144 :=
  Dense.suffix (start := 144) (count := 8) qP14_152 pP14_144

private noncomputable def vP14_136 : Nat :=
  sevenBlock! P 10765 31 1 4 136 8 vP14_144

private theorem pP14_136 :
    Dense.pack ((P.drop 136).take 8) 10765 31 1 4 vP14_144 = vP14_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_136 : Dense.pack (P.drop 136) 10765 31 1 4 0 = vP14_136 :=
  Dense.suffix (start := 136) (count := 8) qP14_144 pP14_136

private noncomputable def vP14_128 : Nat :=
  sevenBlock! P 10765 31 1 4 128 8 vP14_136

private theorem pP14_128 :
    Dense.pack ((P.drop 128).take 8) 10765 31 1 4 vP14_136 = vP14_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_128 : Dense.pack (P.drop 128) 10765 31 1 4 0 = vP14_128 :=
  Dense.suffix (start := 128) (count := 8) qP14_136 pP14_128

private noncomputable def vP14_120 : Nat :=
  sevenBlock! P 10765 31 1 4 120 8 vP14_128

private theorem pP14_120 :
    Dense.pack ((P.drop 120).take 8) 10765 31 1 4 vP14_128 = vP14_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_120 : Dense.pack (P.drop 120) 10765 31 1 4 0 = vP14_120 :=
  Dense.suffix (start := 120) (count := 8) qP14_128 pP14_120

private noncomputable def vP14_112 : Nat :=
  sevenBlock! P 10765 31 1 4 112 8 vP14_120

private theorem pP14_112 :
    Dense.pack ((P.drop 112).take 8) 10765 31 1 4 vP14_120 = vP14_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_112 : Dense.pack (P.drop 112) 10765 31 1 4 0 = vP14_112 :=
  Dense.suffix (start := 112) (count := 8) qP14_120 pP14_112

private noncomputable def vP14_104 : Nat :=
  sevenBlock! P 10765 31 1 4 104 8 vP14_112

private theorem pP14_104 :
    Dense.pack ((P.drop 104).take 8) 10765 31 1 4 vP14_112 = vP14_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_104 : Dense.pack (P.drop 104) 10765 31 1 4 0 = vP14_104 :=
  Dense.suffix (start := 104) (count := 8) qP14_112 pP14_104

private noncomputable def vP14_96 : Nat :=
  sevenBlock! P 10765 31 1 4 96 8 vP14_104

private theorem pP14_96 :
    Dense.pack ((P.drop 96).take 8) 10765 31 1 4 vP14_104 = vP14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_96 : Dense.pack (P.drop 96) 10765 31 1 4 0 = vP14_96 :=
  Dense.suffix (start := 96) (count := 8) qP14_104 pP14_96

private noncomputable def vP14_88 : Nat :=
  sevenBlock! P 10765 31 1 4 88 8 vP14_96

private theorem pP14_88 :
    Dense.pack ((P.drop 88).take 8) 10765 31 1 4 vP14_96 = vP14_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_88 : Dense.pack (P.drop 88) 10765 31 1 4 0 = vP14_88 :=
  Dense.suffix (start := 88) (count := 8) qP14_96 pP14_88

private noncomputable def vP14_80 : Nat :=
  sevenBlock! P 10765 31 1 4 80 8 vP14_88

private theorem pP14_80 :
    Dense.pack ((P.drop 80).take 8) 10765 31 1 4 vP14_88 = vP14_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_80 : Dense.pack (P.drop 80) 10765 31 1 4 0 = vP14_80 :=
  Dense.suffix (start := 80) (count := 8) qP14_88 pP14_80

private noncomputable def vP14_72 : Nat :=
  sevenBlock! P 10765 31 1 4 72 8 vP14_80

private theorem pP14_72 :
    Dense.pack ((P.drop 72).take 8) 10765 31 1 4 vP14_80 = vP14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_72 : Dense.pack (P.drop 72) 10765 31 1 4 0 = vP14_72 :=
  Dense.suffix (start := 72) (count := 8) qP14_80 pP14_72

private noncomputable def vP14_64 : Nat :=
  sevenBlock! P 10765 31 1 4 64 8 vP14_72

private theorem pP14_64 :
    Dense.pack ((P.drop 64).take 8) 10765 31 1 4 vP14_72 = vP14_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_64 : Dense.pack (P.drop 64) 10765 31 1 4 0 = vP14_64 :=
  Dense.suffix (start := 64) (count := 8) qP14_72 pP14_64

private noncomputable def vP14_56 : Nat :=
  sevenBlock! P 10765 31 1 4 56 8 vP14_64

private theorem pP14_56 :
    Dense.pack ((P.drop 56).take 8) 10765 31 1 4 vP14_64 = vP14_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_56 : Dense.pack (P.drop 56) 10765 31 1 4 0 = vP14_56 :=
  Dense.suffix (start := 56) (count := 8) qP14_64 pP14_56

private noncomputable def vP14_48 : Nat :=
  sevenBlock! P 10765 31 1 4 48 8 vP14_56

private theorem pP14_48 :
    Dense.pack ((P.drop 48).take 8) 10765 31 1 4 vP14_56 = vP14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_48 : Dense.pack (P.drop 48) 10765 31 1 4 0 = vP14_48 :=
  Dense.suffix (start := 48) (count := 8) qP14_56 pP14_48

private noncomputable def vP14_40 : Nat :=
  sevenBlock! P 10765 31 1 4 40 8 vP14_48

private theorem pP14_40 :
    Dense.pack ((P.drop 40).take 8) 10765 31 1 4 vP14_48 = vP14_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_40 : Dense.pack (P.drop 40) 10765 31 1 4 0 = vP14_40 :=
  Dense.suffix (start := 40) (count := 8) qP14_48 pP14_40

private noncomputable def vP14_32 : Nat :=
  sevenBlock! P 10765 31 1 4 32 8 vP14_40

private theorem pP14_32 :
    Dense.pack ((P.drop 32).take 8) 10765 31 1 4 vP14_40 = vP14_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_32 : Dense.pack (P.drop 32) 10765 31 1 4 0 = vP14_32 :=
  Dense.suffix (start := 32) (count := 8) qP14_40 pP14_32

private noncomputable def vP14_24 : Nat :=
  sevenBlock! P 10765 31 1 4 24 8 vP14_32

private theorem pP14_24 :
    Dense.pack ((P.drop 24).take 8) 10765 31 1 4 vP14_32 = vP14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_24 : Dense.pack (P.drop 24) 10765 31 1 4 0 = vP14_24 :=
  Dense.suffix (start := 24) (count := 8) qP14_32 pP14_24

private noncomputable def vP14_16 : Nat :=
  sevenBlock! P 10765 31 1 4 16 8 vP14_24

private theorem pP14_16 :
    Dense.pack ((P.drop 16).take 8) 10765 31 1 4 vP14_24 = vP14_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_16 : Dense.pack (P.drop 16) 10765 31 1 4 0 = vP14_16 :=
  Dense.suffix (start := 16) (count := 8) qP14_24 pP14_16

private noncomputable def vP14_8 : Nat :=
  sevenBlock! P 10765 31 1 4 8 8 vP14_16

private theorem pP14_8 :
    Dense.pack ((P.drop 8).take 8) 10765 31 1 4 vP14_16 = vP14_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_8 : Dense.pack (P.drop 8) 10765 31 1 4 0 = vP14_8 :=
  Dense.suffix (start := 8) (count := 8) qP14_16 pP14_8

private noncomputable def result14 : Nat :=
  sevenBlock! P 10765 31 1 4 0 8 vP14_8

private theorem pP14_0 :
    Dense.pack (P.take 8) 10765 31 1 4 vP14_8 = result14 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP14_0 : Dense.pack P 10765 31 1 4 0 = result14 :=
  Dense.first (count := 8) qP14_8 pP14_0

private noncomputable def vQ14_192 : Nat :=
  sevenBlock! Q 10765 31 1 4 192 3 0

private theorem qQ14_192 : Dense.pack (Q.drop 192) 10765 31 1 4 0 = vQ14_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ14_184 : Nat :=
  sevenBlock! Q 10765 31 1 4 184 8 vQ14_192

private theorem pQ14_184 :
    Dense.pack ((Q.drop 184).take 8) 10765 31 1 4 vQ14_192 = vQ14_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_184 : Dense.pack (Q.drop 184) 10765 31 1 4 0 = vQ14_184 :=
  Dense.suffix (start := 184) (count := 8) qQ14_192 pQ14_184

private noncomputable def vQ14_176 : Nat :=
  sevenBlock! Q 10765 31 1 4 176 8 vQ14_184

private theorem pQ14_176 :
    Dense.pack ((Q.drop 176).take 8) 10765 31 1 4 vQ14_184 = vQ14_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_176 : Dense.pack (Q.drop 176) 10765 31 1 4 0 = vQ14_176 :=
  Dense.suffix (start := 176) (count := 8) qQ14_184 pQ14_176

private noncomputable def vQ14_168 : Nat :=
  sevenBlock! Q 10765 31 1 4 168 8 vQ14_176

private theorem pQ14_168 :
    Dense.pack ((Q.drop 168).take 8) 10765 31 1 4 vQ14_176 = vQ14_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_168 : Dense.pack (Q.drop 168) 10765 31 1 4 0 = vQ14_168 :=
  Dense.suffix (start := 168) (count := 8) qQ14_176 pQ14_168

private noncomputable def vQ14_160 : Nat :=
  sevenBlock! Q 10765 31 1 4 160 8 vQ14_168

private theorem pQ14_160 :
    Dense.pack ((Q.drop 160).take 8) 10765 31 1 4 vQ14_168 = vQ14_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_160 : Dense.pack (Q.drop 160) 10765 31 1 4 0 = vQ14_160 :=
  Dense.suffix (start := 160) (count := 8) qQ14_168 pQ14_160

private noncomputable def vQ14_152 : Nat :=
  sevenBlock! Q 10765 31 1 4 152 8 vQ14_160

private theorem pQ14_152 :
    Dense.pack ((Q.drop 152).take 8) 10765 31 1 4 vQ14_160 = vQ14_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_152 : Dense.pack (Q.drop 152) 10765 31 1 4 0 = vQ14_152 :=
  Dense.suffix (start := 152) (count := 8) qQ14_160 pQ14_152

private noncomputable def vQ14_144 : Nat :=
  sevenBlock! Q 10765 31 1 4 144 8 vQ14_152

private theorem pQ14_144 :
    Dense.pack ((Q.drop 144).take 8) 10765 31 1 4 vQ14_152 = vQ14_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_144 : Dense.pack (Q.drop 144) 10765 31 1 4 0 = vQ14_144 :=
  Dense.suffix (start := 144) (count := 8) qQ14_152 pQ14_144

private noncomputable def vQ14_136 : Nat :=
  sevenBlock! Q 10765 31 1 4 136 8 vQ14_144

private theorem pQ14_136 :
    Dense.pack ((Q.drop 136).take 8) 10765 31 1 4 vQ14_144 = vQ14_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_136 : Dense.pack (Q.drop 136) 10765 31 1 4 0 = vQ14_136 :=
  Dense.suffix (start := 136) (count := 8) qQ14_144 pQ14_136

private noncomputable def vQ14_128 : Nat :=
  sevenBlock! Q 10765 31 1 4 128 8 vQ14_136

private theorem pQ14_128 :
    Dense.pack ((Q.drop 128).take 8) 10765 31 1 4 vQ14_136 = vQ14_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_128 : Dense.pack (Q.drop 128) 10765 31 1 4 0 = vQ14_128 :=
  Dense.suffix (start := 128) (count := 8) qQ14_136 pQ14_128

private noncomputable def vQ14_120 : Nat :=
  sevenBlock! Q 10765 31 1 4 120 8 vQ14_128

private theorem pQ14_120 :
    Dense.pack ((Q.drop 120).take 8) 10765 31 1 4 vQ14_128 = vQ14_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_120 : Dense.pack (Q.drop 120) 10765 31 1 4 0 = vQ14_120 :=
  Dense.suffix (start := 120) (count := 8) qQ14_128 pQ14_120

private noncomputable def vQ14_112 : Nat :=
  sevenBlock! Q 10765 31 1 4 112 8 vQ14_120

private theorem pQ14_112 :
    Dense.pack ((Q.drop 112).take 8) 10765 31 1 4 vQ14_120 = vQ14_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_112 : Dense.pack (Q.drop 112) 10765 31 1 4 0 = vQ14_112 :=
  Dense.suffix (start := 112) (count := 8) qQ14_120 pQ14_112

private noncomputable def vQ14_104 : Nat :=
  sevenBlock! Q 10765 31 1 4 104 8 vQ14_112

private theorem pQ14_104 :
    Dense.pack ((Q.drop 104).take 8) 10765 31 1 4 vQ14_112 = vQ14_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_104 : Dense.pack (Q.drop 104) 10765 31 1 4 0 = vQ14_104 :=
  Dense.suffix (start := 104) (count := 8) qQ14_112 pQ14_104

private noncomputable def vQ14_96 : Nat :=
  sevenBlock! Q 10765 31 1 4 96 8 vQ14_104

private theorem pQ14_96 :
    Dense.pack ((Q.drop 96).take 8) 10765 31 1 4 vQ14_104 = vQ14_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_96 : Dense.pack (Q.drop 96) 10765 31 1 4 0 = vQ14_96 :=
  Dense.suffix (start := 96) (count := 8) qQ14_104 pQ14_96

private noncomputable def vQ14_88 : Nat :=
  sevenBlock! Q 10765 31 1 4 88 8 vQ14_96

private theorem pQ14_88 :
    Dense.pack ((Q.drop 88).take 8) 10765 31 1 4 vQ14_96 = vQ14_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_88 : Dense.pack (Q.drop 88) 10765 31 1 4 0 = vQ14_88 :=
  Dense.suffix (start := 88) (count := 8) qQ14_96 pQ14_88

private noncomputable def vQ14_80 : Nat :=
  sevenBlock! Q 10765 31 1 4 80 8 vQ14_88

private theorem pQ14_80 :
    Dense.pack ((Q.drop 80).take 8) 10765 31 1 4 vQ14_88 = vQ14_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_80 : Dense.pack (Q.drop 80) 10765 31 1 4 0 = vQ14_80 :=
  Dense.suffix (start := 80) (count := 8) qQ14_88 pQ14_80

private noncomputable def vQ14_72 : Nat :=
  sevenBlock! Q 10765 31 1 4 72 8 vQ14_80

private theorem pQ14_72 :
    Dense.pack ((Q.drop 72).take 8) 10765 31 1 4 vQ14_80 = vQ14_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_72 : Dense.pack (Q.drop 72) 10765 31 1 4 0 = vQ14_72 :=
  Dense.suffix (start := 72) (count := 8) qQ14_80 pQ14_72

private noncomputable def vQ14_64 : Nat :=
  sevenBlock! Q 10765 31 1 4 64 8 vQ14_72

private theorem pQ14_64 :
    Dense.pack ((Q.drop 64).take 8) 10765 31 1 4 vQ14_72 = vQ14_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_64 : Dense.pack (Q.drop 64) 10765 31 1 4 0 = vQ14_64 :=
  Dense.suffix (start := 64) (count := 8) qQ14_72 pQ14_64

private noncomputable def vQ14_56 : Nat :=
  sevenBlock! Q 10765 31 1 4 56 8 vQ14_64

private theorem pQ14_56 :
    Dense.pack ((Q.drop 56).take 8) 10765 31 1 4 vQ14_64 = vQ14_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_56 : Dense.pack (Q.drop 56) 10765 31 1 4 0 = vQ14_56 :=
  Dense.suffix (start := 56) (count := 8) qQ14_64 pQ14_56

private noncomputable def vQ14_48 : Nat :=
  sevenBlock! Q 10765 31 1 4 48 8 vQ14_56

private theorem pQ14_48 :
    Dense.pack ((Q.drop 48).take 8) 10765 31 1 4 vQ14_56 = vQ14_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_48 : Dense.pack (Q.drop 48) 10765 31 1 4 0 = vQ14_48 :=
  Dense.suffix (start := 48) (count := 8) qQ14_56 pQ14_48

private noncomputable def vQ14_40 : Nat :=
  sevenBlock! Q 10765 31 1 4 40 8 vQ14_48

private theorem pQ14_40 :
    Dense.pack ((Q.drop 40).take 8) 10765 31 1 4 vQ14_48 = vQ14_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_40 : Dense.pack (Q.drop 40) 10765 31 1 4 0 = vQ14_40 :=
  Dense.suffix (start := 40) (count := 8) qQ14_48 pQ14_40

private noncomputable def vQ14_32 : Nat :=
  sevenBlock! Q 10765 31 1 4 32 8 vQ14_40

private theorem pQ14_32 :
    Dense.pack ((Q.drop 32).take 8) 10765 31 1 4 vQ14_40 = vQ14_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_32 : Dense.pack (Q.drop 32) 10765 31 1 4 0 = vQ14_32 :=
  Dense.suffix (start := 32) (count := 8) qQ14_40 pQ14_32

private noncomputable def vQ14_24 : Nat :=
  sevenBlock! Q 10765 31 1 4 24 8 vQ14_32

private theorem pQ14_24 :
    Dense.pack ((Q.drop 24).take 8) 10765 31 1 4 vQ14_32 = vQ14_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_24 : Dense.pack (Q.drop 24) 10765 31 1 4 0 = vQ14_24 :=
  Dense.suffix (start := 24) (count := 8) qQ14_32 pQ14_24

private noncomputable def vQ14_16 : Nat :=
  sevenBlock! Q 10765 31 1 4 16 8 vQ14_24

private theorem pQ14_16 :
    Dense.pack ((Q.drop 16).take 8) 10765 31 1 4 vQ14_24 = vQ14_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_16 : Dense.pack (Q.drop 16) 10765 31 1 4 0 = vQ14_16 :=
  Dense.suffix (start := 16) (count := 8) qQ14_24 pQ14_16

private noncomputable def vQ14_8 : Nat :=
  sevenBlock! Q 10765 31 1 4 8 8 vQ14_16

private theorem pQ14_8 :
    Dense.pack ((Q.drop 8).take 8) 10765 31 1 4 vQ14_16 = vQ14_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_8 : Dense.pack (Q.drop 8) 10765 31 1 4 0 = vQ14_8 :=
  Dense.suffix (start := 8) (count := 8) qQ14_16 pQ14_8

private theorem pQ14_0 :
    Dense.pack (Q.take 8) 10765 31 1 4 vQ14_8 = result14 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ14_0 : Dense.pack Q 10765 31 1 4 0 = result14 :=
  Dense.first (count := 8) qQ14_8 pQ14_0

theorem lightB14 : Dense.widePack P 10765 31 1 4 0 = Dense.widePack Q 10765 31 1 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP14_0,qQ14_0]

private noncomputable def vP15_192 : Nat :=
  sevenBlock! P 10765 22 1 5 192 3 0

private theorem qP15_192 : Dense.pack (P.drop 192) 10765 22 1 5 0 = vP15_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP15_184 : Nat :=
  sevenBlock! P 10765 22 1 5 184 8 vP15_192

private theorem pP15_184 :
    Dense.pack ((P.drop 184).take 8) 10765 22 1 5 vP15_192 = vP15_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_184 : Dense.pack (P.drop 184) 10765 22 1 5 0 = vP15_184 :=
  Dense.suffix (start := 184) (count := 8) qP15_192 pP15_184

private noncomputable def vP15_176 : Nat :=
  sevenBlock! P 10765 22 1 5 176 8 vP15_184

private theorem pP15_176 :
    Dense.pack ((P.drop 176).take 8) 10765 22 1 5 vP15_184 = vP15_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_176 : Dense.pack (P.drop 176) 10765 22 1 5 0 = vP15_176 :=
  Dense.suffix (start := 176) (count := 8) qP15_184 pP15_176

private noncomputable def vP15_168 : Nat :=
  sevenBlock! P 10765 22 1 5 168 8 vP15_176

private theorem pP15_168 :
    Dense.pack ((P.drop 168).take 8) 10765 22 1 5 vP15_176 = vP15_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_168 : Dense.pack (P.drop 168) 10765 22 1 5 0 = vP15_168 :=
  Dense.suffix (start := 168) (count := 8) qP15_176 pP15_168

private noncomputable def vP15_160 : Nat :=
  sevenBlock! P 10765 22 1 5 160 8 vP15_168

private theorem pP15_160 :
    Dense.pack ((P.drop 160).take 8) 10765 22 1 5 vP15_168 = vP15_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_160 : Dense.pack (P.drop 160) 10765 22 1 5 0 = vP15_160 :=
  Dense.suffix (start := 160) (count := 8) qP15_168 pP15_160

private noncomputable def vP15_152 : Nat :=
  sevenBlock! P 10765 22 1 5 152 8 vP15_160

private theorem pP15_152 :
    Dense.pack ((P.drop 152).take 8) 10765 22 1 5 vP15_160 = vP15_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_152 : Dense.pack (P.drop 152) 10765 22 1 5 0 = vP15_152 :=
  Dense.suffix (start := 152) (count := 8) qP15_160 pP15_152

private noncomputable def vP15_144 : Nat :=
  sevenBlock! P 10765 22 1 5 144 8 vP15_152

private theorem pP15_144 :
    Dense.pack ((P.drop 144).take 8) 10765 22 1 5 vP15_152 = vP15_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_144 : Dense.pack (P.drop 144) 10765 22 1 5 0 = vP15_144 :=
  Dense.suffix (start := 144) (count := 8) qP15_152 pP15_144

private noncomputable def vP15_136 : Nat :=
  sevenBlock! P 10765 22 1 5 136 8 vP15_144

private theorem pP15_136 :
    Dense.pack ((P.drop 136).take 8) 10765 22 1 5 vP15_144 = vP15_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_136 : Dense.pack (P.drop 136) 10765 22 1 5 0 = vP15_136 :=
  Dense.suffix (start := 136) (count := 8) qP15_144 pP15_136

private noncomputable def vP15_128 : Nat :=
  sevenBlock! P 10765 22 1 5 128 8 vP15_136

private theorem pP15_128 :
    Dense.pack ((P.drop 128).take 8) 10765 22 1 5 vP15_136 = vP15_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_128 : Dense.pack (P.drop 128) 10765 22 1 5 0 = vP15_128 :=
  Dense.suffix (start := 128) (count := 8) qP15_136 pP15_128

private noncomputable def vP15_120 : Nat :=
  sevenBlock! P 10765 22 1 5 120 8 vP15_128

private theorem pP15_120 :
    Dense.pack ((P.drop 120).take 8) 10765 22 1 5 vP15_128 = vP15_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_120 : Dense.pack (P.drop 120) 10765 22 1 5 0 = vP15_120 :=
  Dense.suffix (start := 120) (count := 8) qP15_128 pP15_120

private noncomputable def vP15_112 : Nat :=
  sevenBlock! P 10765 22 1 5 112 8 vP15_120

private theorem pP15_112 :
    Dense.pack ((P.drop 112).take 8) 10765 22 1 5 vP15_120 = vP15_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_112 : Dense.pack (P.drop 112) 10765 22 1 5 0 = vP15_112 :=
  Dense.suffix (start := 112) (count := 8) qP15_120 pP15_112

private noncomputable def vP15_104 : Nat :=
  sevenBlock! P 10765 22 1 5 104 8 vP15_112

private theorem pP15_104 :
    Dense.pack ((P.drop 104).take 8) 10765 22 1 5 vP15_112 = vP15_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_104 : Dense.pack (P.drop 104) 10765 22 1 5 0 = vP15_104 :=
  Dense.suffix (start := 104) (count := 8) qP15_112 pP15_104

private noncomputable def vP15_96 : Nat :=
  sevenBlock! P 10765 22 1 5 96 8 vP15_104

private theorem pP15_96 :
    Dense.pack ((P.drop 96).take 8) 10765 22 1 5 vP15_104 = vP15_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_96 : Dense.pack (P.drop 96) 10765 22 1 5 0 = vP15_96 :=
  Dense.suffix (start := 96) (count := 8) qP15_104 pP15_96

private noncomputable def vP15_88 : Nat :=
  sevenBlock! P 10765 22 1 5 88 8 vP15_96

private theorem pP15_88 :
    Dense.pack ((P.drop 88).take 8) 10765 22 1 5 vP15_96 = vP15_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_88 : Dense.pack (P.drop 88) 10765 22 1 5 0 = vP15_88 :=
  Dense.suffix (start := 88) (count := 8) qP15_96 pP15_88

private noncomputable def vP15_80 : Nat :=
  sevenBlock! P 10765 22 1 5 80 8 vP15_88

private theorem pP15_80 :
    Dense.pack ((P.drop 80).take 8) 10765 22 1 5 vP15_88 = vP15_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_80 : Dense.pack (P.drop 80) 10765 22 1 5 0 = vP15_80 :=
  Dense.suffix (start := 80) (count := 8) qP15_88 pP15_80

private noncomputable def vP15_72 : Nat :=
  sevenBlock! P 10765 22 1 5 72 8 vP15_80

private theorem pP15_72 :
    Dense.pack ((P.drop 72).take 8) 10765 22 1 5 vP15_80 = vP15_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_72 : Dense.pack (P.drop 72) 10765 22 1 5 0 = vP15_72 :=
  Dense.suffix (start := 72) (count := 8) qP15_80 pP15_72

private noncomputable def vP15_64 : Nat :=
  sevenBlock! P 10765 22 1 5 64 8 vP15_72

private theorem pP15_64 :
    Dense.pack ((P.drop 64).take 8) 10765 22 1 5 vP15_72 = vP15_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_64 : Dense.pack (P.drop 64) 10765 22 1 5 0 = vP15_64 :=
  Dense.suffix (start := 64) (count := 8) qP15_72 pP15_64

private noncomputable def vP15_56 : Nat :=
  sevenBlock! P 10765 22 1 5 56 8 vP15_64

private theorem pP15_56 :
    Dense.pack ((P.drop 56).take 8) 10765 22 1 5 vP15_64 = vP15_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_56 : Dense.pack (P.drop 56) 10765 22 1 5 0 = vP15_56 :=
  Dense.suffix (start := 56) (count := 8) qP15_64 pP15_56

private noncomputable def vP15_48 : Nat :=
  sevenBlock! P 10765 22 1 5 48 8 vP15_56

private theorem pP15_48 :
    Dense.pack ((P.drop 48).take 8) 10765 22 1 5 vP15_56 = vP15_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_48 : Dense.pack (P.drop 48) 10765 22 1 5 0 = vP15_48 :=
  Dense.suffix (start := 48) (count := 8) qP15_56 pP15_48

private noncomputable def vP15_40 : Nat :=
  sevenBlock! P 10765 22 1 5 40 8 vP15_48

private theorem pP15_40 :
    Dense.pack ((P.drop 40).take 8) 10765 22 1 5 vP15_48 = vP15_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_40 : Dense.pack (P.drop 40) 10765 22 1 5 0 = vP15_40 :=
  Dense.suffix (start := 40) (count := 8) qP15_48 pP15_40

private noncomputable def vP15_32 : Nat :=
  sevenBlock! P 10765 22 1 5 32 8 vP15_40

private theorem pP15_32 :
    Dense.pack ((P.drop 32).take 8) 10765 22 1 5 vP15_40 = vP15_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_32 : Dense.pack (P.drop 32) 10765 22 1 5 0 = vP15_32 :=
  Dense.suffix (start := 32) (count := 8) qP15_40 pP15_32

private noncomputable def vP15_24 : Nat :=
  sevenBlock! P 10765 22 1 5 24 8 vP15_32

private theorem pP15_24 :
    Dense.pack ((P.drop 24).take 8) 10765 22 1 5 vP15_32 = vP15_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_24 : Dense.pack (P.drop 24) 10765 22 1 5 0 = vP15_24 :=
  Dense.suffix (start := 24) (count := 8) qP15_32 pP15_24

private noncomputable def vP15_16 : Nat :=
  sevenBlock! P 10765 22 1 5 16 8 vP15_24

private theorem pP15_16 :
    Dense.pack ((P.drop 16).take 8) 10765 22 1 5 vP15_24 = vP15_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_16 : Dense.pack (P.drop 16) 10765 22 1 5 0 = vP15_16 :=
  Dense.suffix (start := 16) (count := 8) qP15_24 pP15_16

private noncomputable def vP15_8 : Nat :=
  sevenBlock! P 10765 22 1 5 8 8 vP15_16

private theorem pP15_8 :
    Dense.pack ((P.drop 8).take 8) 10765 22 1 5 vP15_16 = vP15_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_8 : Dense.pack (P.drop 8) 10765 22 1 5 0 = vP15_8 :=
  Dense.suffix (start := 8) (count := 8) qP15_16 pP15_8

private noncomputable def result15 : Nat :=
  sevenBlock! P 10765 22 1 5 0 8 vP15_8

private theorem pP15_0 :
    Dense.pack (P.take 8) 10765 22 1 5 vP15_8 = result15 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP15_0 : Dense.pack P 10765 22 1 5 0 = result15 :=
  Dense.first (count := 8) qP15_8 pP15_0

private noncomputable def vQ15_192 : Nat :=
  sevenBlock! Q 10765 22 1 5 192 3 0

private theorem qQ15_192 : Dense.pack (Q.drop 192) 10765 22 1 5 0 = vQ15_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ15_184 : Nat :=
  sevenBlock! Q 10765 22 1 5 184 8 vQ15_192

private theorem pQ15_184 :
    Dense.pack ((Q.drop 184).take 8) 10765 22 1 5 vQ15_192 = vQ15_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_184 : Dense.pack (Q.drop 184) 10765 22 1 5 0 = vQ15_184 :=
  Dense.suffix (start := 184) (count := 8) qQ15_192 pQ15_184

private noncomputable def vQ15_176 : Nat :=
  sevenBlock! Q 10765 22 1 5 176 8 vQ15_184

private theorem pQ15_176 :
    Dense.pack ((Q.drop 176).take 8) 10765 22 1 5 vQ15_184 = vQ15_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_176 : Dense.pack (Q.drop 176) 10765 22 1 5 0 = vQ15_176 :=
  Dense.suffix (start := 176) (count := 8) qQ15_184 pQ15_176

private noncomputable def vQ15_168 : Nat :=
  sevenBlock! Q 10765 22 1 5 168 8 vQ15_176

private theorem pQ15_168 :
    Dense.pack ((Q.drop 168).take 8) 10765 22 1 5 vQ15_176 = vQ15_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_168 : Dense.pack (Q.drop 168) 10765 22 1 5 0 = vQ15_168 :=
  Dense.suffix (start := 168) (count := 8) qQ15_176 pQ15_168

private noncomputable def vQ15_160 : Nat :=
  sevenBlock! Q 10765 22 1 5 160 8 vQ15_168

private theorem pQ15_160 :
    Dense.pack ((Q.drop 160).take 8) 10765 22 1 5 vQ15_168 = vQ15_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_160 : Dense.pack (Q.drop 160) 10765 22 1 5 0 = vQ15_160 :=
  Dense.suffix (start := 160) (count := 8) qQ15_168 pQ15_160

private noncomputable def vQ15_152 : Nat :=
  sevenBlock! Q 10765 22 1 5 152 8 vQ15_160

private theorem pQ15_152 :
    Dense.pack ((Q.drop 152).take 8) 10765 22 1 5 vQ15_160 = vQ15_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_152 : Dense.pack (Q.drop 152) 10765 22 1 5 0 = vQ15_152 :=
  Dense.suffix (start := 152) (count := 8) qQ15_160 pQ15_152

private noncomputable def vQ15_144 : Nat :=
  sevenBlock! Q 10765 22 1 5 144 8 vQ15_152

private theorem pQ15_144 :
    Dense.pack ((Q.drop 144).take 8) 10765 22 1 5 vQ15_152 = vQ15_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_144 : Dense.pack (Q.drop 144) 10765 22 1 5 0 = vQ15_144 :=
  Dense.suffix (start := 144) (count := 8) qQ15_152 pQ15_144

private noncomputable def vQ15_136 : Nat :=
  sevenBlock! Q 10765 22 1 5 136 8 vQ15_144

private theorem pQ15_136 :
    Dense.pack ((Q.drop 136).take 8) 10765 22 1 5 vQ15_144 = vQ15_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_136 : Dense.pack (Q.drop 136) 10765 22 1 5 0 = vQ15_136 :=
  Dense.suffix (start := 136) (count := 8) qQ15_144 pQ15_136

private noncomputable def vQ15_128 : Nat :=
  sevenBlock! Q 10765 22 1 5 128 8 vQ15_136

private theorem pQ15_128 :
    Dense.pack ((Q.drop 128).take 8) 10765 22 1 5 vQ15_136 = vQ15_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_128 : Dense.pack (Q.drop 128) 10765 22 1 5 0 = vQ15_128 :=
  Dense.suffix (start := 128) (count := 8) qQ15_136 pQ15_128

private noncomputable def vQ15_120 : Nat :=
  sevenBlock! Q 10765 22 1 5 120 8 vQ15_128

private theorem pQ15_120 :
    Dense.pack ((Q.drop 120).take 8) 10765 22 1 5 vQ15_128 = vQ15_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_120 : Dense.pack (Q.drop 120) 10765 22 1 5 0 = vQ15_120 :=
  Dense.suffix (start := 120) (count := 8) qQ15_128 pQ15_120

private noncomputable def vQ15_112 : Nat :=
  sevenBlock! Q 10765 22 1 5 112 8 vQ15_120

private theorem pQ15_112 :
    Dense.pack ((Q.drop 112).take 8) 10765 22 1 5 vQ15_120 = vQ15_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_112 : Dense.pack (Q.drop 112) 10765 22 1 5 0 = vQ15_112 :=
  Dense.suffix (start := 112) (count := 8) qQ15_120 pQ15_112

private noncomputable def vQ15_104 : Nat :=
  sevenBlock! Q 10765 22 1 5 104 8 vQ15_112

private theorem pQ15_104 :
    Dense.pack ((Q.drop 104).take 8) 10765 22 1 5 vQ15_112 = vQ15_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_104 : Dense.pack (Q.drop 104) 10765 22 1 5 0 = vQ15_104 :=
  Dense.suffix (start := 104) (count := 8) qQ15_112 pQ15_104

private noncomputable def vQ15_96 : Nat :=
  sevenBlock! Q 10765 22 1 5 96 8 vQ15_104

private theorem pQ15_96 :
    Dense.pack ((Q.drop 96).take 8) 10765 22 1 5 vQ15_104 = vQ15_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_96 : Dense.pack (Q.drop 96) 10765 22 1 5 0 = vQ15_96 :=
  Dense.suffix (start := 96) (count := 8) qQ15_104 pQ15_96

private noncomputable def vQ15_88 : Nat :=
  sevenBlock! Q 10765 22 1 5 88 8 vQ15_96

private theorem pQ15_88 :
    Dense.pack ((Q.drop 88).take 8) 10765 22 1 5 vQ15_96 = vQ15_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_88 : Dense.pack (Q.drop 88) 10765 22 1 5 0 = vQ15_88 :=
  Dense.suffix (start := 88) (count := 8) qQ15_96 pQ15_88

private noncomputable def vQ15_80 : Nat :=
  sevenBlock! Q 10765 22 1 5 80 8 vQ15_88

private theorem pQ15_80 :
    Dense.pack ((Q.drop 80).take 8) 10765 22 1 5 vQ15_88 = vQ15_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_80 : Dense.pack (Q.drop 80) 10765 22 1 5 0 = vQ15_80 :=
  Dense.suffix (start := 80) (count := 8) qQ15_88 pQ15_80

private noncomputable def vQ15_72 : Nat :=
  sevenBlock! Q 10765 22 1 5 72 8 vQ15_80

private theorem pQ15_72 :
    Dense.pack ((Q.drop 72).take 8) 10765 22 1 5 vQ15_80 = vQ15_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_72 : Dense.pack (Q.drop 72) 10765 22 1 5 0 = vQ15_72 :=
  Dense.suffix (start := 72) (count := 8) qQ15_80 pQ15_72

private noncomputable def vQ15_64 : Nat :=
  sevenBlock! Q 10765 22 1 5 64 8 vQ15_72

private theorem pQ15_64 :
    Dense.pack ((Q.drop 64).take 8) 10765 22 1 5 vQ15_72 = vQ15_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_64 : Dense.pack (Q.drop 64) 10765 22 1 5 0 = vQ15_64 :=
  Dense.suffix (start := 64) (count := 8) qQ15_72 pQ15_64

private noncomputable def vQ15_56 : Nat :=
  sevenBlock! Q 10765 22 1 5 56 8 vQ15_64

private theorem pQ15_56 :
    Dense.pack ((Q.drop 56).take 8) 10765 22 1 5 vQ15_64 = vQ15_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_56 : Dense.pack (Q.drop 56) 10765 22 1 5 0 = vQ15_56 :=
  Dense.suffix (start := 56) (count := 8) qQ15_64 pQ15_56

private noncomputable def vQ15_48 : Nat :=
  sevenBlock! Q 10765 22 1 5 48 8 vQ15_56

private theorem pQ15_48 :
    Dense.pack ((Q.drop 48).take 8) 10765 22 1 5 vQ15_56 = vQ15_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_48 : Dense.pack (Q.drop 48) 10765 22 1 5 0 = vQ15_48 :=
  Dense.suffix (start := 48) (count := 8) qQ15_56 pQ15_48

private noncomputable def vQ15_40 : Nat :=
  sevenBlock! Q 10765 22 1 5 40 8 vQ15_48

private theorem pQ15_40 :
    Dense.pack ((Q.drop 40).take 8) 10765 22 1 5 vQ15_48 = vQ15_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_40 : Dense.pack (Q.drop 40) 10765 22 1 5 0 = vQ15_40 :=
  Dense.suffix (start := 40) (count := 8) qQ15_48 pQ15_40

private noncomputable def vQ15_32 : Nat :=
  sevenBlock! Q 10765 22 1 5 32 8 vQ15_40

private theorem pQ15_32 :
    Dense.pack ((Q.drop 32).take 8) 10765 22 1 5 vQ15_40 = vQ15_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_32 : Dense.pack (Q.drop 32) 10765 22 1 5 0 = vQ15_32 :=
  Dense.suffix (start := 32) (count := 8) qQ15_40 pQ15_32

private noncomputable def vQ15_24 : Nat :=
  sevenBlock! Q 10765 22 1 5 24 8 vQ15_32

private theorem pQ15_24 :
    Dense.pack ((Q.drop 24).take 8) 10765 22 1 5 vQ15_32 = vQ15_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_24 : Dense.pack (Q.drop 24) 10765 22 1 5 0 = vQ15_24 :=
  Dense.suffix (start := 24) (count := 8) qQ15_32 pQ15_24

private noncomputable def vQ15_16 : Nat :=
  sevenBlock! Q 10765 22 1 5 16 8 vQ15_24

private theorem pQ15_16 :
    Dense.pack ((Q.drop 16).take 8) 10765 22 1 5 vQ15_24 = vQ15_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_16 : Dense.pack (Q.drop 16) 10765 22 1 5 0 = vQ15_16 :=
  Dense.suffix (start := 16) (count := 8) qQ15_24 pQ15_16

private noncomputable def vQ15_8 : Nat :=
  sevenBlock! Q 10765 22 1 5 8 8 vQ15_16

private theorem pQ15_8 :
    Dense.pack ((Q.drop 8).take 8) 10765 22 1 5 vQ15_16 = vQ15_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_8 : Dense.pack (Q.drop 8) 10765 22 1 5 0 = vQ15_8 :=
  Dense.suffix (start := 8) (count := 8) qQ15_16 pQ15_8

private theorem pQ15_0 :
    Dense.pack (Q.take 8) 10765 22 1 5 vQ15_8 = result15 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ15_0 : Dense.pack Q 10765 22 1 5 0 = result15 :=
  Dense.first (count := 8) qQ15_8 pQ15_0

theorem lightB15 : Dense.widePack P 10765 22 1 5 0 = Dense.widePack Q 10765 22 1 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP15_0,qQ15_0]

private noncomputable def vP16_192 : Nat :=
  sevenBlock! P 10765 15 1 6 192 3 0

private theorem qP16_192 : Dense.pack (P.drop 192) 10765 15 1 6 0 = vP16_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP16_180 : Nat :=
  sevenBlock! P 10765 15 1 6 180 12 vP16_192

private theorem pP16_180 :
    Dense.pack ((P.drop 180).take 12) 10765 15 1 6 vP16_192 = vP16_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_180 : Dense.pack (P.drop 180) 10765 15 1 6 0 = vP16_180 :=
  Dense.suffix (start := 180) (count := 12) qP16_192 pP16_180

private noncomputable def vP16_168 : Nat :=
  sevenBlock! P 10765 15 1 6 168 12 vP16_180

private theorem pP16_168 :
    Dense.pack ((P.drop 168).take 12) 10765 15 1 6 vP16_180 = vP16_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_168 : Dense.pack (P.drop 168) 10765 15 1 6 0 = vP16_168 :=
  Dense.suffix (start := 168) (count := 12) qP16_180 pP16_168

private noncomputable def vP16_156 : Nat :=
  sevenBlock! P 10765 15 1 6 156 12 vP16_168

private theorem pP16_156 :
    Dense.pack ((P.drop 156).take 12) 10765 15 1 6 vP16_168 = vP16_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_156 : Dense.pack (P.drop 156) 10765 15 1 6 0 = vP16_156 :=
  Dense.suffix (start := 156) (count := 12) qP16_168 pP16_156

private noncomputable def vP16_144 : Nat :=
  sevenBlock! P 10765 15 1 6 144 12 vP16_156

private theorem pP16_144 :
    Dense.pack ((P.drop 144).take 12) 10765 15 1 6 vP16_156 = vP16_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_144 : Dense.pack (P.drop 144) 10765 15 1 6 0 = vP16_144 :=
  Dense.suffix (start := 144) (count := 12) qP16_156 pP16_144

private noncomputable def vP16_132 : Nat :=
  sevenBlock! P 10765 15 1 6 132 12 vP16_144

private theorem pP16_132 :
    Dense.pack ((P.drop 132).take 12) 10765 15 1 6 vP16_144 = vP16_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_132 : Dense.pack (P.drop 132) 10765 15 1 6 0 = vP16_132 :=
  Dense.suffix (start := 132) (count := 12) qP16_144 pP16_132

private noncomputable def vP16_120 : Nat :=
  sevenBlock! P 10765 15 1 6 120 12 vP16_132

private theorem pP16_120 :
    Dense.pack ((P.drop 120).take 12) 10765 15 1 6 vP16_132 = vP16_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_120 : Dense.pack (P.drop 120) 10765 15 1 6 0 = vP16_120 :=
  Dense.suffix (start := 120) (count := 12) qP16_132 pP16_120

private noncomputable def vP16_108 : Nat :=
  sevenBlock! P 10765 15 1 6 108 12 vP16_120

private theorem pP16_108 :
    Dense.pack ((P.drop 108).take 12) 10765 15 1 6 vP16_120 = vP16_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_108 : Dense.pack (P.drop 108) 10765 15 1 6 0 = vP16_108 :=
  Dense.suffix (start := 108) (count := 12) qP16_120 pP16_108

private noncomputable def vP16_96 : Nat :=
  sevenBlock! P 10765 15 1 6 96 12 vP16_108

private theorem pP16_96 :
    Dense.pack ((P.drop 96).take 12) 10765 15 1 6 vP16_108 = vP16_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_96 : Dense.pack (P.drop 96) 10765 15 1 6 0 = vP16_96 :=
  Dense.suffix (start := 96) (count := 12) qP16_108 pP16_96

private noncomputable def vP16_84 : Nat :=
  sevenBlock! P 10765 15 1 6 84 12 vP16_96

private theorem pP16_84 :
    Dense.pack ((P.drop 84).take 12) 10765 15 1 6 vP16_96 = vP16_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_84 : Dense.pack (P.drop 84) 10765 15 1 6 0 = vP16_84 :=
  Dense.suffix (start := 84) (count := 12) qP16_96 pP16_84

private noncomputable def vP16_72 : Nat :=
  sevenBlock! P 10765 15 1 6 72 12 vP16_84

private theorem pP16_72 :
    Dense.pack ((P.drop 72).take 12) 10765 15 1 6 vP16_84 = vP16_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_72 : Dense.pack (P.drop 72) 10765 15 1 6 0 = vP16_72 :=
  Dense.suffix (start := 72) (count := 12) qP16_84 pP16_72

private noncomputable def vP16_60 : Nat :=
  sevenBlock! P 10765 15 1 6 60 12 vP16_72

private theorem pP16_60 :
    Dense.pack ((P.drop 60).take 12) 10765 15 1 6 vP16_72 = vP16_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_60 : Dense.pack (P.drop 60) 10765 15 1 6 0 = vP16_60 :=
  Dense.suffix (start := 60) (count := 12) qP16_72 pP16_60

private noncomputable def vP16_48 : Nat :=
  sevenBlock! P 10765 15 1 6 48 12 vP16_60

private theorem pP16_48 :
    Dense.pack ((P.drop 48).take 12) 10765 15 1 6 vP16_60 = vP16_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_48 : Dense.pack (P.drop 48) 10765 15 1 6 0 = vP16_48 :=
  Dense.suffix (start := 48) (count := 12) qP16_60 pP16_48

private noncomputable def vP16_36 : Nat :=
  sevenBlock! P 10765 15 1 6 36 12 vP16_48

private theorem pP16_36 :
    Dense.pack ((P.drop 36).take 12) 10765 15 1 6 vP16_48 = vP16_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_36 : Dense.pack (P.drop 36) 10765 15 1 6 0 = vP16_36 :=
  Dense.suffix (start := 36) (count := 12) qP16_48 pP16_36

private noncomputable def vP16_24 : Nat :=
  sevenBlock! P 10765 15 1 6 24 12 vP16_36

private theorem pP16_24 :
    Dense.pack ((P.drop 24).take 12) 10765 15 1 6 vP16_36 = vP16_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_24 : Dense.pack (P.drop 24) 10765 15 1 6 0 = vP16_24 :=
  Dense.suffix (start := 24) (count := 12) qP16_36 pP16_24

private noncomputable def vP16_12 : Nat :=
  sevenBlock! P 10765 15 1 6 12 12 vP16_24

private theorem pP16_12 :
    Dense.pack ((P.drop 12).take 12) 10765 15 1 6 vP16_24 = vP16_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_12 : Dense.pack (P.drop 12) 10765 15 1 6 0 = vP16_12 :=
  Dense.suffix (start := 12) (count := 12) qP16_24 pP16_12

private noncomputable def result16 : Nat :=
  sevenBlock! P 10765 15 1 6 0 12 vP16_12

private theorem pP16_0 :
    Dense.pack (P.take 12) 10765 15 1 6 vP16_12 = result16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP16_0 : Dense.pack P 10765 15 1 6 0 = result16 :=
  Dense.first (count := 12) qP16_12 pP16_0

private noncomputable def vQ16_192 : Nat :=
  sevenBlock! Q 10765 15 1 6 192 3 0

private theorem qQ16_192 : Dense.pack (Q.drop 192) 10765 15 1 6 0 = vQ16_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ16_180 : Nat :=
  sevenBlock! Q 10765 15 1 6 180 12 vQ16_192

private theorem pQ16_180 :
    Dense.pack ((Q.drop 180).take 12) 10765 15 1 6 vQ16_192 = vQ16_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_180 : Dense.pack (Q.drop 180) 10765 15 1 6 0 = vQ16_180 :=
  Dense.suffix (start := 180) (count := 12) qQ16_192 pQ16_180

private noncomputable def vQ16_168 : Nat :=
  sevenBlock! Q 10765 15 1 6 168 12 vQ16_180

private theorem pQ16_168 :
    Dense.pack ((Q.drop 168).take 12) 10765 15 1 6 vQ16_180 = vQ16_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_168 : Dense.pack (Q.drop 168) 10765 15 1 6 0 = vQ16_168 :=
  Dense.suffix (start := 168) (count := 12) qQ16_180 pQ16_168

private noncomputable def vQ16_156 : Nat :=
  sevenBlock! Q 10765 15 1 6 156 12 vQ16_168

private theorem pQ16_156 :
    Dense.pack ((Q.drop 156).take 12) 10765 15 1 6 vQ16_168 = vQ16_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_156 : Dense.pack (Q.drop 156) 10765 15 1 6 0 = vQ16_156 :=
  Dense.suffix (start := 156) (count := 12) qQ16_168 pQ16_156

private noncomputable def vQ16_144 : Nat :=
  sevenBlock! Q 10765 15 1 6 144 12 vQ16_156

private theorem pQ16_144 :
    Dense.pack ((Q.drop 144).take 12) 10765 15 1 6 vQ16_156 = vQ16_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_144 : Dense.pack (Q.drop 144) 10765 15 1 6 0 = vQ16_144 :=
  Dense.suffix (start := 144) (count := 12) qQ16_156 pQ16_144

private noncomputable def vQ16_132 : Nat :=
  sevenBlock! Q 10765 15 1 6 132 12 vQ16_144

private theorem pQ16_132 :
    Dense.pack ((Q.drop 132).take 12) 10765 15 1 6 vQ16_144 = vQ16_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_132 : Dense.pack (Q.drop 132) 10765 15 1 6 0 = vQ16_132 :=
  Dense.suffix (start := 132) (count := 12) qQ16_144 pQ16_132

private noncomputable def vQ16_120 : Nat :=
  sevenBlock! Q 10765 15 1 6 120 12 vQ16_132

private theorem pQ16_120 :
    Dense.pack ((Q.drop 120).take 12) 10765 15 1 6 vQ16_132 = vQ16_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_120 : Dense.pack (Q.drop 120) 10765 15 1 6 0 = vQ16_120 :=
  Dense.suffix (start := 120) (count := 12) qQ16_132 pQ16_120

private noncomputable def vQ16_108 : Nat :=
  sevenBlock! Q 10765 15 1 6 108 12 vQ16_120

private theorem pQ16_108 :
    Dense.pack ((Q.drop 108).take 12) 10765 15 1 6 vQ16_120 = vQ16_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_108 : Dense.pack (Q.drop 108) 10765 15 1 6 0 = vQ16_108 :=
  Dense.suffix (start := 108) (count := 12) qQ16_120 pQ16_108

private noncomputable def vQ16_96 : Nat :=
  sevenBlock! Q 10765 15 1 6 96 12 vQ16_108

private theorem pQ16_96 :
    Dense.pack ((Q.drop 96).take 12) 10765 15 1 6 vQ16_108 = vQ16_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_96 : Dense.pack (Q.drop 96) 10765 15 1 6 0 = vQ16_96 :=
  Dense.suffix (start := 96) (count := 12) qQ16_108 pQ16_96

private noncomputable def vQ16_84 : Nat :=
  sevenBlock! Q 10765 15 1 6 84 12 vQ16_96

private theorem pQ16_84 :
    Dense.pack ((Q.drop 84).take 12) 10765 15 1 6 vQ16_96 = vQ16_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_84 : Dense.pack (Q.drop 84) 10765 15 1 6 0 = vQ16_84 :=
  Dense.suffix (start := 84) (count := 12) qQ16_96 pQ16_84

private noncomputable def vQ16_72 : Nat :=
  sevenBlock! Q 10765 15 1 6 72 12 vQ16_84

private theorem pQ16_72 :
    Dense.pack ((Q.drop 72).take 12) 10765 15 1 6 vQ16_84 = vQ16_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_72 : Dense.pack (Q.drop 72) 10765 15 1 6 0 = vQ16_72 :=
  Dense.suffix (start := 72) (count := 12) qQ16_84 pQ16_72

private noncomputable def vQ16_60 : Nat :=
  sevenBlock! Q 10765 15 1 6 60 12 vQ16_72

private theorem pQ16_60 :
    Dense.pack ((Q.drop 60).take 12) 10765 15 1 6 vQ16_72 = vQ16_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_60 : Dense.pack (Q.drop 60) 10765 15 1 6 0 = vQ16_60 :=
  Dense.suffix (start := 60) (count := 12) qQ16_72 pQ16_60

private noncomputable def vQ16_48 : Nat :=
  sevenBlock! Q 10765 15 1 6 48 12 vQ16_60

private theorem pQ16_48 :
    Dense.pack ((Q.drop 48).take 12) 10765 15 1 6 vQ16_60 = vQ16_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_48 : Dense.pack (Q.drop 48) 10765 15 1 6 0 = vQ16_48 :=
  Dense.suffix (start := 48) (count := 12) qQ16_60 pQ16_48

private noncomputable def vQ16_36 : Nat :=
  sevenBlock! Q 10765 15 1 6 36 12 vQ16_48

private theorem pQ16_36 :
    Dense.pack ((Q.drop 36).take 12) 10765 15 1 6 vQ16_48 = vQ16_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_36 : Dense.pack (Q.drop 36) 10765 15 1 6 0 = vQ16_36 :=
  Dense.suffix (start := 36) (count := 12) qQ16_48 pQ16_36

private noncomputable def vQ16_24 : Nat :=
  sevenBlock! Q 10765 15 1 6 24 12 vQ16_36

private theorem pQ16_24 :
    Dense.pack ((Q.drop 24).take 12) 10765 15 1 6 vQ16_36 = vQ16_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_24 : Dense.pack (Q.drop 24) 10765 15 1 6 0 = vQ16_24 :=
  Dense.suffix (start := 24) (count := 12) qQ16_36 pQ16_24

private noncomputable def vQ16_12 : Nat :=
  sevenBlock! Q 10765 15 1 6 12 12 vQ16_24

private theorem pQ16_12 :
    Dense.pack ((Q.drop 12).take 12) 10765 15 1 6 vQ16_24 = vQ16_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_12 : Dense.pack (Q.drop 12) 10765 15 1 6 0 = vQ16_12 :=
  Dense.suffix (start := 12) (count := 12) qQ16_24 pQ16_12

private theorem pQ16_0 :
    Dense.pack (Q.take 12) 10765 15 1 6 vQ16_12 = result16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ16_0 : Dense.pack Q 10765 15 1 6 0 = result16 :=
  Dense.first (count := 12) qQ16_12 pQ16_0

theorem lightB16 : Dense.widePack P 10765 15 1 6 0 = Dense.widePack Q 10765 15 1 6 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP16_0,qQ16_0]

end Erdos699.Peaks.Eight.Ord0341.P194
