module

public import Erdos699.EightOrd0341Poly194BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 3 for the smaller multiplicities of form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP30_192 : Nat :=
  sevenBlock! P 10765 23 3 0 192 3 0

private theorem qP30_192 : Dense.pack (P.drop 192) 10765 23 3 0 0 = vP30_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP30_184 : Nat :=
  sevenBlock! P 10765 23 3 0 184 8 vP30_192

private theorem pP30_184 :
    Dense.pack ((P.drop 184).take 8) 10765 23 3 0 vP30_192 = vP30_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_184 : Dense.pack (P.drop 184) 10765 23 3 0 0 = vP30_184 :=
  Dense.suffix (start := 184) (count := 8) qP30_192 pP30_184

private noncomputable def vP30_176 : Nat :=
  sevenBlock! P 10765 23 3 0 176 8 vP30_184

private theorem pP30_176 :
    Dense.pack ((P.drop 176).take 8) 10765 23 3 0 vP30_184 = vP30_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_176 : Dense.pack (P.drop 176) 10765 23 3 0 0 = vP30_176 :=
  Dense.suffix (start := 176) (count := 8) qP30_184 pP30_176

private noncomputable def vP30_168 : Nat :=
  sevenBlock! P 10765 23 3 0 168 8 vP30_176

private theorem pP30_168 :
    Dense.pack ((P.drop 168).take 8) 10765 23 3 0 vP30_176 = vP30_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_168 : Dense.pack (P.drop 168) 10765 23 3 0 0 = vP30_168 :=
  Dense.suffix (start := 168) (count := 8) qP30_176 pP30_168

private noncomputable def vP30_160 : Nat :=
  sevenBlock! P 10765 23 3 0 160 8 vP30_168

private theorem pP30_160 :
    Dense.pack ((P.drop 160).take 8) 10765 23 3 0 vP30_168 = vP30_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_160 : Dense.pack (P.drop 160) 10765 23 3 0 0 = vP30_160 :=
  Dense.suffix (start := 160) (count := 8) qP30_168 pP30_160

private noncomputable def vP30_152 : Nat :=
  sevenBlock! P 10765 23 3 0 152 8 vP30_160

private theorem pP30_152 :
    Dense.pack ((P.drop 152).take 8) 10765 23 3 0 vP30_160 = vP30_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_152 : Dense.pack (P.drop 152) 10765 23 3 0 0 = vP30_152 :=
  Dense.suffix (start := 152) (count := 8) qP30_160 pP30_152

private noncomputable def vP30_144 : Nat :=
  sevenBlock! P 10765 23 3 0 144 8 vP30_152

private theorem pP30_144 :
    Dense.pack ((P.drop 144).take 8) 10765 23 3 0 vP30_152 = vP30_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_144 : Dense.pack (P.drop 144) 10765 23 3 0 0 = vP30_144 :=
  Dense.suffix (start := 144) (count := 8) qP30_152 pP30_144

private noncomputable def vP30_136 : Nat :=
  sevenBlock! P 10765 23 3 0 136 8 vP30_144

private theorem pP30_136 :
    Dense.pack ((P.drop 136).take 8) 10765 23 3 0 vP30_144 = vP30_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_136 : Dense.pack (P.drop 136) 10765 23 3 0 0 = vP30_136 :=
  Dense.suffix (start := 136) (count := 8) qP30_144 pP30_136

private noncomputable def vP30_128 : Nat :=
  sevenBlock! P 10765 23 3 0 128 8 vP30_136

private theorem pP30_128 :
    Dense.pack ((P.drop 128).take 8) 10765 23 3 0 vP30_136 = vP30_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_128 : Dense.pack (P.drop 128) 10765 23 3 0 0 = vP30_128 :=
  Dense.suffix (start := 128) (count := 8) qP30_136 pP30_128

private noncomputable def vP30_120 : Nat :=
  sevenBlock! P 10765 23 3 0 120 8 vP30_128

private theorem pP30_120 :
    Dense.pack ((P.drop 120).take 8) 10765 23 3 0 vP30_128 = vP30_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_120 : Dense.pack (P.drop 120) 10765 23 3 0 0 = vP30_120 :=
  Dense.suffix (start := 120) (count := 8) qP30_128 pP30_120

private noncomputable def vP30_112 : Nat :=
  sevenBlock! P 10765 23 3 0 112 8 vP30_120

private theorem pP30_112 :
    Dense.pack ((P.drop 112).take 8) 10765 23 3 0 vP30_120 = vP30_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_112 : Dense.pack (P.drop 112) 10765 23 3 0 0 = vP30_112 :=
  Dense.suffix (start := 112) (count := 8) qP30_120 pP30_112

private noncomputable def vP30_104 : Nat :=
  sevenBlock! P 10765 23 3 0 104 8 vP30_112

private theorem pP30_104 :
    Dense.pack ((P.drop 104).take 8) 10765 23 3 0 vP30_112 = vP30_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_104 : Dense.pack (P.drop 104) 10765 23 3 0 0 = vP30_104 :=
  Dense.suffix (start := 104) (count := 8) qP30_112 pP30_104

private noncomputable def vP30_96 : Nat :=
  sevenBlock! P 10765 23 3 0 96 8 vP30_104

private theorem pP30_96 :
    Dense.pack ((P.drop 96).take 8) 10765 23 3 0 vP30_104 = vP30_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_96 : Dense.pack (P.drop 96) 10765 23 3 0 0 = vP30_96 :=
  Dense.suffix (start := 96) (count := 8) qP30_104 pP30_96

private noncomputable def vP30_88 : Nat :=
  sevenBlock! P 10765 23 3 0 88 8 vP30_96

private theorem pP30_88 :
    Dense.pack ((P.drop 88).take 8) 10765 23 3 0 vP30_96 = vP30_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_88 : Dense.pack (P.drop 88) 10765 23 3 0 0 = vP30_88 :=
  Dense.suffix (start := 88) (count := 8) qP30_96 pP30_88

private noncomputable def vP30_80 : Nat :=
  sevenBlock! P 10765 23 3 0 80 8 vP30_88

private theorem pP30_80 :
    Dense.pack ((P.drop 80).take 8) 10765 23 3 0 vP30_88 = vP30_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_80 : Dense.pack (P.drop 80) 10765 23 3 0 0 = vP30_80 :=
  Dense.suffix (start := 80) (count := 8) qP30_88 pP30_80

private noncomputable def vP30_72 : Nat :=
  sevenBlock! P 10765 23 3 0 72 8 vP30_80

private theorem pP30_72 :
    Dense.pack ((P.drop 72).take 8) 10765 23 3 0 vP30_80 = vP30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_72 : Dense.pack (P.drop 72) 10765 23 3 0 0 = vP30_72 :=
  Dense.suffix (start := 72) (count := 8) qP30_80 pP30_72

private noncomputable def vP30_64 : Nat :=
  sevenBlock! P 10765 23 3 0 64 8 vP30_72

private theorem pP30_64 :
    Dense.pack ((P.drop 64).take 8) 10765 23 3 0 vP30_72 = vP30_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_64 : Dense.pack (P.drop 64) 10765 23 3 0 0 = vP30_64 :=
  Dense.suffix (start := 64) (count := 8) qP30_72 pP30_64

private noncomputable def vP30_56 : Nat :=
  sevenBlock! P 10765 23 3 0 56 8 vP30_64

private theorem pP30_56 :
    Dense.pack ((P.drop 56).take 8) 10765 23 3 0 vP30_64 = vP30_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_56 : Dense.pack (P.drop 56) 10765 23 3 0 0 = vP30_56 :=
  Dense.suffix (start := 56) (count := 8) qP30_64 pP30_56

private noncomputable def vP30_48 : Nat :=
  sevenBlock! P 10765 23 3 0 48 8 vP30_56

private theorem pP30_48 :
    Dense.pack ((P.drop 48).take 8) 10765 23 3 0 vP30_56 = vP30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_48 : Dense.pack (P.drop 48) 10765 23 3 0 0 = vP30_48 :=
  Dense.suffix (start := 48) (count := 8) qP30_56 pP30_48

private noncomputable def vP30_40 : Nat :=
  sevenBlock! P 10765 23 3 0 40 8 vP30_48

private theorem pP30_40 :
    Dense.pack ((P.drop 40).take 8) 10765 23 3 0 vP30_48 = vP30_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_40 : Dense.pack (P.drop 40) 10765 23 3 0 0 = vP30_40 :=
  Dense.suffix (start := 40) (count := 8) qP30_48 pP30_40

private noncomputable def vP30_32 : Nat :=
  sevenBlock! P 10765 23 3 0 32 8 vP30_40

private theorem pP30_32 :
    Dense.pack ((P.drop 32).take 8) 10765 23 3 0 vP30_40 = vP30_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_32 : Dense.pack (P.drop 32) 10765 23 3 0 0 = vP30_32 :=
  Dense.suffix (start := 32) (count := 8) qP30_40 pP30_32

private noncomputable def vP30_24 : Nat :=
  sevenBlock! P 10765 23 3 0 24 8 vP30_32

private theorem pP30_24 :
    Dense.pack ((P.drop 24).take 8) 10765 23 3 0 vP30_32 = vP30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_24 : Dense.pack (P.drop 24) 10765 23 3 0 0 = vP30_24 :=
  Dense.suffix (start := 24) (count := 8) qP30_32 pP30_24

private noncomputable def vP30_16 : Nat :=
  sevenBlock! P 10765 23 3 0 16 8 vP30_24

private theorem pP30_16 :
    Dense.pack ((P.drop 16).take 8) 10765 23 3 0 vP30_24 = vP30_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_16 : Dense.pack (P.drop 16) 10765 23 3 0 0 = vP30_16 :=
  Dense.suffix (start := 16) (count := 8) qP30_24 pP30_16

private noncomputable def vP30_8 : Nat :=
  sevenBlock! P 10765 23 3 0 8 8 vP30_16

private theorem pP30_8 :
    Dense.pack ((P.drop 8).take 8) 10765 23 3 0 vP30_16 = vP30_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_8 : Dense.pack (P.drop 8) 10765 23 3 0 0 = vP30_8 :=
  Dense.suffix (start := 8) (count := 8) qP30_16 pP30_8

private noncomputable def result30 : Nat :=
  sevenBlock! P 10765 23 3 0 0 8 vP30_8

private theorem pP30_0 :
    Dense.pack (P.take 8) 10765 23 3 0 vP30_8 = result30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP30_0 : Dense.pack P 10765 23 3 0 0 = result30 :=
  Dense.first (count := 8) qP30_8 pP30_0

private noncomputable def vQ30_192 : Nat :=
  sevenBlock! Q 10765 23 3 0 192 3 0

private theorem qQ30_192 : Dense.pack (Q.drop 192) 10765 23 3 0 0 = vQ30_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ30_184 : Nat :=
  sevenBlock! Q 10765 23 3 0 184 8 vQ30_192

private theorem pQ30_184 :
    Dense.pack ((Q.drop 184).take 8) 10765 23 3 0 vQ30_192 = vQ30_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_184 : Dense.pack (Q.drop 184) 10765 23 3 0 0 = vQ30_184 :=
  Dense.suffix (start := 184) (count := 8) qQ30_192 pQ30_184

private noncomputable def vQ30_176 : Nat :=
  sevenBlock! Q 10765 23 3 0 176 8 vQ30_184

private theorem pQ30_176 :
    Dense.pack ((Q.drop 176).take 8) 10765 23 3 0 vQ30_184 = vQ30_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_176 : Dense.pack (Q.drop 176) 10765 23 3 0 0 = vQ30_176 :=
  Dense.suffix (start := 176) (count := 8) qQ30_184 pQ30_176

private noncomputable def vQ30_168 : Nat :=
  sevenBlock! Q 10765 23 3 0 168 8 vQ30_176

private theorem pQ30_168 :
    Dense.pack ((Q.drop 168).take 8) 10765 23 3 0 vQ30_176 = vQ30_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_168 : Dense.pack (Q.drop 168) 10765 23 3 0 0 = vQ30_168 :=
  Dense.suffix (start := 168) (count := 8) qQ30_176 pQ30_168

private noncomputable def vQ30_160 : Nat :=
  sevenBlock! Q 10765 23 3 0 160 8 vQ30_168

private theorem pQ30_160 :
    Dense.pack ((Q.drop 160).take 8) 10765 23 3 0 vQ30_168 = vQ30_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_160 : Dense.pack (Q.drop 160) 10765 23 3 0 0 = vQ30_160 :=
  Dense.suffix (start := 160) (count := 8) qQ30_168 pQ30_160

private noncomputable def vQ30_152 : Nat :=
  sevenBlock! Q 10765 23 3 0 152 8 vQ30_160

private theorem pQ30_152 :
    Dense.pack ((Q.drop 152).take 8) 10765 23 3 0 vQ30_160 = vQ30_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_152 : Dense.pack (Q.drop 152) 10765 23 3 0 0 = vQ30_152 :=
  Dense.suffix (start := 152) (count := 8) qQ30_160 pQ30_152

private noncomputable def vQ30_144 : Nat :=
  sevenBlock! Q 10765 23 3 0 144 8 vQ30_152

private theorem pQ30_144 :
    Dense.pack ((Q.drop 144).take 8) 10765 23 3 0 vQ30_152 = vQ30_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_144 : Dense.pack (Q.drop 144) 10765 23 3 0 0 = vQ30_144 :=
  Dense.suffix (start := 144) (count := 8) qQ30_152 pQ30_144

private noncomputable def vQ30_136 : Nat :=
  sevenBlock! Q 10765 23 3 0 136 8 vQ30_144

private theorem pQ30_136 :
    Dense.pack ((Q.drop 136).take 8) 10765 23 3 0 vQ30_144 = vQ30_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_136 : Dense.pack (Q.drop 136) 10765 23 3 0 0 = vQ30_136 :=
  Dense.suffix (start := 136) (count := 8) qQ30_144 pQ30_136

private noncomputable def vQ30_128 : Nat :=
  sevenBlock! Q 10765 23 3 0 128 8 vQ30_136

private theorem pQ30_128 :
    Dense.pack ((Q.drop 128).take 8) 10765 23 3 0 vQ30_136 = vQ30_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_128 : Dense.pack (Q.drop 128) 10765 23 3 0 0 = vQ30_128 :=
  Dense.suffix (start := 128) (count := 8) qQ30_136 pQ30_128

private noncomputable def vQ30_120 : Nat :=
  sevenBlock! Q 10765 23 3 0 120 8 vQ30_128

private theorem pQ30_120 :
    Dense.pack ((Q.drop 120).take 8) 10765 23 3 0 vQ30_128 = vQ30_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_120 : Dense.pack (Q.drop 120) 10765 23 3 0 0 = vQ30_120 :=
  Dense.suffix (start := 120) (count := 8) qQ30_128 pQ30_120

private noncomputable def vQ30_112 : Nat :=
  sevenBlock! Q 10765 23 3 0 112 8 vQ30_120

private theorem pQ30_112 :
    Dense.pack ((Q.drop 112).take 8) 10765 23 3 0 vQ30_120 = vQ30_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_112 : Dense.pack (Q.drop 112) 10765 23 3 0 0 = vQ30_112 :=
  Dense.suffix (start := 112) (count := 8) qQ30_120 pQ30_112

private noncomputable def vQ30_104 : Nat :=
  sevenBlock! Q 10765 23 3 0 104 8 vQ30_112

private theorem pQ30_104 :
    Dense.pack ((Q.drop 104).take 8) 10765 23 3 0 vQ30_112 = vQ30_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_104 : Dense.pack (Q.drop 104) 10765 23 3 0 0 = vQ30_104 :=
  Dense.suffix (start := 104) (count := 8) qQ30_112 pQ30_104

private noncomputable def vQ30_96 : Nat :=
  sevenBlock! Q 10765 23 3 0 96 8 vQ30_104

private theorem pQ30_96 :
    Dense.pack ((Q.drop 96).take 8) 10765 23 3 0 vQ30_104 = vQ30_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_96 : Dense.pack (Q.drop 96) 10765 23 3 0 0 = vQ30_96 :=
  Dense.suffix (start := 96) (count := 8) qQ30_104 pQ30_96

private noncomputable def vQ30_88 : Nat :=
  sevenBlock! Q 10765 23 3 0 88 8 vQ30_96

private theorem pQ30_88 :
    Dense.pack ((Q.drop 88).take 8) 10765 23 3 0 vQ30_96 = vQ30_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_88 : Dense.pack (Q.drop 88) 10765 23 3 0 0 = vQ30_88 :=
  Dense.suffix (start := 88) (count := 8) qQ30_96 pQ30_88

private noncomputable def vQ30_80 : Nat :=
  sevenBlock! Q 10765 23 3 0 80 8 vQ30_88

private theorem pQ30_80 :
    Dense.pack ((Q.drop 80).take 8) 10765 23 3 0 vQ30_88 = vQ30_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_80 : Dense.pack (Q.drop 80) 10765 23 3 0 0 = vQ30_80 :=
  Dense.suffix (start := 80) (count := 8) qQ30_88 pQ30_80

private noncomputable def vQ30_72 : Nat :=
  sevenBlock! Q 10765 23 3 0 72 8 vQ30_80

private theorem pQ30_72 :
    Dense.pack ((Q.drop 72).take 8) 10765 23 3 0 vQ30_80 = vQ30_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_72 : Dense.pack (Q.drop 72) 10765 23 3 0 0 = vQ30_72 :=
  Dense.suffix (start := 72) (count := 8) qQ30_80 pQ30_72

private noncomputable def vQ30_64 : Nat :=
  sevenBlock! Q 10765 23 3 0 64 8 vQ30_72

private theorem pQ30_64 :
    Dense.pack ((Q.drop 64).take 8) 10765 23 3 0 vQ30_72 = vQ30_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_64 : Dense.pack (Q.drop 64) 10765 23 3 0 0 = vQ30_64 :=
  Dense.suffix (start := 64) (count := 8) qQ30_72 pQ30_64

private noncomputable def vQ30_56 : Nat :=
  sevenBlock! Q 10765 23 3 0 56 8 vQ30_64

private theorem pQ30_56 :
    Dense.pack ((Q.drop 56).take 8) 10765 23 3 0 vQ30_64 = vQ30_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_56 : Dense.pack (Q.drop 56) 10765 23 3 0 0 = vQ30_56 :=
  Dense.suffix (start := 56) (count := 8) qQ30_64 pQ30_56

private noncomputable def vQ30_48 : Nat :=
  sevenBlock! Q 10765 23 3 0 48 8 vQ30_56

private theorem pQ30_48 :
    Dense.pack ((Q.drop 48).take 8) 10765 23 3 0 vQ30_56 = vQ30_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_48 : Dense.pack (Q.drop 48) 10765 23 3 0 0 = vQ30_48 :=
  Dense.suffix (start := 48) (count := 8) qQ30_56 pQ30_48

private noncomputable def vQ30_40 : Nat :=
  sevenBlock! Q 10765 23 3 0 40 8 vQ30_48

private theorem pQ30_40 :
    Dense.pack ((Q.drop 40).take 8) 10765 23 3 0 vQ30_48 = vQ30_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_40 : Dense.pack (Q.drop 40) 10765 23 3 0 0 = vQ30_40 :=
  Dense.suffix (start := 40) (count := 8) qQ30_48 pQ30_40

private noncomputable def vQ30_32 : Nat :=
  sevenBlock! Q 10765 23 3 0 32 8 vQ30_40

private theorem pQ30_32 :
    Dense.pack ((Q.drop 32).take 8) 10765 23 3 0 vQ30_40 = vQ30_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_32 : Dense.pack (Q.drop 32) 10765 23 3 0 0 = vQ30_32 :=
  Dense.suffix (start := 32) (count := 8) qQ30_40 pQ30_32

private noncomputable def vQ30_24 : Nat :=
  sevenBlock! Q 10765 23 3 0 24 8 vQ30_32

private theorem pQ30_24 :
    Dense.pack ((Q.drop 24).take 8) 10765 23 3 0 vQ30_32 = vQ30_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_24 : Dense.pack (Q.drop 24) 10765 23 3 0 0 = vQ30_24 :=
  Dense.suffix (start := 24) (count := 8) qQ30_32 pQ30_24

private noncomputable def vQ30_16 : Nat :=
  sevenBlock! Q 10765 23 3 0 16 8 vQ30_24

private theorem pQ30_16 :
    Dense.pack ((Q.drop 16).take 8) 10765 23 3 0 vQ30_24 = vQ30_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_16 : Dense.pack (Q.drop 16) 10765 23 3 0 0 = vQ30_16 :=
  Dense.suffix (start := 16) (count := 8) qQ30_24 pQ30_16

private noncomputable def vQ30_8 : Nat :=
  sevenBlock! Q 10765 23 3 0 8 8 vQ30_16

private theorem pQ30_8 :
    Dense.pack ((Q.drop 8).take 8) 10765 23 3 0 vQ30_16 = vQ30_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_8 : Dense.pack (Q.drop 8) 10765 23 3 0 0 = vQ30_8 :=
  Dense.suffix (start := 8) (count := 8) qQ30_16 pQ30_8

private theorem pQ30_0 :
    Dense.pack (Q.take 8) 10765 23 3 0 vQ30_8 = result30 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ30_0 : Dense.pack Q 10765 23 3 0 0 = result30 :=
  Dense.first (count := 8) qQ30_8 pQ30_0

theorem lightB30 : Dense.widePack P 10765 23 3 0 0 = Dense.widePack Q 10765 23 3 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP30_0,qQ30_0]

private noncomputable def vP31_192 : Nat :=
  sevenBlock! P 10765 19 3 1 192 3 0

private theorem qP31_192 : Dense.pack (P.drop 192) 10765 19 3 1 0 = vP31_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP31_180 : Nat :=
  sevenBlock! P 10765 19 3 1 180 12 vP31_192

private theorem pP31_180 :
    Dense.pack ((P.drop 180).take 12) 10765 19 3 1 vP31_192 = vP31_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_180 : Dense.pack (P.drop 180) 10765 19 3 1 0 = vP31_180 :=
  Dense.suffix (start := 180) (count := 12) qP31_192 pP31_180

private noncomputable def vP31_168 : Nat :=
  sevenBlock! P 10765 19 3 1 168 12 vP31_180

private theorem pP31_168 :
    Dense.pack ((P.drop 168).take 12) 10765 19 3 1 vP31_180 = vP31_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_168 : Dense.pack (P.drop 168) 10765 19 3 1 0 = vP31_168 :=
  Dense.suffix (start := 168) (count := 12) qP31_180 pP31_168

private noncomputable def vP31_156 : Nat :=
  sevenBlock! P 10765 19 3 1 156 12 vP31_168

private theorem pP31_156 :
    Dense.pack ((P.drop 156).take 12) 10765 19 3 1 vP31_168 = vP31_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_156 : Dense.pack (P.drop 156) 10765 19 3 1 0 = vP31_156 :=
  Dense.suffix (start := 156) (count := 12) qP31_168 pP31_156

private noncomputable def vP31_144 : Nat :=
  sevenBlock! P 10765 19 3 1 144 12 vP31_156

private theorem pP31_144 :
    Dense.pack ((P.drop 144).take 12) 10765 19 3 1 vP31_156 = vP31_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_144 : Dense.pack (P.drop 144) 10765 19 3 1 0 = vP31_144 :=
  Dense.suffix (start := 144) (count := 12) qP31_156 pP31_144

private noncomputable def vP31_132 : Nat :=
  sevenBlock! P 10765 19 3 1 132 12 vP31_144

private theorem pP31_132 :
    Dense.pack ((P.drop 132).take 12) 10765 19 3 1 vP31_144 = vP31_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_132 : Dense.pack (P.drop 132) 10765 19 3 1 0 = vP31_132 :=
  Dense.suffix (start := 132) (count := 12) qP31_144 pP31_132

private noncomputable def vP31_120 : Nat :=
  sevenBlock! P 10765 19 3 1 120 12 vP31_132

private theorem pP31_120 :
    Dense.pack ((P.drop 120).take 12) 10765 19 3 1 vP31_132 = vP31_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_120 : Dense.pack (P.drop 120) 10765 19 3 1 0 = vP31_120 :=
  Dense.suffix (start := 120) (count := 12) qP31_132 pP31_120

private noncomputable def vP31_108 : Nat :=
  sevenBlock! P 10765 19 3 1 108 12 vP31_120

private theorem pP31_108 :
    Dense.pack ((P.drop 108).take 12) 10765 19 3 1 vP31_120 = vP31_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_108 : Dense.pack (P.drop 108) 10765 19 3 1 0 = vP31_108 :=
  Dense.suffix (start := 108) (count := 12) qP31_120 pP31_108

private noncomputable def vP31_96 : Nat :=
  sevenBlock! P 10765 19 3 1 96 12 vP31_108

private theorem pP31_96 :
    Dense.pack ((P.drop 96).take 12) 10765 19 3 1 vP31_108 = vP31_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_96 : Dense.pack (P.drop 96) 10765 19 3 1 0 = vP31_96 :=
  Dense.suffix (start := 96) (count := 12) qP31_108 pP31_96

private noncomputable def vP31_84 : Nat :=
  sevenBlock! P 10765 19 3 1 84 12 vP31_96

private theorem pP31_84 :
    Dense.pack ((P.drop 84).take 12) 10765 19 3 1 vP31_96 = vP31_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_84 : Dense.pack (P.drop 84) 10765 19 3 1 0 = vP31_84 :=
  Dense.suffix (start := 84) (count := 12) qP31_96 pP31_84

private noncomputable def vP31_72 : Nat :=
  sevenBlock! P 10765 19 3 1 72 12 vP31_84

private theorem pP31_72 :
    Dense.pack ((P.drop 72).take 12) 10765 19 3 1 vP31_84 = vP31_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_72 : Dense.pack (P.drop 72) 10765 19 3 1 0 = vP31_72 :=
  Dense.suffix (start := 72) (count := 12) qP31_84 pP31_72

private noncomputable def vP31_60 : Nat :=
  sevenBlock! P 10765 19 3 1 60 12 vP31_72

private theorem pP31_60 :
    Dense.pack ((P.drop 60).take 12) 10765 19 3 1 vP31_72 = vP31_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_60 : Dense.pack (P.drop 60) 10765 19 3 1 0 = vP31_60 :=
  Dense.suffix (start := 60) (count := 12) qP31_72 pP31_60

private noncomputable def vP31_48 : Nat :=
  sevenBlock! P 10765 19 3 1 48 12 vP31_60

private theorem pP31_48 :
    Dense.pack ((P.drop 48).take 12) 10765 19 3 1 vP31_60 = vP31_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_48 : Dense.pack (P.drop 48) 10765 19 3 1 0 = vP31_48 :=
  Dense.suffix (start := 48) (count := 12) qP31_60 pP31_48

private noncomputable def vP31_36 : Nat :=
  sevenBlock! P 10765 19 3 1 36 12 vP31_48

private theorem pP31_36 :
    Dense.pack ((P.drop 36).take 12) 10765 19 3 1 vP31_48 = vP31_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_36 : Dense.pack (P.drop 36) 10765 19 3 1 0 = vP31_36 :=
  Dense.suffix (start := 36) (count := 12) qP31_48 pP31_36

private noncomputable def vP31_24 : Nat :=
  sevenBlock! P 10765 19 3 1 24 12 vP31_36

private theorem pP31_24 :
    Dense.pack ((P.drop 24).take 12) 10765 19 3 1 vP31_36 = vP31_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_24 : Dense.pack (P.drop 24) 10765 19 3 1 0 = vP31_24 :=
  Dense.suffix (start := 24) (count := 12) qP31_36 pP31_24

private noncomputable def vP31_12 : Nat :=
  sevenBlock! P 10765 19 3 1 12 12 vP31_24

private theorem pP31_12 :
    Dense.pack ((P.drop 12).take 12) 10765 19 3 1 vP31_24 = vP31_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_12 : Dense.pack (P.drop 12) 10765 19 3 1 0 = vP31_12 :=
  Dense.suffix (start := 12) (count := 12) qP31_24 pP31_12

private noncomputable def result31 : Nat :=
  sevenBlock! P 10765 19 3 1 0 12 vP31_12

private theorem pP31_0 :
    Dense.pack (P.take 12) 10765 19 3 1 vP31_12 = result31 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP31_0 : Dense.pack P 10765 19 3 1 0 = result31 :=
  Dense.first (count := 12) qP31_12 pP31_0

private noncomputable def vQ31_192 : Nat :=
  sevenBlock! Q 10765 19 3 1 192 3 0

private theorem qQ31_192 : Dense.pack (Q.drop 192) 10765 19 3 1 0 = vQ31_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ31_180 : Nat :=
  sevenBlock! Q 10765 19 3 1 180 12 vQ31_192

private theorem pQ31_180 :
    Dense.pack ((Q.drop 180).take 12) 10765 19 3 1 vQ31_192 = vQ31_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_180 : Dense.pack (Q.drop 180) 10765 19 3 1 0 = vQ31_180 :=
  Dense.suffix (start := 180) (count := 12) qQ31_192 pQ31_180

private noncomputable def vQ31_168 : Nat :=
  sevenBlock! Q 10765 19 3 1 168 12 vQ31_180

private theorem pQ31_168 :
    Dense.pack ((Q.drop 168).take 12) 10765 19 3 1 vQ31_180 = vQ31_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_168 : Dense.pack (Q.drop 168) 10765 19 3 1 0 = vQ31_168 :=
  Dense.suffix (start := 168) (count := 12) qQ31_180 pQ31_168

private noncomputable def vQ31_156 : Nat :=
  sevenBlock! Q 10765 19 3 1 156 12 vQ31_168

private theorem pQ31_156 :
    Dense.pack ((Q.drop 156).take 12) 10765 19 3 1 vQ31_168 = vQ31_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_156 : Dense.pack (Q.drop 156) 10765 19 3 1 0 = vQ31_156 :=
  Dense.suffix (start := 156) (count := 12) qQ31_168 pQ31_156

private noncomputable def vQ31_144 : Nat :=
  sevenBlock! Q 10765 19 3 1 144 12 vQ31_156

private theorem pQ31_144 :
    Dense.pack ((Q.drop 144).take 12) 10765 19 3 1 vQ31_156 = vQ31_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_144 : Dense.pack (Q.drop 144) 10765 19 3 1 0 = vQ31_144 :=
  Dense.suffix (start := 144) (count := 12) qQ31_156 pQ31_144

private noncomputable def vQ31_132 : Nat :=
  sevenBlock! Q 10765 19 3 1 132 12 vQ31_144

private theorem pQ31_132 :
    Dense.pack ((Q.drop 132).take 12) 10765 19 3 1 vQ31_144 = vQ31_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_132 : Dense.pack (Q.drop 132) 10765 19 3 1 0 = vQ31_132 :=
  Dense.suffix (start := 132) (count := 12) qQ31_144 pQ31_132

private noncomputable def vQ31_120 : Nat :=
  sevenBlock! Q 10765 19 3 1 120 12 vQ31_132

private theorem pQ31_120 :
    Dense.pack ((Q.drop 120).take 12) 10765 19 3 1 vQ31_132 = vQ31_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_120 : Dense.pack (Q.drop 120) 10765 19 3 1 0 = vQ31_120 :=
  Dense.suffix (start := 120) (count := 12) qQ31_132 pQ31_120

private noncomputable def vQ31_108 : Nat :=
  sevenBlock! Q 10765 19 3 1 108 12 vQ31_120

private theorem pQ31_108 :
    Dense.pack ((Q.drop 108).take 12) 10765 19 3 1 vQ31_120 = vQ31_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_108 : Dense.pack (Q.drop 108) 10765 19 3 1 0 = vQ31_108 :=
  Dense.suffix (start := 108) (count := 12) qQ31_120 pQ31_108

private noncomputable def vQ31_96 : Nat :=
  sevenBlock! Q 10765 19 3 1 96 12 vQ31_108

private theorem pQ31_96 :
    Dense.pack ((Q.drop 96).take 12) 10765 19 3 1 vQ31_108 = vQ31_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_96 : Dense.pack (Q.drop 96) 10765 19 3 1 0 = vQ31_96 :=
  Dense.suffix (start := 96) (count := 12) qQ31_108 pQ31_96

private noncomputable def vQ31_84 : Nat :=
  sevenBlock! Q 10765 19 3 1 84 12 vQ31_96

private theorem pQ31_84 :
    Dense.pack ((Q.drop 84).take 12) 10765 19 3 1 vQ31_96 = vQ31_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_84 : Dense.pack (Q.drop 84) 10765 19 3 1 0 = vQ31_84 :=
  Dense.suffix (start := 84) (count := 12) qQ31_96 pQ31_84

private noncomputable def vQ31_72 : Nat :=
  sevenBlock! Q 10765 19 3 1 72 12 vQ31_84

private theorem pQ31_72 :
    Dense.pack ((Q.drop 72).take 12) 10765 19 3 1 vQ31_84 = vQ31_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_72 : Dense.pack (Q.drop 72) 10765 19 3 1 0 = vQ31_72 :=
  Dense.suffix (start := 72) (count := 12) qQ31_84 pQ31_72

private noncomputable def vQ31_60 : Nat :=
  sevenBlock! Q 10765 19 3 1 60 12 vQ31_72

private theorem pQ31_60 :
    Dense.pack ((Q.drop 60).take 12) 10765 19 3 1 vQ31_72 = vQ31_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_60 : Dense.pack (Q.drop 60) 10765 19 3 1 0 = vQ31_60 :=
  Dense.suffix (start := 60) (count := 12) qQ31_72 pQ31_60

private noncomputable def vQ31_48 : Nat :=
  sevenBlock! Q 10765 19 3 1 48 12 vQ31_60

private theorem pQ31_48 :
    Dense.pack ((Q.drop 48).take 12) 10765 19 3 1 vQ31_60 = vQ31_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_48 : Dense.pack (Q.drop 48) 10765 19 3 1 0 = vQ31_48 :=
  Dense.suffix (start := 48) (count := 12) qQ31_60 pQ31_48

private noncomputable def vQ31_36 : Nat :=
  sevenBlock! Q 10765 19 3 1 36 12 vQ31_48

private theorem pQ31_36 :
    Dense.pack ((Q.drop 36).take 12) 10765 19 3 1 vQ31_48 = vQ31_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_36 : Dense.pack (Q.drop 36) 10765 19 3 1 0 = vQ31_36 :=
  Dense.suffix (start := 36) (count := 12) qQ31_48 pQ31_36

private noncomputable def vQ31_24 : Nat :=
  sevenBlock! Q 10765 19 3 1 24 12 vQ31_36

private theorem pQ31_24 :
    Dense.pack ((Q.drop 24).take 12) 10765 19 3 1 vQ31_36 = vQ31_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_24 : Dense.pack (Q.drop 24) 10765 19 3 1 0 = vQ31_24 :=
  Dense.suffix (start := 24) (count := 12) qQ31_36 pQ31_24

private noncomputable def vQ31_12 : Nat :=
  sevenBlock! Q 10765 19 3 1 12 12 vQ31_24

private theorem pQ31_12 :
    Dense.pack ((Q.drop 12).take 12) 10765 19 3 1 vQ31_24 = vQ31_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_12 : Dense.pack (Q.drop 12) 10765 19 3 1 0 = vQ31_12 :=
  Dense.suffix (start := 12) (count := 12) qQ31_24 pQ31_12

private theorem pQ31_0 :
    Dense.pack (Q.take 12) 10765 19 3 1 vQ31_12 = result31 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ31_0 : Dense.pack Q 10765 19 3 1 0 = result31 :=
  Dense.first (count := 12) qQ31_12 pQ31_0

theorem lightB31 : Dense.widePack P 10765 19 3 1 0 = Dense.widePack Q 10765 19 3 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP31_0,qQ31_0]

end Erdos699.Peaks.Eight.Ord0341.P194
