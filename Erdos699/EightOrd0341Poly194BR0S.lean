module

public import Erdos699.EightOrd0341Poly194BData
public import Erdos699.SevenJetChunks
public import Erdos699.SevenJetDenseWide

/-!
# Signed Taylor checks at first coordinate 0 for the smaller multiplicities of form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194
open Erdos699.Seven.Jet

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

private noncomputable def vP00_192 : Nat :=
  sevenBlock! P 10765 21 0 0 192 3 0

private theorem qP00_192 : Dense.pack (P.drop 192) 10765 21 0 0 0 = vP00_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP00_180 : Nat :=
  sevenBlock! P 10765 21 0 0 180 12 vP00_192

private theorem pP00_180 :
    Dense.pack ((P.drop 180).take 12) 10765 21 0 0 vP00_192 = vP00_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_180 : Dense.pack (P.drop 180) 10765 21 0 0 0 = vP00_180 :=
  Dense.suffix (start := 180) (count := 12) qP00_192 pP00_180

private noncomputable def vP00_168 : Nat :=
  sevenBlock! P 10765 21 0 0 168 12 vP00_180

private theorem pP00_168 :
    Dense.pack ((P.drop 168).take 12) 10765 21 0 0 vP00_180 = vP00_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_168 : Dense.pack (P.drop 168) 10765 21 0 0 0 = vP00_168 :=
  Dense.suffix (start := 168) (count := 12) qP00_180 pP00_168

private noncomputable def vP00_156 : Nat :=
  sevenBlock! P 10765 21 0 0 156 12 vP00_168

private theorem pP00_156 :
    Dense.pack ((P.drop 156).take 12) 10765 21 0 0 vP00_168 = vP00_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_156 : Dense.pack (P.drop 156) 10765 21 0 0 0 = vP00_156 :=
  Dense.suffix (start := 156) (count := 12) qP00_168 pP00_156

private noncomputable def vP00_144 : Nat :=
  sevenBlock! P 10765 21 0 0 144 12 vP00_156

private theorem pP00_144 :
    Dense.pack ((P.drop 144).take 12) 10765 21 0 0 vP00_156 = vP00_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_144 : Dense.pack (P.drop 144) 10765 21 0 0 0 = vP00_144 :=
  Dense.suffix (start := 144) (count := 12) qP00_156 pP00_144

private noncomputable def vP00_132 : Nat :=
  sevenBlock! P 10765 21 0 0 132 12 vP00_144

private theorem pP00_132 :
    Dense.pack ((P.drop 132).take 12) 10765 21 0 0 vP00_144 = vP00_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_132 : Dense.pack (P.drop 132) 10765 21 0 0 0 = vP00_132 :=
  Dense.suffix (start := 132) (count := 12) qP00_144 pP00_132

private noncomputable def vP00_120 : Nat :=
  sevenBlock! P 10765 21 0 0 120 12 vP00_132

private theorem pP00_120 :
    Dense.pack ((P.drop 120).take 12) 10765 21 0 0 vP00_132 = vP00_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_120 : Dense.pack (P.drop 120) 10765 21 0 0 0 = vP00_120 :=
  Dense.suffix (start := 120) (count := 12) qP00_132 pP00_120

private noncomputable def vP00_108 : Nat :=
  sevenBlock! P 10765 21 0 0 108 12 vP00_120

private theorem pP00_108 :
    Dense.pack ((P.drop 108).take 12) 10765 21 0 0 vP00_120 = vP00_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_108 : Dense.pack (P.drop 108) 10765 21 0 0 0 = vP00_108 :=
  Dense.suffix (start := 108) (count := 12) qP00_120 pP00_108

private noncomputable def vP00_96 : Nat :=
  sevenBlock! P 10765 21 0 0 96 12 vP00_108

private theorem pP00_96 :
    Dense.pack ((P.drop 96).take 12) 10765 21 0 0 vP00_108 = vP00_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_96 : Dense.pack (P.drop 96) 10765 21 0 0 0 = vP00_96 :=
  Dense.suffix (start := 96) (count := 12) qP00_108 pP00_96

private noncomputable def vP00_84 : Nat :=
  sevenBlock! P 10765 21 0 0 84 12 vP00_96

private theorem pP00_84 :
    Dense.pack ((P.drop 84).take 12) 10765 21 0 0 vP00_96 = vP00_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_84 : Dense.pack (P.drop 84) 10765 21 0 0 0 = vP00_84 :=
  Dense.suffix (start := 84) (count := 12) qP00_96 pP00_84

private noncomputable def vP00_72 : Nat :=
  sevenBlock! P 10765 21 0 0 72 12 vP00_84

private theorem pP00_72 :
    Dense.pack ((P.drop 72).take 12) 10765 21 0 0 vP00_84 = vP00_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_72 : Dense.pack (P.drop 72) 10765 21 0 0 0 = vP00_72 :=
  Dense.suffix (start := 72) (count := 12) qP00_84 pP00_72

private noncomputable def vP00_60 : Nat :=
  sevenBlock! P 10765 21 0 0 60 12 vP00_72

private theorem pP00_60 :
    Dense.pack ((P.drop 60).take 12) 10765 21 0 0 vP00_72 = vP00_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_60 : Dense.pack (P.drop 60) 10765 21 0 0 0 = vP00_60 :=
  Dense.suffix (start := 60) (count := 12) qP00_72 pP00_60

private noncomputable def vP00_48 : Nat :=
  sevenBlock! P 10765 21 0 0 48 12 vP00_60

private theorem pP00_48 :
    Dense.pack ((P.drop 48).take 12) 10765 21 0 0 vP00_60 = vP00_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_48 : Dense.pack (P.drop 48) 10765 21 0 0 0 = vP00_48 :=
  Dense.suffix (start := 48) (count := 12) qP00_60 pP00_48

private noncomputable def vP00_36 : Nat :=
  sevenBlock! P 10765 21 0 0 36 12 vP00_48

private theorem pP00_36 :
    Dense.pack ((P.drop 36).take 12) 10765 21 0 0 vP00_48 = vP00_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_36 : Dense.pack (P.drop 36) 10765 21 0 0 0 = vP00_36 :=
  Dense.suffix (start := 36) (count := 12) qP00_48 pP00_36

private noncomputable def vP00_24 : Nat :=
  sevenBlock! P 10765 21 0 0 24 12 vP00_36

private theorem pP00_24 :
    Dense.pack ((P.drop 24).take 12) 10765 21 0 0 vP00_36 = vP00_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_24 : Dense.pack (P.drop 24) 10765 21 0 0 0 = vP00_24 :=
  Dense.suffix (start := 24) (count := 12) qP00_36 pP00_24

private noncomputable def vP00_12 : Nat :=
  sevenBlock! P 10765 21 0 0 12 12 vP00_24

private theorem pP00_12 :
    Dense.pack ((P.drop 12).take 12) 10765 21 0 0 vP00_24 = vP00_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_12 : Dense.pack (P.drop 12) 10765 21 0 0 0 = vP00_12 :=
  Dense.suffix (start := 12) (count := 12) qP00_24 pP00_12

private noncomputable def result00 : Nat :=
  sevenBlock! P 10765 21 0 0 0 12 vP00_12

private theorem pP00_0 :
    Dense.pack (P.take 12) 10765 21 0 0 vP00_12 = result00 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP00_0 : Dense.pack P 10765 21 0 0 0 = result00 :=
  Dense.first (count := 12) qP00_12 pP00_0

private noncomputable def vQ00_192 : Nat :=
  sevenBlock! Q 10765 21 0 0 192 3 0

private theorem qQ00_192 : Dense.pack (Q.drop 192) 10765 21 0 0 0 = vQ00_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ00_180 : Nat :=
  sevenBlock! Q 10765 21 0 0 180 12 vQ00_192

private theorem pQ00_180 :
    Dense.pack ((Q.drop 180).take 12) 10765 21 0 0 vQ00_192 = vQ00_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_180 : Dense.pack (Q.drop 180) 10765 21 0 0 0 = vQ00_180 :=
  Dense.suffix (start := 180) (count := 12) qQ00_192 pQ00_180

private noncomputable def vQ00_168 : Nat :=
  sevenBlock! Q 10765 21 0 0 168 12 vQ00_180

private theorem pQ00_168 :
    Dense.pack ((Q.drop 168).take 12) 10765 21 0 0 vQ00_180 = vQ00_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_168 : Dense.pack (Q.drop 168) 10765 21 0 0 0 = vQ00_168 :=
  Dense.suffix (start := 168) (count := 12) qQ00_180 pQ00_168

private noncomputable def vQ00_156 : Nat :=
  sevenBlock! Q 10765 21 0 0 156 12 vQ00_168

private theorem pQ00_156 :
    Dense.pack ((Q.drop 156).take 12) 10765 21 0 0 vQ00_168 = vQ00_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_156 : Dense.pack (Q.drop 156) 10765 21 0 0 0 = vQ00_156 :=
  Dense.suffix (start := 156) (count := 12) qQ00_168 pQ00_156

private noncomputable def vQ00_144 : Nat :=
  sevenBlock! Q 10765 21 0 0 144 12 vQ00_156

private theorem pQ00_144 :
    Dense.pack ((Q.drop 144).take 12) 10765 21 0 0 vQ00_156 = vQ00_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_144 : Dense.pack (Q.drop 144) 10765 21 0 0 0 = vQ00_144 :=
  Dense.suffix (start := 144) (count := 12) qQ00_156 pQ00_144

private noncomputable def vQ00_132 : Nat :=
  sevenBlock! Q 10765 21 0 0 132 12 vQ00_144

private theorem pQ00_132 :
    Dense.pack ((Q.drop 132).take 12) 10765 21 0 0 vQ00_144 = vQ00_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_132 : Dense.pack (Q.drop 132) 10765 21 0 0 0 = vQ00_132 :=
  Dense.suffix (start := 132) (count := 12) qQ00_144 pQ00_132

private noncomputable def vQ00_120 : Nat :=
  sevenBlock! Q 10765 21 0 0 120 12 vQ00_132

private theorem pQ00_120 :
    Dense.pack ((Q.drop 120).take 12) 10765 21 0 0 vQ00_132 = vQ00_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_120 : Dense.pack (Q.drop 120) 10765 21 0 0 0 = vQ00_120 :=
  Dense.suffix (start := 120) (count := 12) qQ00_132 pQ00_120

private noncomputable def vQ00_108 : Nat :=
  sevenBlock! Q 10765 21 0 0 108 12 vQ00_120

private theorem pQ00_108 :
    Dense.pack ((Q.drop 108).take 12) 10765 21 0 0 vQ00_120 = vQ00_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_108 : Dense.pack (Q.drop 108) 10765 21 0 0 0 = vQ00_108 :=
  Dense.suffix (start := 108) (count := 12) qQ00_120 pQ00_108

private noncomputable def vQ00_96 : Nat :=
  sevenBlock! Q 10765 21 0 0 96 12 vQ00_108

private theorem pQ00_96 :
    Dense.pack ((Q.drop 96).take 12) 10765 21 0 0 vQ00_108 = vQ00_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_96 : Dense.pack (Q.drop 96) 10765 21 0 0 0 = vQ00_96 :=
  Dense.suffix (start := 96) (count := 12) qQ00_108 pQ00_96

private noncomputable def vQ00_84 : Nat :=
  sevenBlock! Q 10765 21 0 0 84 12 vQ00_96

private theorem pQ00_84 :
    Dense.pack ((Q.drop 84).take 12) 10765 21 0 0 vQ00_96 = vQ00_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_84 : Dense.pack (Q.drop 84) 10765 21 0 0 0 = vQ00_84 :=
  Dense.suffix (start := 84) (count := 12) qQ00_96 pQ00_84

private noncomputable def vQ00_72 : Nat :=
  sevenBlock! Q 10765 21 0 0 72 12 vQ00_84

private theorem pQ00_72 :
    Dense.pack ((Q.drop 72).take 12) 10765 21 0 0 vQ00_84 = vQ00_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_72 : Dense.pack (Q.drop 72) 10765 21 0 0 0 = vQ00_72 :=
  Dense.suffix (start := 72) (count := 12) qQ00_84 pQ00_72

private noncomputable def vQ00_60 : Nat :=
  sevenBlock! Q 10765 21 0 0 60 12 vQ00_72

private theorem pQ00_60 :
    Dense.pack ((Q.drop 60).take 12) 10765 21 0 0 vQ00_72 = vQ00_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_60 : Dense.pack (Q.drop 60) 10765 21 0 0 0 = vQ00_60 :=
  Dense.suffix (start := 60) (count := 12) qQ00_72 pQ00_60

private noncomputable def vQ00_48 : Nat :=
  sevenBlock! Q 10765 21 0 0 48 12 vQ00_60

private theorem pQ00_48 :
    Dense.pack ((Q.drop 48).take 12) 10765 21 0 0 vQ00_60 = vQ00_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_48 : Dense.pack (Q.drop 48) 10765 21 0 0 0 = vQ00_48 :=
  Dense.suffix (start := 48) (count := 12) qQ00_60 pQ00_48

private noncomputable def vQ00_36 : Nat :=
  sevenBlock! Q 10765 21 0 0 36 12 vQ00_48

private theorem pQ00_36 :
    Dense.pack ((Q.drop 36).take 12) 10765 21 0 0 vQ00_48 = vQ00_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_36 : Dense.pack (Q.drop 36) 10765 21 0 0 0 = vQ00_36 :=
  Dense.suffix (start := 36) (count := 12) qQ00_48 pQ00_36

private noncomputable def vQ00_24 : Nat :=
  sevenBlock! Q 10765 21 0 0 24 12 vQ00_36

private theorem pQ00_24 :
    Dense.pack ((Q.drop 24).take 12) 10765 21 0 0 vQ00_36 = vQ00_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_24 : Dense.pack (Q.drop 24) 10765 21 0 0 0 = vQ00_24 :=
  Dense.suffix (start := 24) (count := 12) qQ00_36 pQ00_24

private noncomputable def vQ00_12 : Nat :=
  sevenBlock! Q 10765 21 0 0 12 12 vQ00_24

private theorem pQ00_12 :
    Dense.pack ((Q.drop 12).take 12) 10765 21 0 0 vQ00_24 = vQ00_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_12 : Dense.pack (Q.drop 12) 10765 21 0 0 0 = vQ00_12 :=
  Dense.suffix (start := 12) (count := 12) qQ00_24 pQ00_12

private theorem pQ00_0 :
    Dense.pack (Q.take 12) 10765 21 0 0 vQ00_12 = result00 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ00_0 : Dense.pack Q 10765 21 0 0 0 = result00 :=
  Dense.first (count := 12) qQ00_12 pQ00_0

theorem lightB00 : Dense.widePack P 10765 21 0 0 0 = Dense.widePack Q 10765 21 0 0 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP00_0,qQ00_0]

private noncomputable def vP01_192 : Nat :=
  sevenBlock! P 10765 33 0 1 192 3 0

private theorem qP01_192 : Dense.pack (P.drop 192) 10765 33 0 1 0 = vP01_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP01_184 : Nat :=
  sevenBlock! P 10765 33 0 1 184 8 vP01_192

private theorem pP01_184 :
    Dense.pack ((P.drop 184).take 8) 10765 33 0 1 vP01_192 = vP01_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_184 : Dense.pack (P.drop 184) 10765 33 0 1 0 = vP01_184 :=
  Dense.suffix (start := 184) (count := 8) qP01_192 pP01_184

private noncomputable def vP01_176 : Nat :=
  sevenBlock! P 10765 33 0 1 176 8 vP01_184

private theorem pP01_176 :
    Dense.pack ((P.drop 176).take 8) 10765 33 0 1 vP01_184 = vP01_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_176 : Dense.pack (P.drop 176) 10765 33 0 1 0 = vP01_176 :=
  Dense.suffix (start := 176) (count := 8) qP01_184 pP01_176

private noncomputable def vP01_168 : Nat :=
  sevenBlock! P 10765 33 0 1 168 8 vP01_176

private theorem pP01_168 :
    Dense.pack ((P.drop 168).take 8) 10765 33 0 1 vP01_176 = vP01_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_168 : Dense.pack (P.drop 168) 10765 33 0 1 0 = vP01_168 :=
  Dense.suffix (start := 168) (count := 8) qP01_176 pP01_168

private noncomputable def vP01_160 : Nat :=
  sevenBlock! P 10765 33 0 1 160 8 vP01_168

private theorem pP01_160 :
    Dense.pack ((P.drop 160).take 8) 10765 33 0 1 vP01_168 = vP01_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_160 : Dense.pack (P.drop 160) 10765 33 0 1 0 = vP01_160 :=
  Dense.suffix (start := 160) (count := 8) qP01_168 pP01_160

private noncomputable def vP01_152 : Nat :=
  sevenBlock! P 10765 33 0 1 152 8 vP01_160

private theorem pP01_152 :
    Dense.pack ((P.drop 152).take 8) 10765 33 0 1 vP01_160 = vP01_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_152 : Dense.pack (P.drop 152) 10765 33 0 1 0 = vP01_152 :=
  Dense.suffix (start := 152) (count := 8) qP01_160 pP01_152

private noncomputable def vP01_144 : Nat :=
  sevenBlock! P 10765 33 0 1 144 8 vP01_152

private theorem pP01_144 :
    Dense.pack ((P.drop 144).take 8) 10765 33 0 1 vP01_152 = vP01_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_144 : Dense.pack (P.drop 144) 10765 33 0 1 0 = vP01_144 :=
  Dense.suffix (start := 144) (count := 8) qP01_152 pP01_144

private noncomputable def vP01_136 : Nat :=
  sevenBlock! P 10765 33 0 1 136 8 vP01_144

private theorem pP01_136 :
    Dense.pack ((P.drop 136).take 8) 10765 33 0 1 vP01_144 = vP01_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_136 : Dense.pack (P.drop 136) 10765 33 0 1 0 = vP01_136 :=
  Dense.suffix (start := 136) (count := 8) qP01_144 pP01_136

private noncomputable def vP01_128 : Nat :=
  sevenBlock! P 10765 33 0 1 128 8 vP01_136

private theorem pP01_128 :
    Dense.pack ((P.drop 128).take 8) 10765 33 0 1 vP01_136 = vP01_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_128 : Dense.pack (P.drop 128) 10765 33 0 1 0 = vP01_128 :=
  Dense.suffix (start := 128) (count := 8) qP01_136 pP01_128

private noncomputable def vP01_120 : Nat :=
  sevenBlock! P 10765 33 0 1 120 8 vP01_128

private theorem pP01_120 :
    Dense.pack ((P.drop 120).take 8) 10765 33 0 1 vP01_128 = vP01_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_120 : Dense.pack (P.drop 120) 10765 33 0 1 0 = vP01_120 :=
  Dense.suffix (start := 120) (count := 8) qP01_128 pP01_120

private noncomputable def vP01_112 : Nat :=
  sevenBlock! P 10765 33 0 1 112 8 vP01_120

private theorem pP01_112 :
    Dense.pack ((P.drop 112).take 8) 10765 33 0 1 vP01_120 = vP01_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_112 : Dense.pack (P.drop 112) 10765 33 0 1 0 = vP01_112 :=
  Dense.suffix (start := 112) (count := 8) qP01_120 pP01_112

private noncomputable def vP01_104 : Nat :=
  sevenBlock! P 10765 33 0 1 104 8 vP01_112

private theorem pP01_104 :
    Dense.pack ((P.drop 104).take 8) 10765 33 0 1 vP01_112 = vP01_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_104 : Dense.pack (P.drop 104) 10765 33 0 1 0 = vP01_104 :=
  Dense.suffix (start := 104) (count := 8) qP01_112 pP01_104

private noncomputable def vP01_96 : Nat :=
  sevenBlock! P 10765 33 0 1 96 8 vP01_104

private theorem pP01_96 :
    Dense.pack ((P.drop 96).take 8) 10765 33 0 1 vP01_104 = vP01_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_96 : Dense.pack (P.drop 96) 10765 33 0 1 0 = vP01_96 :=
  Dense.suffix (start := 96) (count := 8) qP01_104 pP01_96

private noncomputable def vP01_88 : Nat :=
  sevenBlock! P 10765 33 0 1 88 8 vP01_96

private theorem pP01_88 :
    Dense.pack ((P.drop 88).take 8) 10765 33 0 1 vP01_96 = vP01_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_88 : Dense.pack (P.drop 88) 10765 33 0 1 0 = vP01_88 :=
  Dense.suffix (start := 88) (count := 8) qP01_96 pP01_88

private noncomputable def vP01_80 : Nat :=
  sevenBlock! P 10765 33 0 1 80 8 vP01_88

private theorem pP01_80 :
    Dense.pack ((P.drop 80).take 8) 10765 33 0 1 vP01_88 = vP01_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_80 : Dense.pack (P.drop 80) 10765 33 0 1 0 = vP01_80 :=
  Dense.suffix (start := 80) (count := 8) qP01_88 pP01_80

private noncomputable def vP01_72 : Nat :=
  sevenBlock! P 10765 33 0 1 72 8 vP01_80

private theorem pP01_72 :
    Dense.pack ((P.drop 72).take 8) 10765 33 0 1 vP01_80 = vP01_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_72 : Dense.pack (P.drop 72) 10765 33 0 1 0 = vP01_72 :=
  Dense.suffix (start := 72) (count := 8) qP01_80 pP01_72

private noncomputable def vP01_64 : Nat :=
  sevenBlock! P 10765 33 0 1 64 8 vP01_72

private theorem pP01_64 :
    Dense.pack ((P.drop 64).take 8) 10765 33 0 1 vP01_72 = vP01_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_64 : Dense.pack (P.drop 64) 10765 33 0 1 0 = vP01_64 :=
  Dense.suffix (start := 64) (count := 8) qP01_72 pP01_64

private noncomputable def vP01_56 : Nat :=
  sevenBlock! P 10765 33 0 1 56 8 vP01_64

private theorem pP01_56 :
    Dense.pack ((P.drop 56).take 8) 10765 33 0 1 vP01_64 = vP01_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_56 : Dense.pack (P.drop 56) 10765 33 0 1 0 = vP01_56 :=
  Dense.suffix (start := 56) (count := 8) qP01_64 pP01_56

private noncomputable def vP01_48 : Nat :=
  sevenBlock! P 10765 33 0 1 48 8 vP01_56

private theorem pP01_48 :
    Dense.pack ((P.drop 48).take 8) 10765 33 0 1 vP01_56 = vP01_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_48 : Dense.pack (P.drop 48) 10765 33 0 1 0 = vP01_48 :=
  Dense.suffix (start := 48) (count := 8) qP01_56 pP01_48

private noncomputable def vP01_40 : Nat :=
  sevenBlock! P 10765 33 0 1 40 8 vP01_48

private theorem pP01_40 :
    Dense.pack ((P.drop 40).take 8) 10765 33 0 1 vP01_48 = vP01_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_40 : Dense.pack (P.drop 40) 10765 33 0 1 0 = vP01_40 :=
  Dense.suffix (start := 40) (count := 8) qP01_48 pP01_40

private noncomputable def vP01_32 : Nat :=
  sevenBlock! P 10765 33 0 1 32 8 vP01_40

private theorem pP01_32 :
    Dense.pack ((P.drop 32).take 8) 10765 33 0 1 vP01_40 = vP01_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_32 : Dense.pack (P.drop 32) 10765 33 0 1 0 = vP01_32 :=
  Dense.suffix (start := 32) (count := 8) qP01_40 pP01_32

private noncomputable def vP01_24 : Nat :=
  sevenBlock! P 10765 33 0 1 24 8 vP01_32

private theorem pP01_24 :
    Dense.pack ((P.drop 24).take 8) 10765 33 0 1 vP01_32 = vP01_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_24 : Dense.pack (P.drop 24) 10765 33 0 1 0 = vP01_24 :=
  Dense.suffix (start := 24) (count := 8) qP01_32 pP01_24

private noncomputable def vP01_16 : Nat :=
  sevenBlock! P 10765 33 0 1 16 8 vP01_24

private theorem pP01_16 :
    Dense.pack ((P.drop 16).take 8) 10765 33 0 1 vP01_24 = vP01_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_16 : Dense.pack (P.drop 16) 10765 33 0 1 0 = vP01_16 :=
  Dense.suffix (start := 16) (count := 8) qP01_24 pP01_16

private noncomputable def vP01_8 : Nat :=
  sevenBlock! P 10765 33 0 1 8 8 vP01_16

private theorem pP01_8 :
    Dense.pack ((P.drop 8).take 8) 10765 33 0 1 vP01_16 = vP01_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_8 : Dense.pack (P.drop 8) 10765 33 0 1 0 = vP01_8 :=
  Dense.suffix (start := 8) (count := 8) qP01_16 pP01_8

private noncomputable def result01 : Nat :=
  sevenBlock! P 10765 33 0 1 0 8 vP01_8

private theorem pP01_0 :
    Dense.pack (P.take 8) 10765 33 0 1 vP01_8 = result01 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP01_0 : Dense.pack P 10765 33 0 1 0 = result01 :=
  Dense.first (count := 8) qP01_8 pP01_0

private noncomputable def vQ01_192 : Nat :=
  sevenBlock! Q 10765 33 0 1 192 3 0

private theorem qQ01_192 : Dense.pack (Q.drop 192) 10765 33 0 1 0 = vQ01_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ01_184 : Nat :=
  sevenBlock! Q 10765 33 0 1 184 8 vQ01_192

private theorem pQ01_184 :
    Dense.pack ((Q.drop 184).take 8) 10765 33 0 1 vQ01_192 = vQ01_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_184 : Dense.pack (Q.drop 184) 10765 33 0 1 0 = vQ01_184 :=
  Dense.suffix (start := 184) (count := 8) qQ01_192 pQ01_184

private noncomputable def vQ01_176 : Nat :=
  sevenBlock! Q 10765 33 0 1 176 8 vQ01_184

private theorem pQ01_176 :
    Dense.pack ((Q.drop 176).take 8) 10765 33 0 1 vQ01_184 = vQ01_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_176 : Dense.pack (Q.drop 176) 10765 33 0 1 0 = vQ01_176 :=
  Dense.suffix (start := 176) (count := 8) qQ01_184 pQ01_176

private noncomputable def vQ01_168 : Nat :=
  sevenBlock! Q 10765 33 0 1 168 8 vQ01_176

private theorem pQ01_168 :
    Dense.pack ((Q.drop 168).take 8) 10765 33 0 1 vQ01_176 = vQ01_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_168 : Dense.pack (Q.drop 168) 10765 33 0 1 0 = vQ01_168 :=
  Dense.suffix (start := 168) (count := 8) qQ01_176 pQ01_168

private noncomputable def vQ01_160 : Nat :=
  sevenBlock! Q 10765 33 0 1 160 8 vQ01_168

private theorem pQ01_160 :
    Dense.pack ((Q.drop 160).take 8) 10765 33 0 1 vQ01_168 = vQ01_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_160 : Dense.pack (Q.drop 160) 10765 33 0 1 0 = vQ01_160 :=
  Dense.suffix (start := 160) (count := 8) qQ01_168 pQ01_160

private noncomputable def vQ01_152 : Nat :=
  sevenBlock! Q 10765 33 0 1 152 8 vQ01_160

private theorem pQ01_152 :
    Dense.pack ((Q.drop 152).take 8) 10765 33 0 1 vQ01_160 = vQ01_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_152 : Dense.pack (Q.drop 152) 10765 33 0 1 0 = vQ01_152 :=
  Dense.suffix (start := 152) (count := 8) qQ01_160 pQ01_152

private noncomputable def vQ01_144 : Nat :=
  sevenBlock! Q 10765 33 0 1 144 8 vQ01_152

private theorem pQ01_144 :
    Dense.pack ((Q.drop 144).take 8) 10765 33 0 1 vQ01_152 = vQ01_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_144 : Dense.pack (Q.drop 144) 10765 33 0 1 0 = vQ01_144 :=
  Dense.suffix (start := 144) (count := 8) qQ01_152 pQ01_144

private noncomputable def vQ01_136 : Nat :=
  sevenBlock! Q 10765 33 0 1 136 8 vQ01_144

private theorem pQ01_136 :
    Dense.pack ((Q.drop 136).take 8) 10765 33 0 1 vQ01_144 = vQ01_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_136 : Dense.pack (Q.drop 136) 10765 33 0 1 0 = vQ01_136 :=
  Dense.suffix (start := 136) (count := 8) qQ01_144 pQ01_136

private noncomputable def vQ01_128 : Nat :=
  sevenBlock! Q 10765 33 0 1 128 8 vQ01_136

private theorem pQ01_128 :
    Dense.pack ((Q.drop 128).take 8) 10765 33 0 1 vQ01_136 = vQ01_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_128 : Dense.pack (Q.drop 128) 10765 33 0 1 0 = vQ01_128 :=
  Dense.suffix (start := 128) (count := 8) qQ01_136 pQ01_128

private noncomputable def vQ01_120 : Nat :=
  sevenBlock! Q 10765 33 0 1 120 8 vQ01_128

private theorem pQ01_120 :
    Dense.pack ((Q.drop 120).take 8) 10765 33 0 1 vQ01_128 = vQ01_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_120 : Dense.pack (Q.drop 120) 10765 33 0 1 0 = vQ01_120 :=
  Dense.suffix (start := 120) (count := 8) qQ01_128 pQ01_120

private noncomputable def vQ01_112 : Nat :=
  sevenBlock! Q 10765 33 0 1 112 8 vQ01_120

private theorem pQ01_112 :
    Dense.pack ((Q.drop 112).take 8) 10765 33 0 1 vQ01_120 = vQ01_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_112 : Dense.pack (Q.drop 112) 10765 33 0 1 0 = vQ01_112 :=
  Dense.suffix (start := 112) (count := 8) qQ01_120 pQ01_112

private noncomputable def vQ01_104 : Nat :=
  sevenBlock! Q 10765 33 0 1 104 8 vQ01_112

private theorem pQ01_104 :
    Dense.pack ((Q.drop 104).take 8) 10765 33 0 1 vQ01_112 = vQ01_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_104 : Dense.pack (Q.drop 104) 10765 33 0 1 0 = vQ01_104 :=
  Dense.suffix (start := 104) (count := 8) qQ01_112 pQ01_104

private noncomputable def vQ01_96 : Nat :=
  sevenBlock! Q 10765 33 0 1 96 8 vQ01_104

private theorem pQ01_96 :
    Dense.pack ((Q.drop 96).take 8) 10765 33 0 1 vQ01_104 = vQ01_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_96 : Dense.pack (Q.drop 96) 10765 33 0 1 0 = vQ01_96 :=
  Dense.suffix (start := 96) (count := 8) qQ01_104 pQ01_96

private noncomputable def vQ01_88 : Nat :=
  sevenBlock! Q 10765 33 0 1 88 8 vQ01_96

private theorem pQ01_88 :
    Dense.pack ((Q.drop 88).take 8) 10765 33 0 1 vQ01_96 = vQ01_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_88 : Dense.pack (Q.drop 88) 10765 33 0 1 0 = vQ01_88 :=
  Dense.suffix (start := 88) (count := 8) qQ01_96 pQ01_88

private noncomputable def vQ01_80 : Nat :=
  sevenBlock! Q 10765 33 0 1 80 8 vQ01_88

private theorem pQ01_80 :
    Dense.pack ((Q.drop 80).take 8) 10765 33 0 1 vQ01_88 = vQ01_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_80 : Dense.pack (Q.drop 80) 10765 33 0 1 0 = vQ01_80 :=
  Dense.suffix (start := 80) (count := 8) qQ01_88 pQ01_80

private noncomputable def vQ01_72 : Nat :=
  sevenBlock! Q 10765 33 0 1 72 8 vQ01_80

private theorem pQ01_72 :
    Dense.pack ((Q.drop 72).take 8) 10765 33 0 1 vQ01_80 = vQ01_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_72 : Dense.pack (Q.drop 72) 10765 33 0 1 0 = vQ01_72 :=
  Dense.suffix (start := 72) (count := 8) qQ01_80 pQ01_72

private noncomputable def vQ01_64 : Nat :=
  sevenBlock! Q 10765 33 0 1 64 8 vQ01_72

private theorem pQ01_64 :
    Dense.pack ((Q.drop 64).take 8) 10765 33 0 1 vQ01_72 = vQ01_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_64 : Dense.pack (Q.drop 64) 10765 33 0 1 0 = vQ01_64 :=
  Dense.suffix (start := 64) (count := 8) qQ01_72 pQ01_64

private noncomputable def vQ01_56 : Nat :=
  sevenBlock! Q 10765 33 0 1 56 8 vQ01_64

private theorem pQ01_56 :
    Dense.pack ((Q.drop 56).take 8) 10765 33 0 1 vQ01_64 = vQ01_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_56 : Dense.pack (Q.drop 56) 10765 33 0 1 0 = vQ01_56 :=
  Dense.suffix (start := 56) (count := 8) qQ01_64 pQ01_56

private noncomputable def vQ01_48 : Nat :=
  sevenBlock! Q 10765 33 0 1 48 8 vQ01_56

private theorem pQ01_48 :
    Dense.pack ((Q.drop 48).take 8) 10765 33 0 1 vQ01_56 = vQ01_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_48 : Dense.pack (Q.drop 48) 10765 33 0 1 0 = vQ01_48 :=
  Dense.suffix (start := 48) (count := 8) qQ01_56 pQ01_48

private noncomputable def vQ01_40 : Nat :=
  sevenBlock! Q 10765 33 0 1 40 8 vQ01_48

private theorem pQ01_40 :
    Dense.pack ((Q.drop 40).take 8) 10765 33 0 1 vQ01_48 = vQ01_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_40 : Dense.pack (Q.drop 40) 10765 33 0 1 0 = vQ01_40 :=
  Dense.suffix (start := 40) (count := 8) qQ01_48 pQ01_40

private noncomputable def vQ01_32 : Nat :=
  sevenBlock! Q 10765 33 0 1 32 8 vQ01_40

private theorem pQ01_32 :
    Dense.pack ((Q.drop 32).take 8) 10765 33 0 1 vQ01_40 = vQ01_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_32 : Dense.pack (Q.drop 32) 10765 33 0 1 0 = vQ01_32 :=
  Dense.suffix (start := 32) (count := 8) qQ01_40 pQ01_32

private noncomputable def vQ01_24 : Nat :=
  sevenBlock! Q 10765 33 0 1 24 8 vQ01_32

private theorem pQ01_24 :
    Dense.pack ((Q.drop 24).take 8) 10765 33 0 1 vQ01_32 = vQ01_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_24 : Dense.pack (Q.drop 24) 10765 33 0 1 0 = vQ01_24 :=
  Dense.suffix (start := 24) (count := 8) qQ01_32 pQ01_24

private noncomputable def vQ01_16 : Nat :=
  sevenBlock! Q 10765 33 0 1 16 8 vQ01_24

private theorem pQ01_16 :
    Dense.pack ((Q.drop 16).take 8) 10765 33 0 1 vQ01_24 = vQ01_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_16 : Dense.pack (Q.drop 16) 10765 33 0 1 0 = vQ01_16 :=
  Dense.suffix (start := 16) (count := 8) qQ01_24 pQ01_16

private noncomputable def vQ01_8 : Nat :=
  sevenBlock! Q 10765 33 0 1 8 8 vQ01_16

private theorem pQ01_8 :
    Dense.pack ((Q.drop 8).take 8) 10765 33 0 1 vQ01_16 = vQ01_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_8 : Dense.pack (Q.drop 8) 10765 33 0 1 0 = vQ01_8 :=
  Dense.suffix (start := 8) (count := 8) qQ01_16 pQ01_8

private theorem pQ01_0 :
    Dense.pack (Q.take 8) 10765 33 0 1 vQ01_8 = result01 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ01_0 : Dense.pack Q 10765 33 0 1 0 = result01 :=
  Dense.first (count := 8) qQ01_8 pQ01_0

theorem lightB01 : Dense.widePack P 10765 33 0 1 0 = Dense.widePack Q 10765 33 0 1 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP01_0,qQ01_0]

private noncomputable def vP03_192 : Nat :=
  sevenBlock! P 10765 23 0 3 192 3 0

private theorem qP03_192 : Dense.pack (P.drop 192) 10765 23 0 3 0 = vP03_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP03_184 : Nat :=
  sevenBlock! P 10765 23 0 3 184 8 vP03_192

private theorem pP03_184 :
    Dense.pack ((P.drop 184).take 8) 10765 23 0 3 vP03_192 = vP03_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_184 : Dense.pack (P.drop 184) 10765 23 0 3 0 = vP03_184 :=
  Dense.suffix (start := 184) (count := 8) qP03_192 pP03_184

private noncomputable def vP03_176 : Nat :=
  sevenBlock! P 10765 23 0 3 176 8 vP03_184

private theorem pP03_176 :
    Dense.pack ((P.drop 176).take 8) 10765 23 0 3 vP03_184 = vP03_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_176 : Dense.pack (P.drop 176) 10765 23 0 3 0 = vP03_176 :=
  Dense.suffix (start := 176) (count := 8) qP03_184 pP03_176

private noncomputable def vP03_168 : Nat :=
  sevenBlock! P 10765 23 0 3 168 8 vP03_176

private theorem pP03_168 :
    Dense.pack ((P.drop 168).take 8) 10765 23 0 3 vP03_176 = vP03_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_168 : Dense.pack (P.drop 168) 10765 23 0 3 0 = vP03_168 :=
  Dense.suffix (start := 168) (count := 8) qP03_176 pP03_168

private noncomputable def vP03_160 : Nat :=
  sevenBlock! P 10765 23 0 3 160 8 vP03_168

private theorem pP03_160 :
    Dense.pack ((P.drop 160).take 8) 10765 23 0 3 vP03_168 = vP03_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_160 : Dense.pack (P.drop 160) 10765 23 0 3 0 = vP03_160 :=
  Dense.suffix (start := 160) (count := 8) qP03_168 pP03_160

private noncomputable def vP03_152 : Nat :=
  sevenBlock! P 10765 23 0 3 152 8 vP03_160

private theorem pP03_152 :
    Dense.pack ((P.drop 152).take 8) 10765 23 0 3 vP03_160 = vP03_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_152 : Dense.pack (P.drop 152) 10765 23 0 3 0 = vP03_152 :=
  Dense.suffix (start := 152) (count := 8) qP03_160 pP03_152

private noncomputable def vP03_144 : Nat :=
  sevenBlock! P 10765 23 0 3 144 8 vP03_152

private theorem pP03_144 :
    Dense.pack ((P.drop 144).take 8) 10765 23 0 3 vP03_152 = vP03_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_144 : Dense.pack (P.drop 144) 10765 23 0 3 0 = vP03_144 :=
  Dense.suffix (start := 144) (count := 8) qP03_152 pP03_144

private noncomputable def vP03_136 : Nat :=
  sevenBlock! P 10765 23 0 3 136 8 vP03_144

private theorem pP03_136 :
    Dense.pack ((P.drop 136).take 8) 10765 23 0 3 vP03_144 = vP03_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_136 : Dense.pack (P.drop 136) 10765 23 0 3 0 = vP03_136 :=
  Dense.suffix (start := 136) (count := 8) qP03_144 pP03_136

private noncomputable def vP03_128 : Nat :=
  sevenBlock! P 10765 23 0 3 128 8 vP03_136

private theorem pP03_128 :
    Dense.pack ((P.drop 128).take 8) 10765 23 0 3 vP03_136 = vP03_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_128 : Dense.pack (P.drop 128) 10765 23 0 3 0 = vP03_128 :=
  Dense.suffix (start := 128) (count := 8) qP03_136 pP03_128

private noncomputable def vP03_120 : Nat :=
  sevenBlock! P 10765 23 0 3 120 8 vP03_128

private theorem pP03_120 :
    Dense.pack ((P.drop 120).take 8) 10765 23 0 3 vP03_128 = vP03_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_120 : Dense.pack (P.drop 120) 10765 23 0 3 0 = vP03_120 :=
  Dense.suffix (start := 120) (count := 8) qP03_128 pP03_120

private noncomputable def vP03_112 : Nat :=
  sevenBlock! P 10765 23 0 3 112 8 vP03_120

private theorem pP03_112 :
    Dense.pack ((P.drop 112).take 8) 10765 23 0 3 vP03_120 = vP03_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_112 : Dense.pack (P.drop 112) 10765 23 0 3 0 = vP03_112 :=
  Dense.suffix (start := 112) (count := 8) qP03_120 pP03_112

private noncomputable def vP03_104 : Nat :=
  sevenBlock! P 10765 23 0 3 104 8 vP03_112

private theorem pP03_104 :
    Dense.pack ((P.drop 104).take 8) 10765 23 0 3 vP03_112 = vP03_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_104 : Dense.pack (P.drop 104) 10765 23 0 3 0 = vP03_104 :=
  Dense.suffix (start := 104) (count := 8) qP03_112 pP03_104

private noncomputable def vP03_96 : Nat :=
  sevenBlock! P 10765 23 0 3 96 8 vP03_104

private theorem pP03_96 :
    Dense.pack ((P.drop 96).take 8) 10765 23 0 3 vP03_104 = vP03_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_96 : Dense.pack (P.drop 96) 10765 23 0 3 0 = vP03_96 :=
  Dense.suffix (start := 96) (count := 8) qP03_104 pP03_96

private noncomputable def vP03_88 : Nat :=
  sevenBlock! P 10765 23 0 3 88 8 vP03_96

private theorem pP03_88 :
    Dense.pack ((P.drop 88).take 8) 10765 23 0 3 vP03_96 = vP03_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_88 : Dense.pack (P.drop 88) 10765 23 0 3 0 = vP03_88 :=
  Dense.suffix (start := 88) (count := 8) qP03_96 pP03_88

private noncomputable def vP03_80 : Nat :=
  sevenBlock! P 10765 23 0 3 80 8 vP03_88

private theorem pP03_80 :
    Dense.pack ((P.drop 80).take 8) 10765 23 0 3 vP03_88 = vP03_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_80 : Dense.pack (P.drop 80) 10765 23 0 3 0 = vP03_80 :=
  Dense.suffix (start := 80) (count := 8) qP03_88 pP03_80

private noncomputable def vP03_72 : Nat :=
  sevenBlock! P 10765 23 0 3 72 8 vP03_80

private theorem pP03_72 :
    Dense.pack ((P.drop 72).take 8) 10765 23 0 3 vP03_80 = vP03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_72 : Dense.pack (P.drop 72) 10765 23 0 3 0 = vP03_72 :=
  Dense.suffix (start := 72) (count := 8) qP03_80 pP03_72

private noncomputable def vP03_64 : Nat :=
  sevenBlock! P 10765 23 0 3 64 8 vP03_72

private theorem pP03_64 :
    Dense.pack ((P.drop 64).take 8) 10765 23 0 3 vP03_72 = vP03_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_64 : Dense.pack (P.drop 64) 10765 23 0 3 0 = vP03_64 :=
  Dense.suffix (start := 64) (count := 8) qP03_72 pP03_64

private noncomputable def vP03_56 : Nat :=
  sevenBlock! P 10765 23 0 3 56 8 vP03_64

private theorem pP03_56 :
    Dense.pack ((P.drop 56).take 8) 10765 23 0 3 vP03_64 = vP03_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_56 : Dense.pack (P.drop 56) 10765 23 0 3 0 = vP03_56 :=
  Dense.suffix (start := 56) (count := 8) qP03_64 pP03_56

private noncomputable def vP03_48 : Nat :=
  sevenBlock! P 10765 23 0 3 48 8 vP03_56

private theorem pP03_48 :
    Dense.pack ((P.drop 48).take 8) 10765 23 0 3 vP03_56 = vP03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_48 : Dense.pack (P.drop 48) 10765 23 0 3 0 = vP03_48 :=
  Dense.suffix (start := 48) (count := 8) qP03_56 pP03_48

private noncomputable def vP03_40 : Nat :=
  sevenBlock! P 10765 23 0 3 40 8 vP03_48

private theorem pP03_40 :
    Dense.pack ((P.drop 40).take 8) 10765 23 0 3 vP03_48 = vP03_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_40 : Dense.pack (P.drop 40) 10765 23 0 3 0 = vP03_40 :=
  Dense.suffix (start := 40) (count := 8) qP03_48 pP03_40

private noncomputable def vP03_32 : Nat :=
  sevenBlock! P 10765 23 0 3 32 8 vP03_40

private theorem pP03_32 :
    Dense.pack ((P.drop 32).take 8) 10765 23 0 3 vP03_40 = vP03_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_32 : Dense.pack (P.drop 32) 10765 23 0 3 0 = vP03_32 :=
  Dense.suffix (start := 32) (count := 8) qP03_40 pP03_32

private noncomputable def vP03_24 : Nat :=
  sevenBlock! P 10765 23 0 3 24 8 vP03_32

private theorem pP03_24 :
    Dense.pack ((P.drop 24).take 8) 10765 23 0 3 vP03_32 = vP03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_24 : Dense.pack (P.drop 24) 10765 23 0 3 0 = vP03_24 :=
  Dense.suffix (start := 24) (count := 8) qP03_32 pP03_24

private noncomputable def vP03_16 : Nat :=
  sevenBlock! P 10765 23 0 3 16 8 vP03_24

private theorem pP03_16 :
    Dense.pack ((P.drop 16).take 8) 10765 23 0 3 vP03_24 = vP03_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_16 : Dense.pack (P.drop 16) 10765 23 0 3 0 = vP03_16 :=
  Dense.suffix (start := 16) (count := 8) qP03_24 pP03_16

private noncomputable def vP03_8 : Nat :=
  sevenBlock! P 10765 23 0 3 8 8 vP03_16

private theorem pP03_8 :
    Dense.pack ((P.drop 8).take 8) 10765 23 0 3 vP03_16 = vP03_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_8 : Dense.pack (P.drop 8) 10765 23 0 3 0 = vP03_8 :=
  Dense.suffix (start := 8) (count := 8) qP03_16 pP03_8

private noncomputable def result03 : Nat :=
  sevenBlock! P 10765 23 0 3 0 8 vP03_8

private theorem pP03_0 :
    Dense.pack (P.take 8) 10765 23 0 3 vP03_8 = result03 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP03_0 : Dense.pack P 10765 23 0 3 0 = result03 :=
  Dense.first (count := 8) qP03_8 pP03_0

private noncomputable def vQ03_192 : Nat :=
  sevenBlock! Q 10765 23 0 3 192 3 0

private theorem qQ03_192 : Dense.pack (Q.drop 192) 10765 23 0 3 0 = vQ03_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ03_184 : Nat :=
  sevenBlock! Q 10765 23 0 3 184 8 vQ03_192

private theorem pQ03_184 :
    Dense.pack ((Q.drop 184).take 8) 10765 23 0 3 vQ03_192 = vQ03_184 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_184 : Dense.pack (Q.drop 184) 10765 23 0 3 0 = vQ03_184 :=
  Dense.suffix (start := 184) (count := 8) qQ03_192 pQ03_184

private noncomputable def vQ03_176 : Nat :=
  sevenBlock! Q 10765 23 0 3 176 8 vQ03_184

private theorem pQ03_176 :
    Dense.pack ((Q.drop 176).take 8) 10765 23 0 3 vQ03_184 = vQ03_176 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_176 : Dense.pack (Q.drop 176) 10765 23 0 3 0 = vQ03_176 :=
  Dense.suffix (start := 176) (count := 8) qQ03_184 pQ03_176

private noncomputable def vQ03_168 : Nat :=
  sevenBlock! Q 10765 23 0 3 168 8 vQ03_176

private theorem pQ03_168 :
    Dense.pack ((Q.drop 168).take 8) 10765 23 0 3 vQ03_176 = vQ03_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_168 : Dense.pack (Q.drop 168) 10765 23 0 3 0 = vQ03_168 :=
  Dense.suffix (start := 168) (count := 8) qQ03_176 pQ03_168

private noncomputable def vQ03_160 : Nat :=
  sevenBlock! Q 10765 23 0 3 160 8 vQ03_168

private theorem pQ03_160 :
    Dense.pack ((Q.drop 160).take 8) 10765 23 0 3 vQ03_168 = vQ03_160 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_160 : Dense.pack (Q.drop 160) 10765 23 0 3 0 = vQ03_160 :=
  Dense.suffix (start := 160) (count := 8) qQ03_168 pQ03_160

private noncomputable def vQ03_152 : Nat :=
  sevenBlock! Q 10765 23 0 3 152 8 vQ03_160

private theorem pQ03_152 :
    Dense.pack ((Q.drop 152).take 8) 10765 23 0 3 vQ03_160 = vQ03_152 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_152 : Dense.pack (Q.drop 152) 10765 23 0 3 0 = vQ03_152 :=
  Dense.suffix (start := 152) (count := 8) qQ03_160 pQ03_152

private noncomputable def vQ03_144 : Nat :=
  sevenBlock! Q 10765 23 0 3 144 8 vQ03_152

private theorem pQ03_144 :
    Dense.pack ((Q.drop 144).take 8) 10765 23 0 3 vQ03_152 = vQ03_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_144 : Dense.pack (Q.drop 144) 10765 23 0 3 0 = vQ03_144 :=
  Dense.suffix (start := 144) (count := 8) qQ03_152 pQ03_144

private noncomputable def vQ03_136 : Nat :=
  sevenBlock! Q 10765 23 0 3 136 8 vQ03_144

private theorem pQ03_136 :
    Dense.pack ((Q.drop 136).take 8) 10765 23 0 3 vQ03_144 = vQ03_136 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_136 : Dense.pack (Q.drop 136) 10765 23 0 3 0 = vQ03_136 :=
  Dense.suffix (start := 136) (count := 8) qQ03_144 pQ03_136

private noncomputable def vQ03_128 : Nat :=
  sevenBlock! Q 10765 23 0 3 128 8 vQ03_136

private theorem pQ03_128 :
    Dense.pack ((Q.drop 128).take 8) 10765 23 0 3 vQ03_136 = vQ03_128 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_128 : Dense.pack (Q.drop 128) 10765 23 0 3 0 = vQ03_128 :=
  Dense.suffix (start := 128) (count := 8) qQ03_136 pQ03_128

private noncomputable def vQ03_120 : Nat :=
  sevenBlock! Q 10765 23 0 3 120 8 vQ03_128

private theorem pQ03_120 :
    Dense.pack ((Q.drop 120).take 8) 10765 23 0 3 vQ03_128 = vQ03_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_120 : Dense.pack (Q.drop 120) 10765 23 0 3 0 = vQ03_120 :=
  Dense.suffix (start := 120) (count := 8) qQ03_128 pQ03_120

private noncomputable def vQ03_112 : Nat :=
  sevenBlock! Q 10765 23 0 3 112 8 vQ03_120

private theorem pQ03_112 :
    Dense.pack ((Q.drop 112).take 8) 10765 23 0 3 vQ03_120 = vQ03_112 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_112 : Dense.pack (Q.drop 112) 10765 23 0 3 0 = vQ03_112 :=
  Dense.suffix (start := 112) (count := 8) qQ03_120 pQ03_112

private noncomputable def vQ03_104 : Nat :=
  sevenBlock! Q 10765 23 0 3 104 8 vQ03_112

private theorem pQ03_104 :
    Dense.pack ((Q.drop 104).take 8) 10765 23 0 3 vQ03_112 = vQ03_104 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_104 : Dense.pack (Q.drop 104) 10765 23 0 3 0 = vQ03_104 :=
  Dense.suffix (start := 104) (count := 8) qQ03_112 pQ03_104

private noncomputable def vQ03_96 : Nat :=
  sevenBlock! Q 10765 23 0 3 96 8 vQ03_104

private theorem pQ03_96 :
    Dense.pack ((Q.drop 96).take 8) 10765 23 0 3 vQ03_104 = vQ03_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_96 : Dense.pack (Q.drop 96) 10765 23 0 3 0 = vQ03_96 :=
  Dense.suffix (start := 96) (count := 8) qQ03_104 pQ03_96

private noncomputable def vQ03_88 : Nat :=
  sevenBlock! Q 10765 23 0 3 88 8 vQ03_96

private theorem pQ03_88 :
    Dense.pack ((Q.drop 88).take 8) 10765 23 0 3 vQ03_96 = vQ03_88 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_88 : Dense.pack (Q.drop 88) 10765 23 0 3 0 = vQ03_88 :=
  Dense.suffix (start := 88) (count := 8) qQ03_96 pQ03_88

private noncomputable def vQ03_80 : Nat :=
  sevenBlock! Q 10765 23 0 3 80 8 vQ03_88

private theorem pQ03_80 :
    Dense.pack ((Q.drop 80).take 8) 10765 23 0 3 vQ03_88 = vQ03_80 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_80 : Dense.pack (Q.drop 80) 10765 23 0 3 0 = vQ03_80 :=
  Dense.suffix (start := 80) (count := 8) qQ03_88 pQ03_80

private noncomputable def vQ03_72 : Nat :=
  sevenBlock! Q 10765 23 0 3 72 8 vQ03_80

private theorem pQ03_72 :
    Dense.pack ((Q.drop 72).take 8) 10765 23 0 3 vQ03_80 = vQ03_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_72 : Dense.pack (Q.drop 72) 10765 23 0 3 0 = vQ03_72 :=
  Dense.suffix (start := 72) (count := 8) qQ03_80 pQ03_72

private noncomputable def vQ03_64 : Nat :=
  sevenBlock! Q 10765 23 0 3 64 8 vQ03_72

private theorem pQ03_64 :
    Dense.pack ((Q.drop 64).take 8) 10765 23 0 3 vQ03_72 = vQ03_64 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_64 : Dense.pack (Q.drop 64) 10765 23 0 3 0 = vQ03_64 :=
  Dense.suffix (start := 64) (count := 8) qQ03_72 pQ03_64

private noncomputable def vQ03_56 : Nat :=
  sevenBlock! Q 10765 23 0 3 56 8 vQ03_64

private theorem pQ03_56 :
    Dense.pack ((Q.drop 56).take 8) 10765 23 0 3 vQ03_64 = vQ03_56 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_56 : Dense.pack (Q.drop 56) 10765 23 0 3 0 = vQ03_56 :=
  Dense.suffix (start := 56) (count := 8) qQ03_64 pQ03_56

private noncomputable def vQ03_48 : Nat :=
  sevenBlock! Q 10765 23 0 3 48 8 vQ03_56

private theorem pQ03_48 :
    Dense.pack ((Q.drop 48).take 8) 10765 23 0 3 vQ03_56 = vQ03_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_48 : Dense.pack (Q.drop 48) 10765 23 0 3 0 = vQ03_48 :=
  Dense.suffix (start := 48) (count := 8) qQ03_56 pQ03_48

private noncomputable def vQ03_40 : Nat :=
  sevenBlock! Q 10765 23 0 3 40 8 vQ03_48

private theorem pQ03_40 :
    Dense.pack ((Q.drop 40).take 8) 10765 23 0 3 vQ03_48 = vQ03_40 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_40 : Dense.pack (Q.drop 40) 10765 23 0 3 0 = vQ03_40 :=
  Dense.suffix (start := 40) (count := 8) qQ03_48 pQ03_40

private noncomputable def vQ03_32 : Nat :=
  sevenBlock! Q 10765 23 0 3 32 8 vQ03_40

private theorem pQ03_32 :
    Dense.pack ((Q.drop 32).take 8) 10765 23 0 3 vQ03_40 = vQ03_32 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_32 : Dense.pack (Q.drop 32) 10765 23 0 3 0 = vQ03_32 :=
  Dense.suffix (start := 32) (count := 8) qQ03_40 pQ03_32

private noncomputable def vQ03_24 : Nat :=
  sevenBlock! Q 10765 23 0 3 24 8 vQ03_32

private theorem pQ03_24 :
    Dense.pack ((Q.drop 24).take 8) 10765 23 0 3 vQ03_32 = vQ03_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_24 : Dense.pack (Q.drop 24) 10765 23 0 3 0 = vQ03_24 :=
  Dense.suffix (start := 24) (count := 8) qQ03_32 pQ03_24

private noncomputable def vQ03_16 : Nat :=
  sevenBlock! Q 10765 23 0 3 16 8 vQ03_24

private theorem pQ03_16 :
    Dense.pack ((Q.drop 16).take 8) 10765 23 0 3 vQ03_24 = vQ03_16 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_16 : Dense.pack (Q.drop 16) 10765 23 0 3 0 = vQ03_16 :=
  Dense.suffix (start := 16) (count := 8) qQ03_24 pQ03_16

private noncomputable def vQ03_8 : Nat :=
  sevenBlock! Q 10765 23 0 3 8 8 vQ03_16

private theorem pQ03_8 :
    Dense.pack ((Q.drop 8).take 8) 10765 23 0 3 vQ03_16 = vQ03_8 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_8 : Dense.pack (Q.drop 8) 10765 23 0 3 0 = vQ03_8 :=
  Dense.suffix (start := 8) (count := 8) qQ03_16 pQ03_8

private theorem pQ03_0 :
    Dense.pack (Q.take 8) 10765 23 0 3 vQ03_8 = result03 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ03_0 : Dense.pack Q 10765 23 0 3 0 = result03 :=
  Dense.first (count := 8) qQ03_8 pQ03_0

theorem lightB03 : Dense.widePack P 10765 23 0 3 0 = Dense.widePack Q 10765 23 0 3 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP03_0,qQ03_0]

private noncomputable def vP04_192 : Nat :=
  sevenBlock! P 10765 9 0 4 192 3 0

private theorem qP04_192 : Dense.pack (P.drop 192) 10765 9 0 4 0 = vP04_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP04_180 : Nat :=
  sevenBlock! P 10765 9 0 4 180 12 vP04_192

private theorem pP04_180 :
    Dense.pack ((P.drop 180).take 12) 10765 9 0 4 vP04_192 = vP04_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_180 : Dense.pack (P.drop 180) 10765 9 0 4 0 = vP04_180 :=
  Dense.suffix (start := 180) (count := 12) qP04_192 pP04_180

private noncomputable def vP04_168 : Nat :=
  sevenBlock! P 10765 9 0 4 168 12 vP04_180

private theorem pP04_168 :
    Dense.pack ((P.drop 168).take 12) 10765 9 0 4 vP04_180 = vP04_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_168 : Dense.pack (P.drop 168) 10765 9 0 4 0 = vP04_168 :=
  Dense.suffix (start := 168) (count := 12) qP04_180 pP04_168

private noncomputable def vP04_156 : Nat :=
  sevenBlock! P 10765 9 0 4 156 12 vP04_168

private theorem pP04_156 :
    Dense.pack ((P.drop 156).take 12) 10765 9 0 4 vP04_168 = vP04_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_156 : Dense.pack (P.drop 156) 10765 9 0 4 0 = vP04_156 :=
  Dense.suffix (start := 156) (count := 12) qP04_168 pP04_156

private noncomputable def vP04_144 : Nat :=
  sevenBlock! P 10765 9 0 4 144 12 vP04_156

private theorem pP04_144 :
    Dense.pack ((P.drop 144).take 12) 10765 9 0 4 vP04_156 = vP04_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_144 : Dense.pack (P.drop 144) 10765 9 0 4 0 = vP04_144 :=
  Dense.suffix (start := 144) (count := 12) qP04_156 pP04_144

private noncomputable def vP04_132 : Nat :=
  sevenBlock! P 10765 9 0 4 132 12 vP04_144

private theorem pP04_132 :
    Dense.pack ((P.drop 132).take 12) 10765 9 0 4 vP04_144 = vP04_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_132 : Dense.pack (P.drop 132) 10765 9 0 4 0 = vP04_132 :=
  Dense.suffix (start := 132) (count := 12) qP04_144 pP04_132

private noncomputable def vP04_120 : Nat :=
  sevenBlock! P 10765 9 0 4 120 12 vP04_132

private theorem pP04_120 :
    Dense.pack ((P.drop 120).take 12) 10765 9 0 4 vP04_132 = vP04_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_120 : Dense.pack (P.drop 120) 10765 9 0 4 0 = vP04_120 :=
  Dense.suffix (start := 120) (count := 12) qP04_132 pP04_120

private noncomputable def vP04_108 : Nat :=
  sevenBlock! P 10765 9 0 4 108 12 vP04_120

private theorem pP04_108 :
    Dense.pack ((P.drop 108).take 12) 10765 9 0 4 vP04_120 = vP04_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_108 : Dense.pack (P.drop 108) 10765 9 0 4 0 = vP04_108 :=
  Dense.suffix (start := 108) (count := 12) qP04_120 pP04_108

private noncomputable def vP04_96 : Nat :=
  sevenBlock! P 10765 9 0 4 96 12 vP04_108

private theorem pP04_96 :
    Dense.pack ((P.drop 96).take 12) 10765 9 0 4 vP04_108 = vP04_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_96 : Dense.pack (P.drop 96) 10765 9 0 4 0 = vP04_96 :=
  Dense.suffix (start := 96) (count := 12) qP04_108 pP04_96

private noncomputable def vP04_84 : Nat :=
  sevenBlock! P 10765 9 0 4 84 12 vP04_96

private theorem pP04_84 :
    Dense.pack ((P.drop 84).take 12) 10765 9 0 4 vP04_96 = vP04_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_84 : Dense.pack (P.drop 84) 10765 9 0 4 0 = vP04_84 :=
  Dense.suffix (start := 84) (count := 12) qP04_96 pP04_84

private noncomputable def vP04_72 : Nat :=
  sevenBlock! P 10765 9 0 4 72 12 vP04_84

private theorem pP04_72 :
    Dense.pack ((P.drop 72).take 12) 10765 9 0 4 vP04_84 = vP04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_72 : Dense.pack (P.drop 72) 10765 9 0 4 0 = vP04_72 :=
  Dense.suffix (start := 72) (count := 12) qP04_84 pP04_72

private noncomputable def vP04_60 : Nat :=
  sevenBlock! P 10765 9 0 4 60 12 vP04_72

private theorem pP04_60 :
    Dense.pack ((P.drop 60).take 12) 10765 9 0 4 vP04_72 = vP04_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_60 : Dense.pack (P.drop 60) 10765 9 0 4 0 = vP04_60 :=
  Dense.suffix (start := 60) (count := 12) qP04_72 pP04_60

private noncomputable def vP04_48 : Nat :=
  sevenBlock! P 10765 9 0 4 48 12 vP04_60

private theorem pP04_48 :
    Dense.pack ((P.drop 48).take 12) 10765 9 0 4 vP04_60 = vP04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_48 : Dense.pack (P.drop 48) 10765 9 0 4 0 = vP04_48 :=
  Dense.suffix (start := 48) (count := 12) qP04_60 pP04_48

private noncomputable def vP04_36 : Nat :=
  sevenBlock! P 10765 9 0 4 36 12 vP04_48

private theorem pP04_36 :
    Dense.pack ((P.drop 36).take 12) 10765 9 0 4 vP04_48 = vP04_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_36 : Dense.pack (P.drop 36) 10765 9 0 4 0 = vP04_36 :=
  Dense.suffix (start := 36) (count := 12) qP04_48 pP04_36

private noncomputable def vP04_24 : Nat :=
  sevenBlock! P 10765 9 0 4 24 12 vP04_36

private theorem pP04_24 :
    Dense.pack ((P.drop 24).take 12) 10765 9 0 4 vP04_36 = vP04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_24 : Dense.pack (P.drop 24) 10765 9 0 4 0 = vP04_24 :=
  Dense.suffix (start := 24) (count := 12) qP04_36 pP04_24

private noncomputable def vP04_12 : Nat :=
  sevenBlock! P 10765 9 0 4 12 12 vP04_24

private theorem pP04_12 :
    Dense.pack ((P.drop 12).take 12) 10765 9 0 4 vP04_24 = vP04_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_12 : Dense.pack (P.drop 12) 10765 9 0 4 0 = vP04_12 :=
  Dense.suffix (start := 12) (count := 12) qP04_24 pP04_12

private noncomputable def result04 : Nat :=
  sevenBlock! P 10765 9 0 4 0 12 vP04_12

private theorem pP04_0 :
    Dense.pack (P.take 12) 10765 9 0 4 vP04_12 = result04 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP04_0 : Dense.pack P 10765 9 0 4 0 = result04 :=
  Dense.first (count := 12) qP04_12 pP04_0

private noncomputable def vQ04_192 : Nat :=
  sevenBlock! Q 10765 9 0 4 192 3 0

private theorem qQ04_192 : Dense.pack (Q.drop 192) 10765 9 0 4 0 = vQ04_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ04_180 : Nat :=
  sevenBlock! Q 10765 9 0 4 180 12 vQ04_192

private theorem pQ04_180 :
    Dense.pack ((Q.drop 180).take 12) 10765 9 0 4 vQ04_192 = vQ04_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_180 : Dense.pack (Q.drop 180) 10765 9 0 4 0 = vQ04_180 :=
  Dense.suffix (start := 180) (count := 12) qQ04_192 pQ04_180

private noncomputable def vQ04_168 : Nat :=
  sevenBlock! Q 10765 9 0 4 168 12 vQ04_180

private theorem pQ04_168 :
    Dense.pack ((Q.drop 168).take 12) 10765 9 0 4 vQ04_180 = vQ04_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_168 : Dense.pack (Q.drop 168) 10765 9 0 4 0 = vQ04_168 :=
  Dense.suffix (start := 168) (count := 12) qQ04_180 pQ04_168

private noncomputable def vQ04_156 : Nat :=
  sevenBlock! Q 10765 9 0 4 156 12 vQ04_168

private theorem pQ04_156 :
    Dense.pack ((Q.drop 156).take 12) 10765 9 0 4 vQ04_168 = vQ04_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_156 : Dense.pack (Q.drop 156) 10765 9 0 4 0 = vQ04_156 :=
  Dense.suffix (start := 156) (count := 12) qQ04_168 pQ04_156

private noncomputable def vQ04_144 : Nat :=
  sevenBlock! Q 10765 9 0 4 144 12 vQ04_156

private theorem pQ04_144 :
    Dense.pack ((Q.drop 144).take 12) 10765 9 0 4 vQ04_156 = vQ04_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_144 : Dense.pack (Q.drop 144) 10765 9 0 4 0 = vQ04_144 :=
  Dense.suffix (start := 144) (count := 12) qQ04_156 pQ04_144

private noncomputable def vQ04_132 : Nat :=
  sevenBlock! Q 10765 9 0 4 132 12 vQ04_144

private theorem pQ04_132 :
    Dense.pack ((Q.drop 132).take 12) 10765 9 0 4 vQ04_144 = vQ04_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_132 : Dense.pack (Q.drop 132) 10765 9 0 4 0 = vQ04_132 :=
  Dense.suffix (start := 132) (count := 12) qQ04_144 pQ04_132

private noncomputable def vQ04_120 : Nat :=
  sevenBlock! Q 10765 9 0 4 120 12 vQ04_132

private theorem pQ04_120 :
    Dense.pack ((Q.drop 120).take 12) 10765 9 0 4 vQ04_132 = vQ04_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_120 : Dense.pack (Q.drop 120) 10765 9 0 4 0 = vQ04_120 :=
  Dense.suffix (start := 120) (count := 12) qQ04_132 pQ04_120

private noncomputable def vQ04_108 : Nat :=
  sevenBlock! Q 10765 9 0 4 108 12 vQ04_120

private theorem pQ04_108 :
    Dense.pack ((Q.drop 108).take 12) 10765 9 0 4 vQ04_120 = vQ04_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_108 : Dense.pack (Q.drop 108) 10765 9 0 4 0 = vQ04_108 :=
  Dense.suffix (start := 108) (count := 12) qQ04_120 pQ04_108

private noncomputable def vQ04_96 : Nat :=
  sevenBlock! Q 10765 9 0 4 96 12 vQ04_108

private theorem pQ04_96 :
    Dense.pack ((Q.drop 96).take 12) 10765 9 0 4 vQ04_108 = vQ04_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_96 : Dense.pack (Q.drop 96) 10765 9 0 4 0 = vQ04_96 :=
  Dense.suffix (start := 96) (count := 12) qQ04_108 pQ04_96

private noncomputable def vQ04_84 : Nat :=
  sevenBlock! Q 10765 9 0 4 84 12 vQ04_96

private theorem pQ04_84 :
    Dense.pack ((Q.drop 84).take 12) 10765 9 0 4 vQ04_96 = vQ04_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_84 : Dense.pack (Q.drop 84) 10765 9 0 4 0 = vQ04_84 :=
  Dense.suffix (start := 84) (count := 12) qQ04_96 pQ04_84

private noncomputable def vQ04_72 : Nat :=
  sevenBlock! Q 10765 9 0 4 72 12 vQ04_84

private theorem pQ04_72 :
    Dense.pack ((Q.drop 72).take 12) 10765 9 0 4 vQ04_84 = vQ04_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_72 : Dense.pack (Q.drop 72) 10765 9 0 4 0 = vQ04_72 :=
  Dense.suffix (start := 72) (count := 12) qQ04_84 pQ04_72

private noncomputable def vQ04_60 : Nat :=
  sevenBlock! Q 10765 9 0 4 60 12 vQ04_72

private theorem pQ04_60 :
    Dense.pack ((Q.drop 60).take 12) 10765 9 0 4 vQ04_72 = vQ04_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_60 : Dense.pack (Q.drop 60) 10765 9 0 4 0 = vQ04_60 :=
  Dense.suffix (start := 60) (count := 12) qQ04_72 pQ04_60

private noncomputable def vQ04_48 : Nat :=
  sevenBlock! Q 10765 9 0 4 48 12 vQ04_60

private theorem pQ04_48 :
    Dense.pack ((Q.drop 48).take 12) 10765 9 0 4 vQ04_60 = vQ04_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_48 : Dense.pack (Q.drop 48) 10765 9 0 4 0 = vQ04_48 :=
  Dense.suffix (start := 48) (count := 12) qQ04_60 pQ04_48

private noncomputable def vQ04_36 : Nat :=
  sevenBlock! Q 10765 9 0 4 36 12 vQ04_48

private theorem pQ04_36 :
    Dense.pack ((Q.drop 36).take 12) 10765 9 0 4 vQ04_48 = vQ04_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_36 : Dense.pack (Q.drop 36) 10765 9 0 4 0 = vQ04_36 :=
  Dense.suffix (start := 36) (count := 12) qQ04_48 pQ04_36

private noncomputable def vQ04_24 : Nat :=
  sevenBlock! Q 10765 9 0 4 24 12 vQ04_36

private theorem pQ04_24 :
    Dense.pack ((Q.drop 24).take 12) 10765 9 0 4 vQ04_36 = vQ04_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_24 : Dense.pack (Q.drop 24) 10765 9 0 4 0 = vQ04_24 :=
  Dense.suffix (start := 24) (count := 12) qQ04_36 pQ04_24

private noncomputable def vQ04_12 : Nat :=
  sevenBlock! Q 10765 9 0 4 12 12 vQ04_24

private theorem pQ04_12 :
    Dense.pack ((Q.drop 12).take 12) 10765 9 0 4 vQ04_24 = vQ04_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_12 : Dense.pack (Q.drop 12) 10765 9 0 4 0 = vQ04_12 :=
  Dense.suffix (start := 12) (count := 12) qQ04_24 pQ04_12

private theorem pQ04_0 :
    Dense.pack (Q.take 12) 10765 9 0 4 vQ04_12 = result04 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ04_0 : Dense.pack Q 10765 9 0 4 0 = result04 :=
  Dense.first (count := 12) qQ04_12 pQ04_0

theorem lightB04 : Dense.widePack P 10765 9 0 4 0 = Dense.widePack Q 10765 9 0 4 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP04_0,qQ04_0]

private noncomputable def vP05_192 : Nat :=
  sevenBlock! P 10765 21 0 5 192 3 0

private theorem qP05_192 : Dense.pack (P.drop 192) 10765 21 0 5 0 = vP05_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP05_180 : Nat :=
  sevenBlock! P 10765 21 0 5 180 12 vP05_192

private theorem pP05_180 :
    Dense.pack ((P.drop 180).take 12) 10765 21 0 5 vP05_192 = vP05_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_180 : Dense.pack (P.drop 180) 10765 21 0 5 0 = vP05_180 :=
  Dense.suffix (start := 180) (count := 12) qP05_192 pP05_180

private noncomputable def vP05_168 : Nat :=
  sevenBlock! P 10765 21 0 5 168 12 vP05_180

private theorem pP05_168 :
    Dense.pack ((P.drop 168).take 12) 10765 21 0 5 vP05_180 = vP05_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_168 : Dense.pack (P.drop 168) 10765 21 0 5 0 = vP05_168 :=
  Dense.suffix (start := 168) (count := 12) qP05_180 pP05_168

private noncomputable def vP05_156 : Nat :=
  sevenBlock! P 10765 21 0 5 156 12 vP05_168

private theorem pP05_156 :
    Dense.pack ((P.drop 156).take 12) 10765 21 0 5 vP05_168 = vP05_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_156 : Dense.pack (P.drop 156) 10765 21 0 5 0 = vP05_156 :=
  Dense.suffix (start := 156) (count := 12) qP05_168 pP05_156

private noncomputable def vP05_144 : Nat :=
  sevenBlock! P 10765 21 0 5 144 12 vP05_156

private theorem pP05_144 :
    Dense.pack ((P.drop 144).take 12) 10765 21 0 5 vP05_156 = vP05_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_144 : Dense.pack (P.drop 144) 10765 21 0 5 0 = vP05_144 :=
  Dense.suffix (start := 144) (count := 12) qP05_156 pP05_144

private noncomputable def vP05_132 : Nat :=
  sevenBlock! P 10765 21 0 5 132 12 vP05_144

private theorem pP05_132 :
    Dense.pack ((P.drop 132).take 12) 10765 21 0 5 vP05_144 = vP05_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_132 : Dense.pack (P.drop 132) 10765 21 0 5 0 = vP05_132 :=
  Dense.suffix (start := 132) (count := 12) qP05_144 pP05_132

private noncomputable def vP05_120 : Nat :=
  sevenBlock! P 10765 21 0 5 120 12 vP05_132

private theorem pP05_120 :
    Dense.pack ((P.drop 120).take 12) 10765 21 0 5 vP05_132 = vP05_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_120 : Dense.pack (P.drop 120) 10765 21 0 5 0 = vP05_120 :=
  Dense.suffix (start := 120) (count := 12) qP05_132 pP05_120

private noncomputable def vP05_108 : Nat :=
  sevenBlock! P 10765 21 0 5 108 12 vP05_120

private theorem pP05_108 :
    Dense.pack ((P.drop 108).take 12) 10765 21 0 5 vP05_120 = vP05_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_108 : Dense.pack (P.drop 108) 10765 21 0 5 0 = vP05_108 :=
  Dense.suffix (start := 108) (count := 12) qP05_120 pP05_108

private noncomputable def vP05_96 : Nat :=
  sevenBlock! P 10765 21 0 5 96 12 vP05_108

private theorem pP05_96 :
    Dense.pack ((P.drop 96).take 12) 10765 21 0 5 vP05_108 = vP05_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_96 : Dense.pack (P.drop 96) 10765 21 0 5 0 = vP05_96 :=
  Dense.suffix (start := 96) (count := 12) qP05_108 pP05_96

private noncomputable def vP05_84 : Nat :=
  sevenBlock! P 10765 21 0 5 84 12 vP05_96

private theorem pP05_84 :
    Dense.pack ((P.drop 84).take 12) 10765 21 0 5 vP05_96 = vP05_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_84 : Dense.pack (P.drop 84) 10765 21 0 5 0 = vP05_84 :=
  Dense.suffix (start := 84) (count := 12) qP05_96 pP05_84

private noncomputable def vP05_72 : Nat :=
  sevenBlock! P 10765 21 0 5 72 12 vP05_84

private theorem pP05_72 :
    Dense.pack ((P.drop 72).take 12) 10765 21 0 5 vP05_84 = vP05_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_72 : Dense.pack (P.drop 72) 10765 21 0 5 0 = vP05_72 :=
  Dense.suffix (start := 72) (count := 12) qP05_84 pP05_72

private noncomputable def vP05_60 : Nat :=
  sevenBlock! P 10765 21 0 5 60 12 vP05_72

private theorem pP05_60 :
    Dense.pack ((P.drop 60).take 12) 10765 21 0 5 vP05_72 = vP05_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_60 : Dense.pack (P.drop 60) 10765 21 0 5 0 = vP05_60 :=
  Dense.suffix (start := 60) (count := 12) qP05_72 pP05_60

private noncomputable def vP05_48 : Nat :=
  sevenBlock! P 10765 21 0 5 48 12 vP05_60

private theorem pP05_48 :
    Dense.pack ((P.drop 48).take 12) 10765 21 0 5 vP05_60 = vP05_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_48 : Dense.pack (P.drop 48) 10765 21 0 5 0 = vP05_48 :=
  Dense.suffix (start := 48) (count := 12) qP05_60 pP05_48

private noncomputable def vP05_36 : Nat :=
  sevenBlock! P 10765 21 0 5 36 12 vP05_48

private theorem pP05_36 :
    Dense.pack ((P.drop 36).take 12) 10765 21 0 5 vP05_48 = vP05_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_36 : Dense.pack (P.drop 36) 10765 21 0 5 0 = vP05_36 :=
  Dense.suffix (start := 36) (count := 12) qP05_48 pP05_36

private noncomputable def vP05_24 : Nat :=
  sevenBlock! P 10765 21 0 5 24 12 vP05_36

private theorem pP05_24 :
    Dense.pack ((P.drop 24).take 12) 10765 21 0 5 vP05_36 = vP05_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_24 : Dense.pack (P.drop 24) 10765 21 0 5 0 = vP05_24 :=
  Dense.suffix (start := 24) (count := 12) qP05_36 pP05_24

private noncomputable def vP05_12 : Nat :=
  sevenBlock! P 10765 21 0 5 12 12 vP05_24

private theorem pP05_12 :
    Dense.pack ((P.drop 12).take 12) 10765 21 0 5 vP05_24 = vP05_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_12 : Dense.pack (P.drop 12) 10765 21 0 5 0 = vP05_12 :=
  Dense.suffix (start := 12) (count := 12) qP05_24 pP05_12

private noncomputable def result05 : Nat :=
  sevenBlock! P 10765 21 0 5 0 12 vP05_12

private theorem pP05_0 :
    Dense.pack (P.take 12) 10765 21 0 5 vP05_12 = result05 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP05_0 : Dense.pack P 10765 21 0 5 0 = result05 :=
  Dense.first (count := 12) qP05_12 pP05_0

private noncomputable def vQ05_192 : Nat :=
  sevenBlock! Q 10765 21 0 5 192 3 0

private theorem qQ05_192 : Dense.pack (Q.drop 192) 10765 21 0 5 0 = vQ05_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ05_180 : Nat :=
  sevenBlock! Q 10765 21 0 5 180 12 vQ05_192

private theorem pQ05_180 :
    Dense.pack ((Q.drop 180).take 12) 10765 21 0 5 vQ05_192 = vQ05_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_180 : Dense.pack (Q.drop 180) 10765 21 0 5 0 = vQ05_180 :=
  Dense.suffix (start := 180) (count := 12) qQ05_192 pQ05_180

private noncomputable def vQ05_168 : Nat :=
  sevenBlock! Q 10765 21 0 5 168 12 vQ05_180

private theorem pQ05_168 :
    Dense.pack ((Q.drop 168).take 12) 10765 21 0 5 vQ05_180 = vQ05_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_168 : Dense.pack (Q.drop 168) 10765 21 0 5 0 = vQ05_168 :=
  Dense.suffix (start := 168) (count := 12) qQ05_180 pQ05_168

private noncomputable def vQ05_156 : Nat :=
  sevenBlock! Q 10765 21 0 5 156 12 vQ05_168

private theorem pQ05_156 :
    Dense.pack ((Q.drop 156).take 12) 10765 21 0 5 vQ05_168 = vQ05_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_156 : Dense.pack (Q.drop 156) 10765 21 0 5 0 = vQ05_156 :=
  Dense.suffix (start := 156) (count := 12) qQ05_168 pQ05_156

private noncomputable def vQ05_144 : Nat :=
  sevenBlock! Q 10765 21 0 5 144 12 vQ05_156

private theorem pQ05_144 :
    Dense.pack ((Q.drop 144).take 12) 10765 21 0 5 vQ05_156 = vQ05_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_144 : Dense.pack (Q.drop 144) 10765 21 0 5 0 = vQ05_144 :=
  Dense.suffix (start := 144) (count := 12) qQ05_156 pQ05_144

private noncomputable def vQ05_132 : Nat :=
  sevenBlock! Q 10765 21 0 5 132 12 vQ05_144

private theorem pQ05_132 :
    Dense.pack ((Q.drop 132).take 12) 10765 21 0 5 vQ05_144 = vQ05_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_132 : Dense.pack (Q.drop 132) 10765 21 0 5 0 = vQ05_132 :=
  Dense.suffix (start := 132) (count := 12) qQ05_144 pQ05_132

private noncomputable def vQ05_120 : Nat :=
  sevenBlock! Q 10765 21 0 5 120 12 vQ05_132

private theorem pQ05_120 :
    Dense.pack ((Q.drop 120).take 12) 10765 21 0 5 vQ05_132 = vQ05_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_120 : Dense.pack (Q.drop 120) 10765 21 0 5 0 = vQ05_120 :=
  Dense.suffix (start := 120) (count := 12) qQ05_132 pQ05_120

private noncomputable def vQ05_108 : Nat :=
  sevenBlock! Q 10765 21 0 5 108 12 vQ05_120

private theorem pQ05_108 :
    Dense.pack ((Q.drop 108).take 12) 10765 21 0 5 vQ05_120 = vQ05_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_108 : Dense.pack (Q.drop 108) 10765 21 0 5 0 = vQ05_108 :=
  Dense.suffix (start := 108) (count := 12) qQ05_120 pQ05_108

private noncomputable def vQ05_96 : Nat :=
  sevenBlock! Q 10765 21 0 5 96 12 vQ05_108

private theorem pQ05_96 :
    Dense.pack ((Q.drop 96).take 12) 10765 21 0 5 vQ05_108 = vQ05_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_96 : Dense.pack (Q.drop 96) 10765 21 0 5 0 = vQ05_96 :=
  Dense.suffix (start := 96) (count := 12) qQ05_108 pQ05_96

private noncomputable def vQ05_84 : Nat :=
  sevenBlock! Q 10765 21 0 5 84 12 vQ05_96

private theorem pQ05_84 :
    Dense.pack ((Q.drop 84).take 12) 10765 21 0 5 vQ05_96 = vQ05_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_84 : Dense.pack (Q.drop 84) 10765 21 0 5 0 = vQ05_84 :=
  Dense.suffix (start := 84) (count := 12) qQ05_96 pQ05_84

private noncomputable def vQ05_72 : Nat :=
  sevenBlock! Q 10765 21 0 5 72 12 vQ05_84

private theorem pQ05_72 :
    Dense.pack ((Q.drop 72).take 12) 10765 21 0 5 vQ05_84 = vQ05_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_72 : Dense.pack (Q.drop 72) 10765 21 0 5 0 = vQ05_72 :=
  Dense.suffix (start := 72) (count := 12) qQ05_84 pQ05_72

private noncomputable def vQ05_60 : Nat :=
  sevenBlock! Q 10765 21 0 5 60 12 vQ05_72

private theorem pQ05_60 :
    Dense.pack ((Q.drop 60).take 12) 10765 21 0 5 vQ05_72 = vQ05_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_60 : Dense.pack (Q.drop 60) 10765 21 0 5 0 = vQ05_60 :=
  Dense.suffix (start := 60) (count := 12) qQ05_72 pQ05_60

private noncomputable def vQ05_48 : Nat :=
  sevenBlock! Q 10765 21 0 5 48 12 vQ05_60

private theorem pQ05_48 :
    Dense.pack ((Q.drop 48).take 12) 10765 21 0 5 vQ05_60 = vQ05_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_48 : Dense.pack (Q.drop 48) 10765 21 0 5 0 = vQ05_48 :=
  Dense.suffix (start := 48) (count := 12) qQ05_60 pQ05_48

private noncomputable def vQ05_36 : Nat :=
  sevenBlock! Q 10765 21 0 5 36 12 vQ05_48

private theorem pQ05_36 :
    Dense.pack ((Q.drop 36).take 12) 10765 21 0 5 vQ05_48 = vQ05_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_36 : Dense.pack (Q.drop 36) 10765 21 0 5 0 = vQ05_36 :=
  Dense.suffix (start := 36) (count := 12) qQ05_48 pQ05_36

private noncomputable def vQ05_24 : Nat :=
  sevenBlock! Q 10765 21 0 5 24 12 vQ05_36

private theorem pQ05_24 :
    Dense.pack ((Q.drop 24).take 12) 10765 21 0 5 vQ05_36 = vQ05_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_24 : Dense.pack (Q.drop 24) 10765 21 0 5 0 = vQ05_24 :=
  Dense.suffix (start := 24) (count := 12) qQ05_36 pQ05_24

private noncomputable def vQ05_12 : Nat :=
  sevenBlock! Q 10765 21 0 5 12 12 vQ05_24

private theorem pQ05_12 :
    Dense.pack ((Q.drop 12).take 12) 10765 21 0 5 vQ05_24 = vQ05_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_12 : Dense.pack (Q.drop 12) 10765 21 0 5 0 = vQ05_12 :=
  Dense.suffix (start := 12) (count := 12) qQ05_24 pQ05_12

private theorem pQ05_0 :
    Dense.pack (Q.take 12) 10765 21 0 5 vQ05_12 = result05 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ05_0 : Dense.pack Q 10765 21 0 5 0 = result05 :=
  Dense.first (count := 12) qQ05_12 pQ05_0

theorem lightB05 : Dense.widePack P 10765 21 0 5 0 = Dense.widePack Q 10765 21 0 5 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP05_0,qQ05_0]

private noncomputable def vP06_192 : Nat :=
  sevenBlock! P 10765 12 0 6 192 3 0

private theorem qP06_192 : Dense.pack (P.drop 192) 10765 12 0 6 0 = vP06_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP06_180 : Nat :=
  sevenBlock! P 10765 12 0 6 180 12 vP06_192

private theorem pP06_180 :
    Dense.pack ((P.drop 180).take 12) 10765 12 0 6 vP06_192 = vP06_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_180 : Dense.pack (P.drop 180) 10765 12 0 6 0 = vP06_180 :=
  Dense.suffix (start := 180) (count := 12) qP06_192 pP06_180

private noncomputable def vP06_168 : Nat :=
  sevenBlock! P 10765 12 0 6 168 12 vP06_180

private theorem pP06_168 :
    Dense.pack ((P.drop 168).take 12) 10765 12 0 6 vP06_180 = vP06_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_168 : Dense.pack (P.drop 168) 10765 12 0 6 0 = vP06_168 :=
  Dense.suffix (start := 168) (count := 12) qP06_180 pP06_168

private noncomputable def vP06_156 : Nat :=
  sevenBlock! P 10765 12 0 6 156 12 vP06_168

private theorem pP06_156 :
    Dense.pack ((P.drop 156).take 12) 10765 12 0 6 vP06_168 = vP06_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_156 : Dense.pack (P.drop 156) 10765 12 0 6 0 = vP06_156 :=
  Dense.suffix (start := 156) (count := 12) qP06_168 pP06_156

private noncomputable def vP06_144 : Nat :=
  sevenBlock! P 10765 12 0 6 144 12 vP06_156

private theorem pP06_144 :
    Dense.pack ((P.drop 144).take 12) 10765 12 0 6 vP06_156 = vP06_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_144 : Dense.pack (P.drop 144) 10765 12 0 6 0 = vP06_144 :=
  Dense.suffix (start := 144) (count := 12) qP06_156 pP06_144

private noncomputable def vP06_132 : Nat :=
  sevenBlock! P 10765 12 0 6 132 12 vP06_144

private theorem pP06_132 :
    Dense.pack ((P.drop 132).take 12) 10765 12 0 6 vP06_144 = vP06_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_132 : Dense.pack (P.drop 132) 10765 12 0 6 0 = vP06_132 :=
  Dense.suffix (start := 132) (count := 12) qP06_144 pP06_132

private noncomputable def vP06_120 : Nat :=
  sevenBlock! P 10765 12 0 6 120 12 vP06_132

private theorem pP06_120 :
    Dense.pack ((P.drop 120).take 12) 10765 12 0 6 vP06_132 = vP06_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_120 : Dense.pack (P.drop 120) 10765 12 0 6 0 = vP06_120 :=
  Dense.suffix (start := 120) (count := 12) qP06_132 pP06_120

private noncomputable def vP06_108 : Nat :=
  sevenBlock! P 10765 12 0 6 108 12 vP06_120

private theorem pP06_108 :
    Dense.pack ((P.drop 108).take 12) 10765 12 0 6 vP06_120 = vP06_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_108 : Dense.pack (P.drop 108) 10765 12 0 6 0 = vP06_108 :=
  Dense.suffix (start := 108) (count := 12) qP06_120 pP06_108

private noncomputable def vP06_96 : Nat :=
  sevenBlock! P 10765 12 0 6 96 12 vP06_108

private theorem pP06_96 :
    Dense.pack ((P.drop 96).take 12) 10765 12 0 6 vP06_108 = vP06_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_96 : Dense.pack (P.drop 96) 10765 12 0 6 0 = vP06_96 :=
  Dense.suffix (start := 96) (count := 12) qP06_108 pP06_96

private noncomputable def vP06_84 : Nat :=
  sevenBlock! P 10765 12 0 6 84 12 vP06_96

private theorem pP06_84 :
    Dense.pack ((P.drop 84).take 12) 10765 12 0 6 vP06_96 = vP06_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_84 : Dense.pack (P.drop 84) 10765 12 0 6 0 = vP06_84 :=
  Dense.suffix (start := 84) (count := 12) qP06_96 pP06_84

private noncomputable def vP06_72 : Nat :=
  sevenBlock! P 10765 12 0 6 72 12 vP06_84

private theorem pP06_72 :
    Dense.pack ((P.drop 72).take 12) 10765 12 0 6 vP06_84 = vP06_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_72 : Dense.pack (P.drop 72) 10765 12 0 6 0 = vP06_72 :=
  Dense.suffix (start := 72) (count := 12) qP06_84 pP06_72

private noncomputable def vP06_60 : Nat :=
  sevenBlock! P 10765 12 0 6 60 12 vP06_72

private theorem pP06_60 :
    Dense.pack ((P.drop 60).take 12) 10765 12 0 6 vP06_72 = vP06_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_60 : Dense.pack (P.drop 60) 10765 12 0 6 0 = vP06_60 :=
  Dense.suffix (start := 60) (count := 12) qP06_72 pP06_60

private noncomputable def vP06_48 : Nat :=
  sevenBlock! P 10765 12 0 6 48 12 vP06_60

private theorem pP06_48 :
    Dense.pack ((P.drop 48).take 12) 10765 12 0 6 vP06_60 = vP06_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_48 : Dense.pack (P.drop 48) 10765 12 0 6 0 = vP06_48 :=
  Dense.suffix (start := 48) (count := 12) qP06_60 pP06_48

private noncomputable def vP06_36 : Nat :=
  sevenBlock! P 10765 12 0 6 36 12 vP06_48

private theorem pP06_36 :
    Dense.pack ((P.drop 36).take 12) 10765 12 0 6 vP06_48 = vP06_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_36 : Dense.pack (P.drop 36) 10765 12 0 6 0 = vP06_36 :=
  Dense.suffix (start := 36) (count := 12) qP06_48 pP06_36

private noncomputable def vP06_24 : Nat :=
  sevenBlock! P 10765 12 0 6 24 12 vP06_36

private theorem pP06_24 :
    Dense.pack ((P.drop 24).take 12) 10765 12 0 6 vP06_36 = vP06_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_24 : Dense.pack (P.drop 24) 10765 12 0 6 0 = vP06_24 :=
  Dense.suffix (start := 24) (count := 12) qP06_36 pP06_24

private noncomputable def vP06_12 : Nat :=
  sevenBlock! P 10765 12 0 6 12 12 vP06_24

private theorem pP06_12 :
    Dense.pack ((P.drop 12).take 12) 10765 12 0 6 vP06_24 = vP06_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_12 : Dense.pack (P.drop 12) 10765 12 0 6 0 = vP06_12 :=
  Dense.suffix (start := 12) (count := 12) qP06_24 pP06_12

private noncomputable def result06 : Nat :=
  sevenBlock! P 10765 12 0 6 0 12 vP06_12

private theorem pP06_0 :
    Dense.pack (P.take 12) 10765 12 0 6 vP06_12 = result06 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP06_0 : Dense.pack P 10765 12 0 6 0 = result06 :=
  Dense.first (count := 12) qP06_12 pP06_0

private noncomputable def vQ06_192 : Nat :=
  sevenBlock! Q 10765 12 0 6 192 3 0

private theorem qQ06_192 : Dense.pack (Q.drop 192) 10765 12 0 6 0 = vQ06_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ06_180 : Nat :=
  sevenBlock! Q 10765 12 0 6 180 12 vQ06_192

private theorem pQ06_180 :
    Dense.pack ((Q.drop 180).take 12) 10765 12 0 6 vQ06_192 = vQ06_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_180 : Dense.pack (Q.drop 180) 10765 12 0 6 0 = vQ06_180 :=
  Dense.suffix (start := 180) (count := 12) qQ06_192 pQ06_180

private noncomputable def vQ06_168 : Nat :=
  sevenBlock! Q 10765 12 0 6 168 12 vQ06_180

private theorem pQ06_168 :
    Dense.pack ((Q.drop 168).take 12) 10765 12 0 6 vQ06_180 = vQ06_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_168 : Dense.pack (Q.drop 168) 10765 12 0 6 0 = vQ06_168 :=
  Dense.suffix (start := 168) (count := 12) qQ06_180 pQ06_168

private noncomputable def vQ06_156 : Nat :=
  sevenBlock! Q 10765 12 0 6 156 12 vQ06_168

private theorem pQ06_156 :
    Dense.pack ((Q.drop 156).take 12) 10765 12 0 6 vQ06_168 = vQ06_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_156 : Dense.pack (Q.drop 156) 10765 12 0 6 0 = vQ06_156 :=
  Dense.suffix (start := 156) (count := 12) qQ06_168 pQ06_156

private noncomputable def vQ06_144 : Nat :=
  sevenBlock! Q 10765 12 0 6 144 12 vQ06_156

private theorem pQ06_144 :
    Dense.pack ((Q.drop 144).take 12) 10765 12 0 6 vQ06_156 = vQ06_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_144 : Dense.pack (Q.drop 144) 10765 12 0 6 0 = vQ06_144 :=
  Dense.suffix (start := 144) (count := 12) qQ06_156 pQ06_144

private noncomputable def vQ06_132 : Nat :=
  sevenBlock! Q 10765 12 0 6 132 12 vQ06_144

private theorem pQ06_132 :
    Dense.pack ((Q.drop 132).take 12) 10765 12 0 6 vQ06_144 = vQ06_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_132 : Dense.pack (Q.drop 132) 10765 12 0 6 0 = vQ06_132 :=
  Dense.suffix (start := 132) (count := 12) qQ06_144 pQ06_132

private noncomputable def vQ06_120 : Nat :=
  sevenBlock! Q 10765 12 0 6 120 12 vQ06_132

private theorem pQ06_120 :
    Dense.pack ((Q.drop 120).take 12) 10765 12 0 6 vQ06_132 = vQ06_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_120 : Dense.pack (Q.drop 120) 10765 12 0 6 0 = vQ06_120 :=
  Dense.suffix (start := 120) (count := 12) qQ06_132 pQ06_120

private noncomputable def vQ06_108 : Nat :=
  sevenBlock! Q 10765 12 0 6 108 12 vQ06_120

private theorem pQ06_108 :
    Dense.pack ((Q.drop 108).take 12) 10765 12 0 6 vQ06_120 = vQ06_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_108 : Dense.pack (Q.drop 108) 10765 12 0 6 0 = vQ06_108 :=
  Dense.suffix (start := 108) (count := 12) qQ06_120 pQ06_108

private noncomputable def vQ06_96 : Nat :=
  sevenBlock! Q 10765 12 0 6 96 12 vQ06_108

private theorem pQ06_96 :
    Dense.pack ((Q.drop 96).take 12) 10765 12 0 6 vQ06_108 = vQ06_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_96 : Dense.pack (Q.drop 96) 10765 12 0 6 0 = vQ06_96 :=
  Dense.suffix (start := 96) (count := 12) qQ06_108 pQ06_96

private noncomputable def vQ06_84 : Nat :=
  sevenBlock! Q 10765 12 0 6 84 12 vQ06_96

private theorem pQ06_84 :
    Dense.pack ((Q.drop 84).take 12) 10765 12 0 6 vQ06_96 = vQ06_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_84 : Dense.pack (Q.drop 84) 10765 12 0 6 0 = vQ06_84 :=
  Dense.suffix (start := 84) (count := 12) qQ06_96 pQ06_84

private noncomputable def vQ06_72 : Nat :=
  sevenBlock! Q 10765 12 0 6 72 12 vQ06_84

private theorem pQ06_72 :
    Dense.pack ((Q.drop 72).take 12) 10765 12 0 6 vQ06_84 = vQ06_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_72 : Dense.pack (Q.drop 72) 10765 12 0 6 0 = vQ06_72 :=
  Dense.suffix (start := 72) (count := 12) qQ06_84 pQ06_72

private noncomputable def vQ06_60 : Nat :=
  sevenBlock! Q 10765 12 0 6 60 12 vQ06_72

private theorem pQ06_60 :
    Dense.pack ((Q.drop 60).take 12) 10765 12 0 6 vQ06_72 = vQ06_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_60 : Dense.pack (Q.drop 60) 10765 12 0 6 0 = vQ06_60 :=
  Dense.suffix (start := 60) (count := 12) qQ06_72 pQ06_60

private noncomputable def vQ06_48 : Nat :=
  sevenBlock! Q 10765 12 0 6 48 12 vQ06_60

private theorem pQ06_48 :
    Dense.pack ((Q.drop 48).take 12) 10765 12 0 6 vQ06_60 = vQ06_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_48 : Dense.pack (Q.drop 48) 10765 12 0 6 0 = vQ06_48 :=
  Dense.suffix (start := 48) (count := 12) qQ06_60 pQ06_48

private noncomputable def vQ06_36 : Nat :=
  sevenBlock! Q 10765 12 0 6 36 12 vQ06_48

private theorem pQ06_36 :
    Dense.pack ((Q.drop 36).take 12) 10765 12 0 6 vQ06_48 = vQ06_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_36 : Dense.pack (Q.drop 36) 10765 12 0 6 0 = vQ06_36 :=
  Dense.suffix (start := 36) (count := 12) qQ06_48 pQ06_36

private noncomputable def vQ06_24 : Nat :=
  sevenBlock! Q 10765 12 0 6 24 12 vQ06_36

private theorem pQ06_24 :
    Dense.pack ((Q.drop 24).take 12) 10765 12 0 6 vQ06_36 = vQ06_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_24 : Dense.pack (Q.drop 24) 10765 12 0 6 0 = vQ06_24 :=
  Dense.suffix (start := 24) (count := 12) qQ06_36 pQ06_24

private noncomputable def vQ06_12 : Nat :=
  sevenBlock! Q 10765 12 0 6 12 12 vQ06_24

private theorem pQ06_12 :
    Dense.pack ((Q.drop 12).take 12) 10765 12 0 6 vQ06_24 = vQ06_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_12 : Dense.pack (Q.drop 12) 10765 12 0 6 0 = vQ06_12 :=
  Dense.suffix (start := 12) (count := 12) qQ06_24 pQ06_12

private theorem pQ06_0 :
    Dense.pack (Q.take 12) 10765 12 0 6 vQ06_12 = result06 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ06_0 : Dense.pack Q 10765 12 0 6 0 = result06 :=
  Dense.first (count := 12) qQ06_12 pQ06_0

theorem lightB06 : Dense.widePack P 10765 12 0 6 0 = Dense.widePack Q 10765 12 0 6 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP06_0,qQ06_0]

private noncomputable def vP07_192 : Nat :=
  sevenBlock! P 10765 5 0 7 192 3 0

private theorem qP07_192 : Dense.pack (P.drop 192) 10765 5 0 7 0 = vP07_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vP07_180 : Nat :=
  sevenBlock! P 10765 5 0 7 180 12 vP07_192

private theorem pP07_180 :
    Dense.pack ((P.drop 180).take 12) 10765 5 0 7 vP07_192 = vP07_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_180 : Dense.pack (P.drop 180) 10765 5 0 7 0 = vP07_180 :=
  Dense.suffix (start := 180) (count := 12) qP07_192 pP07_180

private noncomputable def vP07_168 : Nat :=
  sevenBlock! P 10765 5 0 7 168 12 vP07_180

private theorem pP07_168 :
    Dense.pack ((P.drop 168).take 12) 10765 5 0 7 vP07_180 = vP07_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_168 : Dense.pack (P.drop 168) 10765 5 0 7 0 = vP07_168 :=
  Dense.suffix (start := 168) (count := 12) qP07_180 pP07_168

private noncomputable def vP07_156 : Nat :=
  sevenBlock! P 10765 5 0 7 156 12 vP07_168

private theorem pP07_156 :
    Dense.pack ((P.drop 156).take 12) 10765 5 0 7 vP07_168 = vP07_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_156 : Dense.pack (P.drop 156) 10765 5 0 7 0 = vP07_156 :=
  Dense.suffix (start := 156) (count := 12) qP07_168 pP07_156

private noncomputable def vP07_144 : Nat :=
  sevenBlock! P 10765 5 0 7 144 12 vP07_156

private theorem pP07_144 :
    Dense.pack ((P.drop 144).take 12) 10765 5 0 7 vP07_156 = vP07_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_144 : Dense.pack (P.drop 144) 10765 5 0 7 0 = vP07_144 :=
  Dense.suffix (start := 144) (count := 12) qP07_156 pP07_144

private noncomputable def vP07_132 : Nat :=
  sevenBlock! P 10765 5 0 7 132 12 vP07_144

private theorem pP07_132 :
    Dense.pack ((P.drop 132).take 12) 10765 5 0 7 vP07_144 = vP07_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_132 : Dense.pack (P.drop 132) 10765 5 0 7 0 = vP07_132 :=
  Dense.suffix (start := 132) (count := 12) qP07_144 pP07_132

private noncomputable def vP07_120 : Nat :=
  sevenBlock! P 10765 5 0 7 120 12 vP07_132

private theorem pP07_120 :
    Dense.pack ((P.drop 120).take 12) 10765 5 0 7 vP07_132 = vP07_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_120 : Dense.pack (P.drop 120) 10765 5 0 7 0 = vP07_120 :=
  Dense.suffix (start := 120) (count := 12) qP07_132 pP07_120

private noncomputable def vP07_108 : Nat :=
  sevenBlock! P 10765 5 0 7 108 12 vP07_120

private theorem pP07_108 :
    Dense.pack ((P.drop 108).take 12) 10765 5 0 7 vP07_120 = vP07_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_108 : Dense.pack (P.drop 108) 10765 5 0 7 0 = vP07_108 :=
  Dense.suffix (start := 108) (count := 12) qP07_120 pP07_108

private noncomputable def vP07_96 : Nat :=
  sevenBlock! P 10765 5 0 7 96 12 vP07_108

private theorem pP07_96 :
    Dense.pack ((P.drop 96).take 12) 10765 5 0 7 vP07_108 = vP07_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_96 : Dense.pack (P.drop 96) 10765 5 0 7 0 = vP07_96 :=
  Dense.suffix (start := 96) (count := 12) qP07_108 pP07_96

private noncomputable def vP07_84 : Nat :=
  sevenBlock! P 10765 5 0 7 84 12 vP07_96

private theorem pP07_84 :
    Dense.pack ((P.drop 84).take 12) 10765 5 0 7 vP07_96 = vP07_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_84 : Dense.pack (P.drop 84) 10765 5 0 7 0 = vP07_84 :=
  Dense.suffix (start := 84) (count := 12) qP07_96 pP07_84

private noncomputable def vP07_72 : Nat :=
  sevenBlock! P 10765 5 0 7 72 12 vP07_84

private theorem pP07_72 :
    Dense.pack ((P.drop 72).take 12) 10765 5 0 7 vP07_84 = vP07_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_72 : Dense.pack (P.drop 72) 10765 5 0 7 0 = vP07_72 :=
  Dense.suffix (start := 72) (count := 12) qP07_84 pP07_72

private noncomputable def vP07_60 : Nat :=
  sevenBlock! P 10765 5 0 7 60 12 vP07_72

private theorem pP07_60 :
    Dense.pack ((P.drop 60).take 12) 10765 5 0 7 vP07_72 = vP07_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_60 : Dense.pack (P.drop 60) 10765 5 0 7 0 = vP07_60 :=
  Dense.suffix (start := 60) (count := 12) qP07_72 pP07_60

private noncomputable def vP07_48 : Nat :=
  sevenBlock! P 10765 5 0 7 48 12 vP07_60

private theorem pP07_48 :
    Dense.pack ((P.drop 48).take 12) 10765 5 0 7 vP07_60 = vP07_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_48 : Dense.pack (P.drop 48) 10765 5 0 7 0 = vP07_48 :=
  Dense.suffix (start := 48) (count := 12) qP07_60 pP07_48

private noncomputable def vP07_36 : Nat :=
  sevenBlock! P 10765 5 0 7 36 12 vP07_48

private theorem pP07_36 :
    Dense.pack ((P.drop 36).take 12) 10765 5 0 7 vP07_48 = vP07_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_36 : Dense.pack (P.drop 36) 10765 5 0 7 0 = vP07_36 :=
  Dense.suffix (start := 36) (count := 12) qP07_48 pP07_36

private noncomputable def vP07_24 : Nat :=
  sevenBlock! P 10765 5 0 7 24 12 vP07_36

private theorem pP07_24 :
    Dense.pack ((P.drop 24).take 12) 10765 5 0 7 vP07_36 = vP07_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_24 : Dense.pack (P.drop 24) 10765 5 0 7 0 = vP07_24 :=
  Dense.suffix (start := 24) (count := 12) qP07_36 pP07_24

private noncomputable def vP07_12 : Nat :=
  sevenBlock! P 10765 5 0 7 12 12 vP07_24

private theorem pP07_12 :
    Dense.pack ((P.drop 12).take 12) 10765 5 0 7 vP07_24 = vP07_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_12 : Dense.pack (P.drop 12) 10765 5 0 7 0 = vP07_12 :=
  Dense.suffix (start := 12) (count := 12) qP07_24 pP07_12

private noncomputable def result07 : Nat :=
  sevenBlock! P 10765 5 0 7 0 12 vP07_12

private theorem pP07_0 :
    Dense.pack (P.take 12) 10765 5 0 7 vP07_12 = result07 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qP07_0 : Dense.pack P 10765 5 0 7 0 = result07 :=
  Dense.first (count := 12) qP07_12 pP07_0

private noncomputable def vQ07_192 : Nat :=
  sevenBlock! Q 10765 5 0 7 192 3 0

private theorem qQ07_192 : Dense.pack (Q.drop 192) 10765 5 0 7 0 = vQ07_192 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private noncomputable def vQ07_180 : Nat :=
  sevenBlock! Q 10765 5 0 7 180 12 vQ07_192

private theorem pQ07_180 :
    Dense.pack ((Q.drop 180).take 12) 10765 5 0 7 vQ07_192 = vQ07_180 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_180 : Dense.pack (Q.drop 180) 10765 5 0 7 0 = vQ07_180 :=
  Dense.suffix (start := 180) (count := 12) qQ07_192 pQ07_180

private noncomputable def vQ07_168 : Nat :=
  sevenBlock! Q 10765 5 0 7 168 12 vQ07_180

private theorem pQ07_168 :
    Dense.pack ((Q.drop 168).take 12) 10765 5 0 7 vQ07_180 = vQ07_168 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_168 : Dense.pack (Q.drop 168) 10765 5 0 7 0 = vQ07_168 :=
  Dense.suffix (start := 168) (count := 12) qQ07_180 pQ07_168

private noncomputable def vQ07_156 : Nat :=
  sevenBlock! Q 10765 5 0 7 156 12 vQ07_168

private theorem pQ07_156 :
    Dense.pack ((Q.drop 156).take 12) 10765 5 0 7 vQ07_168 = vQ07_156 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_156 : Dense.pack (Q.drop 156) 10765 5 0 7 0 = vQ07_156 :=
  Dense.suffix (start := 156) (count := 12) qQ07_168 pQ07_156

private noncomputable def vQ07_144 : Nat :=
  sevenBlock! Q 10765 5 0 7 144 12 vQ07_156

private theorem pQ07_144 :
    Dense.pack ((Q.drop 144).take 12) 10765 5 0 7 vQ07_156 = vQ07_144 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_144 : Dense.pack (Q.drop 144) 10765 5 0 7 0 = vQ07_144 :=
  Dense.suffix (start := 144) (count := 12) qQ07_156 pQ07_144

private noncomputable def vQ07_132 : Nat :=
  sevenBlock! Q 10765 5 0 7 132 12 vQ07_144

private theorem pQ07_132 :
    Dense.pack ((Q.drop 132).take 12) 10765 5 0 7 vQ07_144 = vQ07_132 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_132 : Dense.pack (Q.drop 132) 10765 5 0 7 0 = vQ07_132 :=
  Dense.suffix (start := 132) (count := 12) qQ07_144 pQ07_132

private noncomputable def vQ07_120 : Nat :=
  sevenBlock! Q 10765 5 0 7 120 12 vQ07_132

private theorem pQ07_120 :
    Dense.pack ((Q.drop 120).take 12) 10765 5 0 7 vQ07_132 = vQ07_120 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_120 : Dense.pack (Q.drop 120) 10765 5 0 7 0 = vQ07_120 :=
  Dense.suffix (start := 120) (count := 12) qQ07_132 pQ07_120

private noncomputable def vQ07_108 : Nat :=
  sevenBlock! Q 10765 5 0 7 108 12 vQ07_120

private theorem pQ07_108 :
    Dense.pack ((Q.drop 108).take 12) 10765 5 0 7 vQ07_120 = vQ07_108 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_108 : Dense.pack (Q.drop 108) 10765 5 0 7 0 = vQ07_108 :=
  Dense.suffix (start := 108) (count := 12) qQ07_120 pQ07_108

private noncomputable def vQ07_96 : Nat :=
  sevenBlock! Q 10765 5 0 7 96 12 vQ07_108

private theorem pQ07_96 :
    Dense.pack ((Q.drop 96).take 12) 10765 5 0 7 vQ07_108 = vQ07_96 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_96 : Dense.pack (Q.drop 96) 10765 5 0 7 0 = vQ07_96 :=
  Dense.suffix (start := 96) (count := 12) qQ07_108 pQ07_96

private noncomputable def vQ07_84 : Nat :=
  sevenBlock! Q 10765 5 0 7 84 12 vQ07_96

private theorem pQ07_84 :
    Dense.pack ((Q.drop 84).take 12) 10765 5 0 7 vQ07_96 = vQ07_84 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_84 : Dense.pack (Q.drop 84) 10765 5 0 7 0 = vQ07_84 :=
  Dense.suffix (start := 84) (count := 12) qQ07_96 pQ07_84

private noncomputable def vQ07_72 : Nat :=
  sevenBlock! Q 10765 5 0 7 72 12 vQ07_84

private theorem pQ07_72 :
    Dense.pack ((Q.drop 72).take 12) 10765 5 0 7 vQ07_84 = vQ07_72 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_72 : Dense.pack (Q.drop 72) 10765 5 0 7 0 = vQ07_72 :=
  Dense.suffix (start := 72) (count := 12) qQ07_84 pQ07_72

private noncomputable def vQ07_60 : Nat :=
  sevenBlock! Q 10765 5 0 7 60 12 vQ07_72

private theorem pQ07_60 :
    Dense.pack ((Q.drop 60).take 12) 10765 5 0 7 vQ07_72 = vQ07_60 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_60 : Dense.pack (Q.drop 60) 10765 5 0 7 0 = vQ07_60 :=
  Dense.suffix (start := 60) (count := 12) qQ07_72 pQ07_60

private noncomputable def vQ07_48 : Nat :=
  sevenBlock! Q 10765 5 0 7 48 12 vQ07_60

private theorem pQ07_48 :
    Dense.pack ((Q.drop 48).take 12) 10765 5 0 7 vQ07_60 = vQ07_48 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_48 : Dense.pack (Q.drop 48) 10765 5 0 7 0 = vQ07_48 :=
  Dense.suffix (start := 48) (count := 12) qQ07_60 pQ07_48

private noncomputable def vQ07_36 : Nat :=
  sevenBlock! Q 10765 5 0 7 36 12 vQ07_48

private theorem pQ07_36 :
    Dense.pack ((Q.drop 36).take 12) 10765 5 0 7 vQ07_48 = vQ07_36 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_36 : Dense.pack (Q.drop 36) 10765 5 0 7 0 = vQ07_36 :=
  Dense.suffix (start := 36) (count := 12) qQ07_48 pQ07_36

private noncomputable def vQ07_24 : Nat :=
  sevenBlock! Q 10765 5 0 7 24 12 vQ07_36

private theorem pQ07_24 :
    Dense.pack ((Q.drop 24).take 12) 10765 5 0 7 vQ07_36 = vQ07_24 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_24 : Dense.pack (Q.drop 24) 10765 5 0 7 0 = vQ07_24 :=
  Dense.suffix (start := 24) (count := 12) qQ07_36 pQ07_24

private noncomputable def vQ07_12 : Nat :=
  sevenBlock! Q 10765 5 0 7 12 12 vQ07_24

private theorem pQ07_12 :
    Dense.pack ((Q.drop 12).take 12) 10765 5 0 7 vQ07_24 = vQ07_12 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_12 : Dense.pack (Q.drop 12) 10765 5 0 7 0 = vQ07_12 :=
  Dense.suffix (start := 12) (count := 12) qQ07_24 pQ07_12

private theorem pQ07_0 :
    Dense.pack (Q.take 12) 10765 5 0 7 vQ07_12 = result07 := by
  rw [← Dense.widePack_eq]
  decide +kernel

private theorem qQ07_0 : Dense.pack Q 10765 5 0 7 0 = result07 :=
  Dense.first (count := 12) qQ07_12 pQ07_0

theorem lightB07 : Dense.widePack P 10765 5 0 7 0 = Dense.widePack Q 10765 5 0 7 0 := by
  rw [Dense.widePack_eq,Dense.widePack_eq,qP07_0,qQ07_0]

end Erdos699.Peaks.Eight.Ord0341.P194
