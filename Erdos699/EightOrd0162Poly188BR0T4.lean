module

public import Erdos699.EightOrd0162Poly188BData

/-!
# Taylor check at (0, 4) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP04_184 : Nat :=
  fastBlock! P 11946 40 0 4 184 5 0

private theorem qP04_184 : Nodes.pack (P.drop 184) 11946 40 0 4 0 = vP04_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP04_176 : Nat :=
  fastBlock! P 11946 40 0 4 176 8 vP04_184

private theorem pP04_176 :
    Nodes.pack ((P.drop 176).take 8) 11946 40 0 4 vP04_184 = vP04_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_176 : Nodes.pack (P.drop 176) 11946 40 0 4 0 = vP04_176 :=
  Nodes.suffix (start := 176) (count := 8) qP04_184 pP04_176

private noncomputable def vP04_168 : Nat :=
  fastBlock! P 11946 40 0 4 168 8 vP04_176

private theorem pP04_168 :
    Nodes.pack ((P.drop 168).take 8) 11946 40 0 4 vP04_176 = vP04_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_168 : Nodes.pack (P.drop 168) 11946 40 0 4 0 = vP04_168 :=
  Nodes.suffix (start := 168) (count := 8) qP04_176 pP04_168

private noncomputable def vP04_160 : Nat :=
  fastBlock! P 11946 40 0 4 160 8 vP04_168

private theorem pP04_160 :
    Nodes.pack ((P.drop 160).take 8) 11946 40 0 4 vP04_168 = vP04_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_160 : Nodes.pack (P.drop 160) 11946 40 0 4 0 = vP04_160 :=
  Nodes.suffix (start := 160) (count := 8) qP04_168 pP04_160

private noncomputable def vP04_152 : Nat :=
  fastBlock! P 11946 40 0 4 152 8 vP04_160

private theorem pP04_152 :
    Nodes.pack ((P.drop 152).take 8) 11946 40 0 4 vP04_160 = vP04_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_152 : Nodes.pack (P.drop 152) 11946 40 0 4 0 = vP04_152 :=
  Nodes.suffix (start := 152) (count := 8) qP04_160 pP04_152

private noncomputable def vP04_144 : Nat :=
  fastBlock! P 11946 40 0 4 144 8 vP04_152

private theorem pP04_144 :
    Nodes.pack ((P.drop 144).take 8) 11946 40 0 4 vP04_152 = vP04_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_144 : Nodes.pack (P.drop 144) 11946 40 0 4 0 = vP04_144 :=
  Nodes.suffix (start := 144) (count := 8) qP04_152 pP04_144

private noncomputable def vP04_136 : Nat :=
  fastBlock! P 11946 40 0 4 136 8 vP04_144

private theorem pP04_136 :
    Nodes.pack ((P.drop 136).take 8) 11946 40 0 4 vP04_144 = vP04_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_136 : Nodes.pack (P.drop 136) 11946 40 0 4 0 = vP04_136 :=
  Nodes.suffix (start := 136) (count := 8) qP04_144 pP04_136

private noncomputable def vP04_128 : Nat :=
  fastBlock! P 11946 40 0 4 128 8 vP04_136

private theorem pP04_128 :
    Nodes.pack ((P.drop 128).take 8) 11946 40 0 4 vP04_136 = vP04_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_128 : Nodes.pack (P.drop 128) 11946 40 0 4 0 = vP04_128 :=
  Nodes.suffix (start := 128) (count := 8) qP04_136 pP04_128

private noncomputable def vP04_120 : Nat :=
  fastBlock! P 11946 40 0 4 120 8 vP04_128

private theorem pP04_120 :
    Nodes.pack ((P.drop 120).take 8) 11946 40 0 4 vP04_128 = vP04_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_120 : Nodes.pack (P.drop 120) 11946 40 0 4 0 = vP04_120 :=
  Nodes.suffix (start := 120) (count := 8) qP04_128 pP04_120

private noncomputable def vP04_112 : Nat :=
  fastBlock! P 11946 40 0 4 112 8 vP04_120

private theorem pP04_112 :
    Nodes.pack ((P.drop 112).take 8) 11946 40 0 4 vP04_120 = vP04_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_112 : Nodes.pack (P.drop 112) 11946 40 0 4 0 = vP04_112 :=
  Nodes.suffix (start := 112) (count := 8) qP04_120 pP04_112

private noncomputable def vP04_104 : Nat :=
  fastBlock! P 11946 40 0 4 104 8 vP04_112

private theorem pP04_104 :
    Nodes.pack ((P.drop 104).take 8) 11946 40 0 4 vP04_112 = vP04_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_104 : Nodes.pack (P.drop 104) 11946 40 0 4 0 = vP04_104 :=
  Nodes.suffix (start := 104) (count := 8) qP04_112 pP04_104

private noncomputable def vP04_96 : Nat :=
  fastBlock! P 11946 40 0 4 96 8 vP04_104

private theorem pP04_96 :
    Nodes.pack ((P.drop 96).take 8) 11946 40 0 4 vP04_104 = vP04_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_96 : Nodes.pack (P.drop 96) 11946 40 0 4 0 = vP04_96 :=
  Nodes.suffix (start := 96) (count := 8) qP04_104 pP04_96

private noncomputable def vP04_88 : Nat :=
  fastBlock! P 11946 40 0 4 88 8 vP04_96

private theorem pP04_88 :
    Nodes.pack ((P.drop 88).take 8) 11946 40 0 4 vP04_96 = vP04_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_88 : Nodes.pack (P.drop 88) 11946 40 0 4 0 = vP04_88 :=
  Nodes.suffix (start := 88) (count := 8) qP04_96 pP04_88

private noncomputable def vP04_80 : Nat :=
  fastBlock! P 11946 40 0 4 80 8 vP04_88

private theorem pP04_80 :
    Nodes.pack ((P.drop 80).take 8) 11946 40 0 4 vP04_88 = vP04_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_80 : Nodes.pack (P.drop 80) 11946 40 0 4 0 = vP04_80 :=
  Nodes.suffix (start := 80) (count := 8) qP04_88 pP04_80

private noncomputable def vP04_72 : Nat :=
  fastBlock! P 11946 40 0 4 72 8 vP04_80

private theorem pP04_72 :
    Nodes.pack ((P.drop 72).take 8) 11946 40 0 4 vP04_80 = vP04_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_72 : Nodes.pack (P.drop 72) 11946 40 0 4 0 = vP04_72 :=
  Nodes.suffix (start := 72) (count := 8) qP04_80 pP04_72

private noncomputable def vP04_64 : Nat :=
  fastBlock! P 11946 40 0 4 64 8 vP04_72

private theorem pP04_64 :
    Nodes.pack ((P.drop 64).take 8) 11946 40 0 4 vP04_72 = vP04_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_64 : Nodes.pack (P.drop 64) 11946 40 0 4 0 = vP04_64 :=
  Nodes.suffix (start := 64) (count := 8) qP04_72 pP04_64

private noncomputable def vP04_56 : Nat :=
  fastBlock! P 11946 40 0 4 56 8 vP04_64

private theorem pP04_56 :
    Nodes.pack ((P.drop 56).take 8) 11946 40 0 4 vP04_64 = vP04_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_56 : Nodes.pack (P.drop 56) 11946 40 0 4 0 = vP04_56 :=
  Nodes.suffix (start := 56) (count := 8) qP04_64 pP04_56

private noncomputable def vP04_48 : Nat :=
  fastBlock! P 11946 40 0 4 48 8 vP04_56

private theorem pP04_48 :
    Nodes.pack ((P.drop 48).take 8) 11946 40 0 4 vP04_56 = vP04_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_48 : Nodes.pack (P.drop 48) 11946 40 0 4 0 = vP04_48 :=
  Nodes.suffix (start := 48) (count := 8) qP04_56 pP04_48

private noncomputable def vP04_40 : Nat :=
  fastBlock! P 11946 40 0 4 40 8 vP04_48

private theorem pP04_40 :
    Nodes.pack ((P.drop 40).take 8) 11946 40 0 4 vP04_48 = vP04_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_40 : Nodes.pack (P.drop 40) 11946 40 0 4 0 = vP04_40 :=
  Nodes.suffix (start := 40) (count := 8) qP04_48 pP04_40

private noncomputable def vP04_32 : Nat :=
  fastBlock! P 11946 40 0 4 32 8 vP04_40

private theorem pP04_32 :
    Nodes.pack ((P.drop 32).take 8) 11946 40 0 4 vP04_40 = vP04_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_32 : Nodes.pack (P.drop 32) 11946 40 0 4 0 = vP04_32 :=
  Nodes.suffix (start := 32) (count := 8) qP04_40 pP04_32

private noncomputable def vP04_24 : Nat :=
  fastBlock! P 11946 40 0 4 24 8 vP04_32

private theorem pP04_24 :
    Nodes.pack ((P.drop 24).take 8) 11946 40 0 4 vP04_32 = vP04_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_24 : Nodes.pack (P.drop 24) 11946 40 0 4 0 = vP04_24 :=
  Nodes.suffix (start := 24) (count := 8) qP04_32 pP04_24

private noncomputable def vP04_16 : Nat :=
  fastBlock! P 11946 40 0 4 16 8 vP04_24

private theorem pP04_16 :
    Nodes.pack ((P.drop 16).take 8) 11946 40 0 4 vP04_24 = vP04_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_16 : Nodes.pack (P.drop 16) 11946 40 0 4 0 = vP04_16 :=
  Nodes.suffix (start := 16) (count := 8) qP04_24 pP04_16

private noncomputable def vP04_8 : Nat :=
  fastBlock! P 11946 40 0 4 8 8 vP04_16

private theorem pP04_8 :
    Nodes.pack ((P.drop 8).take 8) 11946 40 0 4 vP04_16 = vP04_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_8 : Nodes.pack (P.drop 8) 11946 40 0 4 0 = vP04_8 :=
  Nodes.suffix (start := 8) (count := 8) qP04_16 pP04_8

private noncomputable def vP04_0 : Nat :=
  fastBlock! P 11946 40 0 4 0 8 vP04_8

private theorem pP04_0 :
    Nodes.pack (P.take 8) 11946 40 0 4 vP04_8 = vP04_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP04_0 : Nodes.pack P 11946 40 0 4 0 = vP04_0 :=
  Nodes.first (count := 8) qP04_8 pP04_0

private noncomputable def vQ04_184 : Nat :=
  fastBlock! Q 11946 40 0 4 184 5 0

private theorem qQ04_184 : Nodes.pack (Q.drop 184) 11946 40 0 4 0 = vQ04_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ04_176 : Nat :=
  fastBlock! Q 11946 40 0 4 176 8 vQ04_184

private theorem pQ04_176 :
    Nodes.pack ((Q.drop 176).take 8) 11946 40 0 4 vQ04_184 = vQ04_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_176 : Nodes.pack (Q.drop 176) 11946 40 0 4 0 = vQ04_176 :=
  Nodes.suffix (start := 176) (count := 8) qQ04_184 pQ04_176

private noncomputable def vQ04_168 : Nat :=
  fastBlock! Q 11946 40 0 4 168 8 vQ04_176

private theorem pQ04_168 :
    Nodes.pack ((Q.drop 168).take 8) 11946 40 0 4 vQ04_176 = vQ04_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_168 : Nodes.pack (Q.drop 168) 11946 40 0 4 0 = vQ04_168 :=
  Nodes.suffix (start := 168) (count := 8) qQ04_176 pQ04_168

private noncomputable def vQ04_160 : Nat :=
  fastBlock! Q 11946 40 0 4 160 8 vQ04_168

private theorem pQ04_160 :
    Nodes.pack ((Q.drop 160).take 8) 11946 40 0 4 vQ04_168 = vQ04_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_160 : Nodes.pack (Q.drop 160) 11946 40 0 4 0 = vQ04_160 :=
  Nodes.suffix (start := 160) (count := 8) qQ04_168 pQ04_160

private noncomputable def vQ04_152 : Nat :=
  fastBlock! Q 11946 40 0 4 152 8 vQ04_160

private theorem pQ04_152 :
    Nodes.pack ((Q.drop 152).take 8) 11946 40 0 4 vQ04_160 = vQ04_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_152 : Nodes.pack (Q.drop 152) 11946 40 0 4 0 = vQ04_152 :=
  Nodes.suffix (start := 152) (count := 8) qQ04_160 pQ04_152

private noncomputable def vQ04_144 : Nat :=
  fastBlock! Q 11946 40 0 4 144 8 vQ04_152

private theorem pQ04_144 :
    Nodes.pack ((Q.drop 144).take 8) 11946 40 0 4 vQ04_152 = vQ04_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_144 : Nodes.pack (Q.drop 144) 11946 40 0 4 0 = vQ04_144 :=
  Nodes.suffix (start := 144) (count := 8) qQ04_152 pQ04_144

private noncomputable def vQ04_136 : Nat :=
  fastBlock! Q 11946 40 0 4 136 8 vQ04_144

private theorem pQ04_136 :
    Nodes.pack ((Q.drop 136).take 8) 11946 40 0 4 vQ04_144 = vQ04_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_136 : Nodes.pack (Q.drop 136) 11946 40 0 4 0 = vQ04_136 :=
  Nodes.suffix (start := 136) (count := 8) qQ04_144 pQ04_136

private noncomputable def vQ04_128 : Nat :=
  fastBlock! Q 11946 40 0 4 128 8 vQ04_136

private theorem pQ04_128 :
    Nodes.pack ((Q.drop 128).take 8) 11946 40 0 4 vQ04_136 = vQ04_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_128 : Nodes.pack (Q.drop 128) 11946 40 0 4 0 = vQ04_128 :=
  Nodes.suffix (start := 128) (count := 8) qQ04_136 pQ04_128

private noncomputable def vQ04_120 : Nat :=
  fastBlock! Q 11946 40 0 4 120 8 vQ04_128

private theorem pQ04_120 :
    Nodes.pack ((Q.drop 120).take 8) 11946 40 0 4 vQ04_128 = vQ04_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_120 : Nodes.pack (Q.drop 120) 11946 40 0 4 0 = vQ04_120 :=
  Nodes.suffix (start := 120) (count := 8) qQ04_128 pQ04_120

private noncomputable def vQ04_112 : Nat :=
  fastBlock! Q 11946 40 0 4 112 8 vQ04_120

private theorem pQ04_112 :
    Nodes.pack ((Q.drop 112).take 8) 11946 40 0 4 vQ04_120 = vQ04_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_112 : Nodes.pack (Q.drop 112) 11946 40 0 4 0 = vQ04_112 :=
  Nodes.suffix (start := 112) (count := 8) qQ04_120 pQ04_112

private noncomputable def vQ04_104 : Nat :=
  fastBlock! Q 11946 40 0 4 104 8 vQ04_112

private theorem pQ04_104 :
    Nodes.pack ((Q.drop 104).take 8) 11946 40 0 4 vQ04_112 = vQ04_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_104 : Nodes.pack (Q.drop 104) 11946 40 0 4 0 = vQ04_104 :=
  Nodes.suffix (start := 104) (count := 8) qQ04_112 pQ04_104

private noncomputable def vQ04_96 : Nat :=
  fastBlock! Q 11946 40 0 4 96 8 vQ04_104

private theorem pQ04_96 :
    Nodes.pack ((Q.drop 96).take 8) 11946 40 0 4 vQ04_104 = vQ04_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_96 : Nodes.pack (Q.drop 96) 11946 40 0 4 0 = vQ04_96 :=
  Nodes.suffix (start := 96) (count := 8) qQ04_104 pQ04_96

private noncomputable def vQ04_88 : Nat :=
  fastBlock! Q 11946 40 0 4 88 8 vQ04_96

private theorem pQ04_88 :
    Nodes.pack ((Q.drop 88).take 8) 11946 40 0 4 vQ04_96 = vQ04_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_88 : Nodes.pack (Q.drop 88) 11946 40 0 4 0 = vQ04_88 :=
  Nodes.suffix (start := 88) (count := 8) qQ04_96 pQ04_88

private noncomputable def vQ04_80 : Nat :=
  fastBlock! Q 11946 40 0 4 80 8 vQ04_88

private theorem pQ04_80 :
    Nodes.pack ((Q.drop 80).take 8) 11946 40 0 4 vQ04_88 = vQ04_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_80 : Nodes.pack (Q.drop 80) 11946 40 0 4 0 = vQ04_80 :=
  Nodes.suffix (start := 80) (count := 8) qQ04_88 pQ04_80

private noncomputable def vQ04_72 : Nat :=
  fastBlock! Q 11946 40 0 4 72 8 vQ04_80

private theorem pQ04_72 :
    Nodes.pack ((Q.drop 72).take 8) 11946 40 0 4 vQ04_80 = vQ04_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_72 : Nodes.pack (Q.drop 72) 11946 40 0 4 0 = vQ04_72 :=
  Nodes.suffix (start := 72) (count := 8) qQ04_80 pQ04_72

private noncomputable def vQ04_64 : Nat :=
  fastBlock! Q 11946 40 0 4 64 8 vQ04_72

private theorem pQ04_64 :
    Nodes.pack ((Q.drop 64).take 8) 11946 40 0 4 vQ04_72 = vQ04_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_64 : Nodes.pack (Q.drop 64) 11946 40 0 4 0 = vQ04_64 :=
  Nodes.suffix (start := 64) (count := 8) qQ04_72 pQ04_64

private noncomputable def vQ04_56 : Nat :=
  fastBlock! Q 11946 40 0 4 56 8 vQ04_64

private theorem pQ04_56 :
    Nodes.pack ((Q.drop 56).take 8) 11946 40 0 4 vQ04_64 = vQ04_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_56 : Nodes.pack (Q.drop 56) 11946 40 0 4 0 = vQ04_56 :=
  Nodes.suffix (start := 56) (count := 8) qQ04_64 pQ04_56

private noncomputable def vQ04_48 : Nat :=
  fastBlock! Q 11946 40 0 4 48 8 vQ04_56

private theorem pQ04_48 :
    Nodes.pack ((Q.drop 48).take 8) 11946 40 0 4 vQ04_56 = vQ04_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_48 : Nodes.pack (Q.drop 48) 11946 40 0 4 0 = vQ04_48 :=
  Nodes.suffix (start := 48) (count := 8) qQ04_56 pQ04_48

private noncomputable def vQ04_40 : Nat :=
  fastBlock! Q 11946 40 0 4 40 8 vQ04_48

private theorem pQ04_40 :
    Nodes.pack ((Q.drop 40).take 8) 11946 40 0 4 vQ04_48 = vQ04_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_40 : Nodes.pack (Q.drop 40) 11946 40 0 4 0 = vQ04_40 :=
  Nodes.suffix (start := 40) (count := 8) qQ04_48 pQ04_40

private noncomputable def vQ04_32 : Nat :=
  fastBlock! Q 11946 40 0 4 32 8 vQ04_40

private theorem pQ04_32 :
    Nodes.pack ((Q.drop 32).take 8) 11946 40 0 4 vQ04_40 = vQ04_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_32 : Nodes.pack (Q.drop 32) 11946 40 0 4 0 = vQ04_32 :=
  Nodes.suffix (start := 32) (count := 8) qQ04_40 pQ04_32

private noncomputable def vQ04_24 : Nat :=
  fastBlock! Q 11946 40 0 4 24 8 vQ04_32

private theorem pQ04_24 :
    Nodes.pack ((Q.drop 24).take 8) 11946 40 0 4 vQ04_32 = vQ04_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_24 : Nodes.pack (Q.drop 24) 11946 40 0 4 0 = vQ04_24 :=
  Nodes.suffix (start := 24) (count := 8) qQ04_32 pQ04_24

private noncomputable def vQ04_16 : Nat :=
  fastBlock! Q 11946 40 0 4 16 8 vQ04_24

private theorem pQ04_16 :
    Nodes.pack ((Q.drop 16).take 8) 11946 40 0 4 vQ04_24 = vQ04_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_16 : Nodes.pack (Q.drop 16) 11946 40 0 4 0 = vQ04_16 :=
  Nodes.suffix (start := 16) (count := 8) qQ04_24 pQ04_16

private noncomputable def vQ04_8 : Nat :=
  fastBlock! Q 11946 40 0 4 8 8 vQ04_16

private theorem pQ04_8 :
    Nodes.pack ((Q.drop 8).take 8) 11946 40 0 4 vQ04_16 = vQ04_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_8 : Nodes.pack (Q.drop 8) 11946 40 0 4 0 = vQ04_8 :=
  Nodes.suffix (start := 8) (count := 8) qQ04_16 pQ04_8

private noncomputable def vQ04_0 : Nat :=
  fastBlock! Q 11946 40 0 4 0 8 vQ04_8

private theorem pQ04_0 :
    Nodes.pack (Q.take 8) 11946 40 0 4 vQ04_8 = vQ04_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ04_0 : Nodes.pack Q 11946 40 0 4 0 = vQ04_0 :=
  Nodes.first (count := 8) qQ04_8 pQ04_0

theorem verifyB04 : Nodes.widePack P 11946 40 0 4 0 = Nodes.widePack Q 11946 40 0 4 0 := by
  exact (Nodes.widePack_eq P 11946 40 0 4 0).trans
    (qP04_0.trans ((show vP04_0 = vQ04_0 from rfl).trans
      (qQ04_0.symm.trans (Nodes.widePack_eq Q 11946 40 0 4 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
