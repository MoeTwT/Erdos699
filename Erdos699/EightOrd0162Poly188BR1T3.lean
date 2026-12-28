module

public import Erdos699.EightOrd0162Poly188BData

/-!
# Taylor check at (1, 3) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP13_184 : Nat :=
  fastBlock! P 11946 36 1 3 184 5 0

private theorem qP13_184 : Nodes.pack (P.drop 184) 11946 36 1 3 0 = vP13_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP13_176 : Nat :=
  fastBlock! P 11946 36 1 3 176 8 vP13_184

private theorem pP13_176 :
    Nodes.pack ((P.drop 176).take 8) 11946 36 1 3 vP13_184 = vP13_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_176 : Nodes.pack (P.drop 176) 11946 36 1 3 0 = vP13_176 :=
  Nodes.suffix (start := 176) (count := 8) qP13_184 pP13_176

private noncomputable def vP13_168 : Nat :=
  fastBlock! P 11946 36 1 3 168 8 vP13_176

private theorem pP13_168 :
    Nodes.pack ((P.drop 168).take 8) 11946 36 1 3 vP13_176 = vP13_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_168 : Nodes.pack (P.drop 168) 11946 36 1 3 0 = vP13_168 :=
  Nodes.suffix (start := 168) (count := 8) qP13_176 pP13_168

private noncomputable def vP13_160 : Nat :=
  fastBlock! P 11946 36 1 3 160 8 vP13_168

private theorem pP13_160 :
    Nodes.pack ((P.drop 160).take 8) 11946 36 1 3 vP13_168 = vP13_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_160 : Nodes.pack (P.drop 160) 11946 36 1 3 0 = vP13_160 :=
  Nodes.suffix (start := 160) (count := 8) qP13_168 pP13_160

private noncomputable def vP13_152 : Nat :=
  fastBlock! P 11946 36 1 3 152 8 vP13_160

private theorem pP13_152 :
    Nodes.pack ((P.drop 152).take 8) 11946 36 1 3 vP13_160 = vP13_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_152 : Nodes.pack (P.drop 152) 11946 36 1 3 0 = vP13_152 :=
  Nodes.suffix (start := 152) (count := 8) qP13_160 pP13_152

private noncomputable def vP13_144 : Nat :=
  fastBlock! P 11946 36 1 3 144 8 vP13_152

private theorem pP13_144 :
    Nodes.pack ((P.drop 144).take 8) 11946 36 1 3 vP13_152 = vP13_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_144 : Nodes.pack (P.drop 144) 11946 36 1 3 0 = vP13_144 :=
  Nodes.suffix (start := 144) (count := 8) qP13_152 pP13_144

private noncomputable def vP13_136 : Nat :=
  fastBlock! P 11946 36 1 3 136 8 vP13_144

private theorem pP13_136 :
    Nodes.pack ((P.drop 136).take 8) 11946 36 1 3 vP13_144 = vP13_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_136 : Nodes.pack (P.drop 136) 11946 36 1 3 0 = vP13_136 :=
  Nodes.suffix (start := 136) (count := 8) qP13_144 pP13_136

private noncomputable def vP13_128 : Nat :=
  fastBlock! P 11946 36 1 3 128 8 vP13_136

private theorem pP13_128 :
    Nodes.pack ((P.drop 128).take 8) 11946 36 1 3 vP13_136 = vP13_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_128 : Nodes.pack (P.drop 128) 11946 36 1 3 0 = vP13_128 :=
  Nodes.suffix (start := 128) (count := 8) qP13_136 pP13_128

private noncomputable def vP13_120 : Nat :=
  fastBlock! P 11946 36 1 3 120 8 vP13_128

private theorem pP13_120 :
    Nodes.pack ((P.drop 120).take 8) 11946 36 1 3 vP13_128 = vP13_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_120 : Nodes.pack (P.drop 120) 11946 36 1 3 0 = vP13_120 :=
  Nodes.suffix (start := 120) (count := 8) qP13_128 pP13_120

private noncomputable def vP13_112 : Nat :=
  fastBlock! P 11946 36 1 3 112 8 vP13_120

private theorem pP13_112 :
    Nodes.pack ((P.drop 112).take 8) 11946 36 1 3 vP13_120 = vP13_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_112 : Nodes.pack (P.drop 112) 11946 36 1 3 0 = vP13_112 :=
  Nodes.suffix (start := 112) (count := 8) qP13_120 pP13_112

private noncomputable def vP13_104 : Nat :=
  fastBlock! P 11946 36 1 3 104 8 vP13_112

private theorem pP13_104 :
    Nodes.pack ((P.drop 104).take 8) 11946 36 1 3 vP13_112 = vP13_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_104 : Nodes.pack (P.drop 104) 11946 36 1 3 0 = vP13_104 :=
  Nodes.suffix (start := 104) (count := 8) qP13_112 pP13_104

private noncomputable def vP13_96 : Nat :=
  fastBlock! P 11946 36 1 3 96 8 vP13_104

private theorem pP13_96 :
    Nodes.pack ((P.drop 96).take 8) 11946 36 1 3 vP13_104 = vP13_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_96 : Nodes.pack (P.drop 96) 11946 36 1 3 0 = vP13_96 :=
  Nodes.suffix (start := 96) (count := 8) qP13_104 pP13_96

private noncomputable def vP13_88 : Nat :=
  fastBlock! P 11946 36 1 3 88 8 vP13_96

private theorem pP13_88 :
    Nodes.pack ((P.drop 88).take 8) 11946 36 1 3 vP13_96 = vP13_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_88 : Nodes.pack (P.drop 88) 11946 36 1 3 0 = vP13_88 :=
  Nodes.suffix (start := 88) (count := 8) qP13_96 pP13_88

private noncomputable def vP13_80 : Nat :=
  fastBlock! P 11946 36 1 3 80 8 vP13_88

private theorem pP13_80 :
    Nodes.pack ((P.drop 80).take 8) 11946 36 1 3 vP13_88 = vP13_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_80 : Nodes.pack (P.drop 80) 11946 36 1 3 0 = vP13_80 :=
  Nodes.suffix (start := 80) (count := 8) qP13_88 pP13_80

private noncomputable def vP13_72 : Nat :=
  fastBlock! P 11946 36 1 3 72 8 vP13_80

private theorem pP13_72 :
    Nodes.pack ((P.drop 72).take 8) 11946 36 1 3 vP13_80 = vP13_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_72 : Nodes.pack (P.drop 72) 11946 36 1 3 0 = vP13_72 :=
  Nodes.suffix (start := 72) (count := 8) qP13_80 pP13_72

private noncomputable def vP13_64 : Nat :=
  fastBlock! P 11946 36 1 3 64 8 vP13_72

private theorem pP13_64 :
    Nodes.pack ((P.drop 64).take 8) 11946 36 1 3 vP13_72 = vP13_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_64 : Nodes.pack (P.drop 64) 11946 36 1 3 0 = vP13_64 :=
  Nodes.suffix (start := 64) (count := 8) qP13_72 pP13_64

private noncomputable def vP13_56 : Nat :=
  fastBlock! P 11946 36 1 3 56 8 vP13_64

private theorem pP13_56 :
    Nodes.pack ((P.drop 56).take 8) 11946 36 1 3 vP13_64 = vP13_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_56 : Nodes.pack (P.drop 56) 11946 36 1 3 0 = vP13_56 :=
  Nodes.suffix (start := 56) (count := 8) qP13_64 pP13_56

private noncomputable def vP13_48 : Nat :=
  fastBlock! P 11946 36 1 3 48 8 vP13_56

private theorem pP13_48 :
    Nodes.pack ((P.drop 48).take 8) 11946 36 1 3 vP13_56 = vP13_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_48 : Nodes.pack (P.drop 48) 11946 36 1 3 0 = vP13_48 :=
  Nodes.suffix (start := 48) (count := 8) qP13_56 pP13_48

private noncomputable def vP13_40 : Nat :=
  fastBlock! P 11946 36 1 3 40 8 vP13_48

private theorem pP13_40 :
    Nodes.pack ((P.drop 40).take 8) 11946 36 1 3 vP13_48 = vP13_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_40 : Nodes.pack (P.drop 40) 11946 36 1 3 0 = vP13_40 :=
  Nodes.suffix (start := 40) (count := 8) qP13_48 pP13_40

private noncomputable def vP13_32 : Nat :=
  fastBlock! P 11946 36 1 3 32 8 vP13_40

private theorem pP13_32 :
    Nodes.pack ((P.drop 32).take 8) 11946 36 1 3 vP13_40 = vP13_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_32 : Nodes.pack (P.drop 32) 11946 36 1 3 0 = vP13_32 :=
  Nodes.suffix (start := 32) (count := 8) qP13_40 pP13_32

private noncomputable def vP13_24 : Nat :=
  fastBlock! P 11946 36 1 3 24 8 vP13_32

private theorem pP13_24 :
    Nodes.pack ((P.drop 24).take 8) 11946 36 1 3 vP13_32 = vP13_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_24 : Nodes.pack (P.drop 24) 11946 36 1 3 0 = vP13_24 :=
  Nodes.suffix (start := 24) (count := 8) qP13_32 pP13_24

private noncomputable def vP13_16 : Nat :=
  fastBlock! P 11946 36 1 3 16 8 vP13_24

private theorem pP13_16 :
    Nodes.pack ((P.drop 16).take 8) 11946 36 1 3 vP13_24 = vP13_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_16 : Nodes.pack (P.drop 16) 11946 36 1 3 0 = vP13_16 :=
  Nodes.suffix (start := 16) (count := 8) qP13_24 pP13_16

private noncomputable def vP13_8 : Nat :=
  fastBlock! P 11946 36 1 3 8 8 vP13_16

private theorem pP13_8 :
    Nodes.pack ((P.drop 8).take 8) 11946 36 1 3 vP13_16 = vP13_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_8 : Nodes.pack (P.drop 8) 11946 36 1 3 0 = vP13_8 :=
  Nodes.suffix (start := 8) (count := 8) qP13_16 pP13_8

private noncomputable def vP13_0 : Nat :=
  fastBlock! P 11946 36 1 3 0 8 vP13_8

private theorem pP13_0 :
    Nodes.pack (P.take 8) 11946 36 1 3 vP13_8 = vP13_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_0 : Nodes.pack P 11946 36 1 3 0 = vP13_0 :=
  Nodes.first (count := 8) qP13_8 pP13_0

private noncomputable def vQ13_184 : Nat :=
  fastBlock! Q 11946 36 1 3 184 5 0

private theorem qQ13_184 : Nodes.pack (Q.drop 184) 11946 36 1 3 0 = vQ13_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ13_176 : Nat :=
  fastBlock! Q 11946 36 1 3 176 8 vQ13_184

private theorem pQ13_176 :
    Nodes.pack ((Q.drop 176).take 8) 11946 36 1 3 vQ13_184 = vQ13_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_176 : Nodes.pack (Q.drop 176) 11946 36 1 3 0 = vQ13_176 :=
  Nodes.suffix (start := 176) (count := 8) qQ13_184 pQ13_176

private noncomputable def vQ13_168 : Nat :=
  fastBlock! Q 11946 36 1 3 168 8 vQ13_176

private theorem pQ13_168 :
    Nodes.pack ((Q.drop 168).take 8) 11946 36 1 3 vQ13_176 = vQ13_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_168 : Nodes.pack (Q.drop 168) 11946 36 1 3 0 = vQ13_168 :=
  Nodes.suffix (start := 168) (count := 8) qQ13_176 pQ13_168

private noncomputable def vQ13_160 : Nat :=
  fastBlock! Q 11946 36 1 3 160 8 vQ13_168

private theorem pQ13_160 :
    Nodes.pack ((Q.drop 160).take 8) 11946 36 1 3 vQ13_168 = vQ13_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_160 : Nodes.pack (Q.drop 160) 11946 36 1 3 0 = vQ13_160 :=
  Nodes.suffix (start := 160) (count := 8) qQ13_168 pQ13_160

private noncomputable def vQ13_152 : Nat :=
  fastBlock! Q 11946 36 1 3 152 8 vQ13_160

private theorem pQ13_152 :
    Nodes.pack ((Q.drop 152).take 8) 11946 36 1 3 vQ13_160 = vQ13_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_152 : Nodes.pack (Q.drop 152) 11946 36 1 3 0 = vQ13_152 :=
  Nodes.suffix (start := 152) (count := 8) qQ13_160 pQ13_152

private noncomputable def vQ13_144 : Nat :=
  fastBlock! Q 11946 36 1 3 144 8 vQ13_152

private theorem pQ13_144 :
    Nodes.pack ((Q.drop 144).take 8) 11946 36 1 3 vQ13_152 = vQ13_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_144 : Nodes.pack (Q.drop 144) 11946 36 1 3 0 = vQ13_144 :=
  Nodes.suffix (start := 144) (count := 8) qQ13_152 pQ13_144

private noncomputable def vQ13_136 : Nat :=
  fastBlock! Q 11946 36 1 3 136 8 vQ13_144

private theorem pQ13_136 :
    Nodes.pack ((Q.drop 136).take 8) 11946 36 1 3 vQ13_144 = vQ13_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_136 : Nodes.pack (Q.drop 136) 11946 36 1 3 0 = vQ13_136 :=
  Nodes.suffix (start := 136) (count := 8) qQ13_144 pQ13_136

private noncomputable def vQ13_128 : Nat :=
  fastBlock! Q 11946 36 1 3 128 8 vQ13_136

private theorem pQ13_128 :
    Nodes.pack ((Q.drop 128).take 8) 11946 36 1 3 vQ13_136 = vQ13_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_128 : Nodes.pack (Q.drop 128) 11946 36 1 3 0 = vQ13_128 :=
  Nodes.suffix (start := 128) (count := 8) qQ13_136 pQ13_128

private noncomputable def vQ13_120 : Nat :=
  fastBlock! Q 11946 36 1 3 120 8 vQ13_128

private theorem pQ13_120 :
    Nodes.pack ((Q.drop 120).take 8) 11946 36 1 3 vQ13_128 = vQ13_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_120 : Nodes.pack (Q.drop 120) 11946 36 1 3 0 = vQ13_120 :=
  Nodes.suffix (start := 120) (count := 8) qQ13_128 pQ13_120

private noncomputable def vQ13_112 : Nat :=
  fastBlock! Q 11946 36 1 3 112 8 vQ13_120

private theorem pQ13_112 :
    Nodes.pack ((Q.drop 112).take 8) 11946 36 1 3 vQ13_120 = vQ13_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_112 : Nodes.pack (Q.drop 112) 11946 36 1 3 0 = vQ13_112 :=
  Nodes.suffix (start := 112) (count := 8) qQ13_120 pQ13_112

private noncomputable def vQ13_104 : Nat :=
  fastBlock! Q 11946 36 1 3 104 8 vQ13_112

private theorem pQ13_104 :
    Nodes.pack ((Q.drop 104).take 8) 11946 36 1 3 vQ13_112 = vQ13_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_104 : Nodes.pack (Q.drop 104) 11946 36 1 3 0 = vQ13_104 :=
  Nodes.suffix (start := 104) (count := 8) qQ13_112 pQ13_104

private noncomputable def vQ13_96 : Nat :=
  fastBlock! Q 11946 36 1 3 96 8 vQ13_104

private theorem pQ13_96 :
    Nodes.pack ((Q.drop 96).take 8) 11946 36 1 3 vQ13_104 = vQ13_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_96 : Nodes.pack (Q.drop 96) 11946 36 1 3 0 = vQ13_96 :=
  Nodes.suffix (start := 96) (count := 8) qQ13_104 pQ13_96

private noncomputable def vQ13_88 : Nat :=
  fastBlock! Q 11946 36 1 3 88 8 vQ13_96

private theorem pQ13_88 :
    Nodes.pack ((Q.drop 88).take 8) 11946 36 1 3 vQ13_96 = vQ13_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_88 : Nodes.pack (Q.drop 88) 11946 36 1 3 0 = vQ13_88 :=
  Nodes.suffix (start := 88) (count := 8) qQ13_96 pQ13_88

private noncomputable def vQ13_80 : Nat :=
  fastBlock! Q 11946 36 1 3 80 8 vQ13_88

private theorem pQ13_80 :
    Nodes.pack ((Q.drop 80).take 8) 11946 36 1 3 vQ13_88 = vQ13_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_80 : Nodes.pack (Q.drop 80) 11946 36 1 3 0 = vQ13_80 :=
  Nodes.suffix (start := 80) (count := 8) qQ13_88 pQ13_80

private noncomputable def vQ13_72 : Nat :=
  fastBlock! Q 11946 36 1 3 72 8 vQ13_80

private theorem pQ13_72 :
    Nodes.pack ((Q.drop 72).take 8) 11946 36 1 3 vQ13_80 = vQ13_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_72 : Nodes.pack (Q.drop 72) 11946 36 1 3 0 = vQ13_72 :=
  Nodes.suffix (start := 72) (count := 8) qQ13_80 pQ13_72

private noncomputable def vQ13_64 : Nat :=
  fastBlock! Q 11946 36 1 3 64 8 vQ13_72

private theorem pQ13_64 :
    Nodes.pack ((Q.drop 64).take 8) 11946 36 1 3 vQ13_72 = vQ13_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_64 : Nodes.pack (Q.drop 64) 11946 36 1 3 0 = vQ13_64 :=
  Nodes.suffix (start := 64) (count := 8) qQ13_72 pQ13_64

private noncomputable def vQ13_56 : Nat :=
  fastBlock! Q 11946 36 1 3 56 8 vQ13_64

private theorem pQ13_56 :
    Nodes.pack ((Q.drop 56).take 8) 11946 36 1 3 vQ13_64 = vQ13_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_56 : Nodes.pack (Q.drop 56) 11946 36 1 3 0 = vQ13_56 :=
  Nodes.suffix (start := 56) (count := 8) qQ13_64 pQ13_56

private noncomputable def vQ13_48 : Nat :=
  fastBlock! Q 11946 36 1 3 48 8 vQ13_56

private theorem pQ13_48 :
    Nodes.pack ((Q.drop 48).take 8) 11946 36 1 3 vQ13_56 = vQ13_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_48 : Nodes.pack (Q.drop 48) 11946 36 1 3 0 = vQ13_48 :=
  Nodes.suffix (start := 48) (count := 8) qQ13_56 pQ13_48

private noncomputable def vQ13_40 : Nat :=
  fastBlock! Q 11946 36 1 3 40 8 vQ13_48

private theorem pQ13_40 :
    Nodes.pack ((Q.drop 40).take 8) 11946 36 1 3 vQ13_48 = vQ13_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_40 : Nodes.pack (Q.drop 40) 11946 36 1 3 0 = vQ13_40 :=
  Nodes.suffix (start := 40) (count := 8) qQ13_48 pQ13_40

private noncomputable def vQ13_32 : Nat :=
  fastBlock! Q 11946 36 1 3 32 8 vQ13_40

private theorem pQ13_32 :
    Nodes.pack ((Q.drop 32).take 8) 11946 36 1 3 vQ13_40 = vQ13_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_32 : Nodes.pack (Q.drop 32) 11946 36 1 3 0 = vQ13_32 :=
  Nodes.suffix (start := 32) (count := 8) qQ13_40 pQ13_32

private noncomputable def vQ13_24 : Nat :=
  fastBlock! Q 11946 36 1 3 24 8 vQ13_32

private theorem pQ13_24 :
    Nodes.pack ((Q.drop 24).take 8) 11946 36 1 3 vQ13_32 = vQ13_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_24 : Nodes.pack (Q.drop 24) 11946 36 1 3 0 = vQ13_24 :=
  Nodes.suffix (start := 24) (count := 8) qQ13_32 pQ13_24

private noncomputable def vQ13_16 : Nat :=
  fastBlock! Q 11946 36 1 3 16 8 vQ13_24

private theorem pQ13_16 :
    Nodes.pack ((Q.drop 16).take 8) 11946 36 1 3 vQ13_24 = vQ13_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_16 : Nodes.pack (Q.drop 16) 11946 36 1 3 0 = vQ13_16 :=
  Nodes.suffix (start := 16) (count := 8) qQ13_24 pQ13_16

private noncomputable def vQ13_8 : Nat :=
  fastBlock! Q 11946 36 1 3 8 8 vQ13_16

private theorem pQ13_8 :
    Nodes.pack ((Q.drop 8).take 8) 11946 36 1 3 vQ13_16 = vQ13_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_8 : Nodes.pack (Q.drop 8) 11946 36 1 3 0 = vQ13_8 :=
  Nodes.suffix (start := 8) (count := 8) qQ13_16 pQ13_8

private noncomputable def vQ13_0 : Nat :=
  fastBlock! Q 11946 36 1 3 0 8 vQ13_8

private theorem pQ13_0 :
    Nodes.pack (Q.take 8) 11946 36 1 3 vQ13_8 = vQ13_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_0 : Nodes.pack Q 11946 36 1 3 0 = vQ13_0 :=
  Nodes.first (count := 8) qQ13_8 pQ13_0

theorem verifyB13 : Nodes.widePack P 11946 36 1 3 0 = Nodes.widePack Q 11946 36 1 3 0 := by
  exact (Nodes.widePack_eq P 11946 36 1 3 0).trans
    (qP13_0.trans ((show vP13_0 = vQ13_0 from rfl).trans
      (qQ13_0.symm.trans (Nodes.widePack_eq Q 11946 36 1 3 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
