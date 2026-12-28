module

public import Erdos699.EightOrd0162Poly188BData

/-!
# Taylor check at (2, 5) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP25_184 : Nat :=
  fastBlock! P 11946 30 2 5 184 5 0

private theorem qP25_184 : Nodes.pack (P.drop 184) 11946 30 2 5 0 = vP25_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP25_176 : Nat :=
  fastBlock! P 11946 30 2 5 176 8 vP25_184

private theorem pP25_176 :
    Nodes.pack ((P.drop 176).take 8) 11946 30 2 5 vP25_184 = vP25_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_176 : Nodes.pack (P.drop 176) 11946 30 2 5 0 = vP25_176 :=
  Nodes.suffix (start := 176) (count := 8) qP25_184 pP25_176

private noncomputable def vP25_168 : Nat :=
  fastBlock! P 11946 30 2 5 168 8 vP25_176

private theorem pP25_168 :
    Nodes.pack ((P.drop 168).take 8) 11946 30 2 5 vP25_176 = vP25_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_168 : Nodes.pack (P.drop 168) 11946 30 2 5 0 = vP25_168 :=
  Nodes.suffix (start := 168) (count := 8) qP25_176 pP25_168

private noncomputable def vP25_160 : Nat :=
  fastBlock! P 11946 30 2 5 160 8 vP25_168

private theorem pP25_160 :
    Nodes.pack ((P.drop 160).take 8) 11946 30 2 5 vP25_168 = vP25_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_160 : Nodes.pack (P.drop 160) 11946 30 2 5 0 = vP25_160 :=
  Nodes.suffix (start := 160) (count := 8) qP25_168 pP25_160

private noncomputable def vP25_152 : Nat :=
  fastBlock! P 11946 30 2 5 152 8 vP25_160

private theorem pP25_152 :
    Nodes.pack ((P.drop 152).take 8) 11946 30 2 5 vP25_160 = vP25_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_152 : Nodes.pack (P.drop 152) 11946 30 2 5 0 = vP25_152 :=
  Nodes.suffix (start := 152) (count := 8) qP25_160 pP25_152

private noncomputable def vP25_144 : Nat :=
  fastBlock! P 11946 30 2 5 144 8 vP25_152

private theorem pP25_144 :
    Nodes.pack ((P.drop 144).take 8) 11946 30 2 5 vP25_152 = vP25_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_144 : Nodes.pack (P.drop 144) 11946 30 2 5 0 = vP25_144 :=
  Nodes.suffix (start := 144) (count := 8) qP25_152 pP25_144

private noncomputable def vP25_136 : Nat :=
  fastBlock! P 11946 30 2 5 136 8 vP25_144

private theorem pP25_136 :
    Nodes.pack ((P.drop 136).take 8) 11946 30 2 5 vP25_144 = vP25_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_136 : Nodes.pack (P.drop 136) 11946 30 2 5 0 = vP25_136 :=
  Nodes.suffix (start := 136) (count := 8) qP25_144 pP25_136

private noncomputable def vP25_128 : Nat :=
  fastBlock! P 11946 30 2 5 128 8 vP25_136

private theorem pP25_128 :
    Nodes.pack ((P.drop 128).take 8) 11946 30 2 5 vP25_136 = vP25_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_128 : Nodes.pack (P.drop 128) 11946 30 2 5 0 = vP25_128 :=
  Nodes.suffix (start := 128) (count := 8) qP25_136 pP25_128

private noncomputable def vP25_120 : Nat :=
  fastBlock! P 11946 30 2 5 120 8 vP25_128

private theorem pP25_120 :
    Nodes.pack ((P.drop 120).take 8) 11946 30 2 5 vP25_128 = vP25_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_120 : Nodes.pack (P.drop 120) 11946 30 2 5 0 = vP25_120 :=
  Nodes.suffix (start := 120) (count := 8) qP25_128 pP25_120

private noncomputable def vP25_112 : Nat :=
  fastBlock! P 11946 30 2 5 112 8 vP25_120

private theorem pP25_112 :
    Nodes.pack ((P.drop 112).take 8) 11946 30 2 5 vP25_120 = vP25_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_112 : Nodes.pack (P.drop 112) 11946 30 2 5 0 = vP25_112 :=
  Nodes.suffix (start := 112) (count := 8) qP25_120 pP25_112

private noncomputable def vP25_104 : Nat :=
  fastBlock! P 11946 30 2 5 104 8 vP25_112

private theorem pP25_104 :
    Nodes.pack ((P.drop 104).take 8) 11946 30 2 5 vP25_112 = vP25_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_104 : Nodes.pack (P.drop 104) 11946 30 2 5 0 = vP25_104 :=
  Nodes.suffix (start := 104) (count := 8) qP25_112 pP25_104

private noncomputable def vP25_96 : Nat :=
  fastBlock! P 11946 30 2 5 96 8 vP25_104

private theorem pP25_96 :
    Nodes.pack ((P.drop 96).take 8) 11946 30 2 5 vP25_104 = vP25_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_96 : Nodes.pack (P.drop 96) 11946 30 2 5 0 = vP25_96 :=
  Nodes.suffix (start := 96) (count := 8) qP25_104 pP25_96

private noncomputable def vP25_88 : Nat :=
  fastBlock! P 11946 30 2 5 88 8 vP25_96

private theorem pP25_88 :
    Nodes.pack ((P.drop 88).take 8) 11946 30 2 5 vP25_96 = vP25_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_88 : Nodes.pack (P.drop 88) 11946 30 2 5 0 = vP25_88 :=
  Nodes.suffix (start := 88) (count := 8) qP25_96 pP25_88

private noncomputable def vP25_80 : Nat :=
  fastBlock! P 11946 30 2 5 80 8 vP25_88

private theorem pP25_80 :
    Nodes.pack ((P.drop 80).take 8) 11946 30 2 5 vP25_88 = vP25_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_80 : Nodes.pack (P.drop 80) 11946 30 2 5 0 = vP25_80 :=
  Nodes.suffix (start := 80) (count := 8) qP25_88 pP25_80

private noncomputable def vP25_72 : Nat :=
  fastBlock! P 11946 30 2 5 72 8 vP25_80

private theorem pP25_72 :
    Nodes.pack ((P.drop 72).take 8) 11946 30 2 5 vP25_80 = vP25_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_72 : Nodes.pack (P.drop 72) 11946 30 2 5 0 = vP25_72 :=
  Nodes.suffix (start := 72) (count := 8) qP25_80 pP25_72

private noncomputable def vP25_64 : Nat :=
  fastBlock! P 11946 30 2 5 64 8 vP25_72

private theorem pP25_64 :
    Nodes.pack ((P.drop 64).take 8) 11946 30 2 5 vP25_72 = vP25_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_64 : Nodes.pack (P.drop 64) 11946 30 2 5 0 = vP25_64 :=
  Nodes.suffix (start := 64) (count := 8) qP25_72 pP25_64

private noncomputable def vP25_56 : Nat :=
  fastBlock! P 11946 30 2 5 56 8 vP25_64

private theorem pP25_56 :
    Nodes.pack ((P.drop 56).take 8) 11946 30 2 5 vP25_64 = vP25_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_56 : Nodes.pack (P.drop 56) 11946 30 2 5 0 = vP25_56 :=
  Nodes.suffix (start := 56) (count := 8) qP25_64 pP25_56

private noncomputable def vP25_48 : Nat :=
  fastBlock! P 11946 30 2 5 48 8 vP25_56

private theorem pP25_48 :
    Nodes.pack ((P.drop 48).take 8) 11946 30 2 5 vP25_56 = vP25_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_48 : Nodes.pack (P.drop 48) 11946 30 2 5 0 = vP25_48 :=
  Nodes.suffix (start := 48) (count := 8) qP25_56 pP25_48

private noncomputable def vP25_40 : Nat :=
  fastBlock! P 11946 30 2 5 40 8 vP25_48

private theorem pP25_40 :
    Nodes.pack ((P.drop 40).take 8) 11946 30 2 5 vP25_48 = vP25_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_40 : Nodes.pack (P.drop 40) 11946 30 2 5 0 = vP25_40 :=
  Nodes.suffix (start := 40) (count := 8) qP25_48 pP25_40

private noncomputable def vP25_32 : Nat :=
  fastBlock! P 11946 30 2 5 32 8 vP25_40

private theorem pP25_32 :
    Nodes.pack ((P.drop 32).take 8) 11946 30 2 5 vP25_40 = vP25_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_32 : Nodes.pack (P.drop 32) 11946 30 2 5 0 = vP25_32 :=
  Nodes.suffix (start := 32) (count := 8) qP25_40 pP25_32

private noncomputable def vP25_24 : Nat :=
  fastBlock! P 11946 30 2 5 24 8 vP25_32

private theorem pP25_24 :
    Nodes.pack ((P.drop 24).take 8) 11946 30 2 5 vP25_32 = vP25_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_24 : Nodes.pack (P.drop 24) 11946 30 2 5 0 = vP25_24 :=
  Nodes.suffix (start := 24) (count := 8) qP25_32 pP25_24

private noncomputable def vP25_16 : Nat :=
  fastBlock! P 11946 30 2 5 16 8 vP25_24

private theorem pP25_16 :
    Nodes.pack ((P.drop 16).take 8) 11946 30 2 5 vP25_24 = vP25_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_16 : Nodes.pack (P.drop 16) 11946 30 2 5 0 = vP25_16 :=
  Nodes.suffix (start := 16) (count := 8) qP25_24 pP25_16

private noncomputable def vP25_8 : Nat :=
  fastBlock! P 11946 30 2 5 8 8 vP25_16

private theorem pP25_8 :
    Nodes.pack ((P.drop 8).take 8) 11946 30 2 5 vP25_16 = vP25_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_8 : Nodes.pack (P.drop 8) 11946 30 2 5 0 = vP25_8 :=
  Nodes.suffix (start := 8) (count := 8) qP25_16 pP25_8

private noncomputable def vP25_0 : Nat :=
  fastBlock! P 11946 30 2 5 0 8 vP25_8

private theorem pP25_0 :
    Nodes.pack (P.take 8) 11946 30 2 5 vP25_8 = vP25_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_0 : Nodes.pack P 11946 30 2 5 0 = vP25_0 :=
  Nodes.first (count := 8) qP25_8 pP25_0

private noncomputable def vQ25_184 : Nat :=
  fastBlock! Q 11946 30 2 5 184 5 0

private theorem qQ25_184 : Nodes.pack (Q.drop 184) 11946 30 2 5 0 = vQ25_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ25_176 : Nat :=
  fastBlock! Q 11946 30 2 5 176 8 vQ25_184

private theorem pQ25_176 :
    Nodes.pack ((Q.drop 176).take 8) 11946 30 2 5 vQ25_184 = vQ25_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_176 : Nodes.pack (Q.drop 176) 11946 30 2 5 0 = vQ25_176 :=
  Nodes.suffix (start := 176) (count := 8) qQ25_184 pQ25_176

private noncomputable def vQ25_168 : Nat :=
  fastBlock! Q 11946 30 2 5 168 8 vQ25_176

private theorem pQ25_168 :
    Nodes.pack ((Q.drop 168).take 8) 11946 30 2 5 vQ25_176 = vQ25_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_168 : Nodes.pack (Q.drop 168) 11946 30 2 5 0 = vQ25_168 :=
  Nodes.suffix (start := 168) (count := 8) qQ25_176 pQ25_168

private noncomputable def vQ25_160 : Nat :=
  fastBlock! Q 11946 30 2 5 160 8 vQ25_168

private theorem pQ25_160 :
    Nodes.pack ((Q.drop 160).take 8) 11946 30 2 5 vQ25_168 = vQ25_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_160 : Nodes.pack (Q.drop 160) 11946 30 2 5 0 = vQ25_160 :=
  Nodes.suffix (start := 160) (count := 8) qQ25_168 pQ25_160

private noncomputable def vQ25_152 : Nat :=
  fastBlock! Q 11946 30 2 5 152 8 vQ25_160

private theorem pQ25_152 :
    Nodes.pack ((Q.drop 152).take 8) 11946 30 2 5 vQ25_160 = vQ25_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_152 : Nodes.pack (Q.drop 152) 11946 30 2 5 0 = vQ25_152 :=
  Nodes.suffix (start := 152) (count := 8) qQ25_160 pQ25_152

private noncomputable def vQ25_144 : Nat :=
  fastBlock! Q 11946 30 2 5 144 8 vQ25_152

private theorem pQ25_144 :
    Nodes.pack ((Q.drop 144).take 8) 11946 30 2 5 vQ25_152 = vQ25_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_144 : Nodes.pack (Q.drop 144) 11946 30 2 5 0 = vQ25_144 :=
  Nodes.suffix (start := 144) (count := 8) qQ25_152 pQ25_144

private noncomputable def vQ25_136 : Nat :=
  fastBlock! Q 11946 30 2 5 136 8 vQ25_144

private theorem pQ25_136 :
    Nodes.pack ((Q.drop 136).take 8) 11946 30 2 5 vQ25_144 = vQ25_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_136 : Nodes.pack (Q.drop 136) 11946 30 2 5 0 = vQ25_136 :=
  Nodes.suffix (start := 136) (count := 8) qQ25_144 pQ25_136

private noncomputable def vQ25_128 : Nat :=
  fastBlock! Q 11946 30 2 5 128 8 vQ25_136

private theorem pQ25_128 :
    Nodes.pack ((Q.drop 128).take 8) 11946 30 2 5 vQ25_136 = vQ25_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_128 : Nodes.pack (Q.drop 128) 11946 30 2 5 0 = vQ25_128 :=
  Nodes.suffix (start := 128) (count := 8) qQ25_136 pQ25_128

private noncomputable def vQ25_120 : Nat :=
  fastBlock! Q 11946 30 2 5 120 8 vQ25_128

private theorem pQ25_120 :
    Nodes.pack ((Q.drop 120).take 8) 11946 30 2 5 vQ25_128 = vQ25_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_120 : Nodes.pack (Q.drop 120) 11946 30 2 5 0 = vQ25_120 :=
  Nodes.suffix (start := 120) (count := 8) qQ25_128 pQ25_120

private noncomputable def vQ25_112 : Nat :=
  fastBlock! Q 11946 30 2 5 112 8 vQ25_120

private theorem pQ25_112 :
    Nodes.pack ((Q.drop 112).take 8) 11946 30 2 5 vQ25_120 = vQ25_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_112 : Nodes.pack (Q.drop 112) 11946 30 2 5 0 = vQ25_112 :=
  Nodes.suffix (start := 112) (count := 8) qQ25_120 pQ25_112

private noncomputable def vQ25_104 : Nat :=
  fastBlock! Q 11946 30 2 5 104 8 vQ25_112

private theorem pQ25_104 :
    Nodes.pack ((Q.drop 104).take 8) 11946 30 2 5 vQ25_112 = vQ25_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_104 : Nodes.pack (Q.drop 104) 11946 30 2 5 0 = vQ25_104 :=
  Nodes.suffix (start := 104) (count := 8) qQ25_112 pQ25_104

private noncomputable def vQ25_96 : Nat :=
  fastBlock! Q 11946 30 2 5 96 8 vQ25_104

private theorem pQ25_96 :
    Nodes.pack ((Q.drop 96).take 8) 11946 30 2 5 vQ25_104 = vQ25_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_96 : Nodes.pack (Q.drop 96) 11946 30 2 5 0 = vQ25_96 :=
  Nodes.suffix (start := 96) (count := 8) qQ25_104 pQ25_96

private noncomputable def vQ25_88 : Nat :=
  fastBlock! Q 11946 30 2 5 88 8 vQ25_96

private theorem pQ25_88 :
    Nodes.pack ((Q.drop 88).take 8) 11946 30 2 5 vQ25_96 = vQ25_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_88 : Nodes.pack (Q.drop 88) 11946 30 2 5 0 = vQ25_88 :=
  Nodes.suffix (start := 88) (count := 8) qQ25_96 pQ25_88

private noncomputable def vQ25_80 : Nat :=
  fastBlock! Q 11946 30 2 5 80 8 vQ25_88

private theorem pQ25_80 :
    Nodes.pack ((Q.drop 80).take 8) 11946 30 2 5 vQ25_88 = vQ25_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_80 : Nodes.pack (Q.drop 80) 11946 30 2 5 0 = vQ25_80 :=
  Nodes.suffix (start := 80) (count := 8) qQ25_88 pQ25_80

private noncomputable def vQ25_72 : Nat :=
  fastBlock! Q 11946 30 2 5 72 8 vQ25_80

private theorem pQ25_72 :
    Nodes.pack ((Q.drop 72).take 8) 11946 30 2 5 vQ25_80 = vQ25_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_72 : Nodes.pack (Q.drop 72) 11946 30 2 5 0 = vQ25_72 :=
  Nodes.suffix (start := 72) (count := 8) qQ25_80 pQ25_72

private noncomputable def vQ25_64 : Nat :=
  fastBlock! Q 11946 30 2 5 64 8 vQ25_72

private theorem pQ25_64 :
    Nodes.pack ((Q.drop 64).take 8) 11946 30 2 5 vQ25_72 = vQ25_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_64 : Nodes.pack (Q.drop 64) 11946 30 2 5 0 = vQ25_64 :=
  Nodes.suffix (start := 64) (count := 8) qQ25_72 pQ25_64

private noncomputable def vQ25_56 : Nat :=
  fastBlock! Q 11946 30 2 5 56 8 vQ25_64

private theorem pQ25_56 :
    Nodes.pack ((Q.drop 56).take 8) 11946 30 2 5 vQ25_64 = vQ25_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_56 : Nodes.pack (Q.drop 56) 11946 30 2 5 0 = vQ25_56 :=
  Nodes.suffix (start := 56) (count := 8) qQ25_64 pQ25_56

private noncomputable def vQ25_48 : Nat :=
  fastBlock! Q 11946 30 2 5 48 8 vQ25_56

private theorem pQ25_48 :
    Nodes.pack ((Q.drop 48).take 8) 11946 30 2 5 vQ25_56 = vQ25_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_48 : Nodes.pack (Q.drop 48) 11946 30 2 5 0 = vQ25_48 :=
  Nodes.suffix (start := 48) (count := 8) qQ25_56 pQ25_48

private noncomputable def vQ25_40 : Nat :=
  fastBlock! Q 11946 30 2 5 40 8 vQ25_48

private theorem pQ25_40 :
    Nodes.pack ((Q.drop 40).take 8) 11946 30 2 5 vQ25_48 = vQ25_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_40 : Nodes.pack (Q.drop 40) 11946 30 2 5 0 = vQ25_40 :=
  Nodes.suffix (start := 40) (count := 8) qQ25_48 pQ25_40

private noncomputable def vQ25_32 : Nat :=
  fastBlock! Q 11946 30 2 5 32 8 vQ25_40

private theorem pQ25_32 :
    Nodes.pack ((Q.drop 32).take 8) 11946 30 2 5 vQ25_40 = vQ25_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_32 : Nodes.pack (Q.drop 32) 11946 30 2 5 0 = vQ25_32 :=
  Nodes.suffix (start := 32) (count := 8) qQ25_40 pQ25_32

private noncomputable def vQ25_24 : Nat :=
  fastBlock! Q 11946 30 2 5 24 8 vQ25_32

private theorem pQ25_24 :
    Nodes.pack ((Q.drop 24).take 8) 11946 30 2 5 vQ25_32 = vQ25_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_24 : Nodes.pack (Q.drop 24) 11946 30 2 5 0 = vQ25_24 :=
  Nodes.suffix (start := 24) (count := 8) qQ25_32 pQ25_24

private noncomputable def vQ25_16 : Nat :=
  fastBlock! Q 11946 30 2 5 16 8 vQ25_24

private theorem pQ25_16 :
    Nodes.pack ((Q.drop 16).take 8) 11946 30 2 5 vQ25_24 = vQ25_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_16 : Nodes.pack (Q.drop 16) 11946 30 2 5 0 = vQ25_16 :=
  Nodes.suffix (start := 16) (count := 8) qQ25_24 pQ25_16

private noncomputable def vQ25_8 : Nat :=
  fastBlock! Q 11946 30 2 5 8 8 vQ25_16

private theorem pQ25_8 :
    Nodes.pack ((Q.drop 8).take 8) 11946 30 2 5 vQ25_16 = vQ25_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_8 : Nodes.pack (Q.drop 8) 11946 30 2 5 0 = vQ25_8 :=
  Nodes.suffix (start := 8) (count := 8) qQ25_16 pQ25_8

private noncomputable def vQ25_0 : Nat :=
  fastBlock! Q 11946 30 2 5 0 8 vQ25_8

private theorem pQ25_0 :
    Nodes.pack (Q.take 8) 11946 30 2 5 vQ25_8 = vQ25_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_0 : Nodes.pack Q 11946 30 2 5 0 = vQ25_0 :=
  Nodes.first (count := 8) qQ25_8 pQ25_0

theorem verifyB25 : Nodes.widePack P 11946 30 2 5 0 = Nodes.widePack Q 11946 30 2 5 0 := by
  exact (Nodes.widePack_eq P 11946 30 2 5 0).trans
    (qP25_0.trans ((show vP25_0 = vQ25_0 from rfl).trans
      (qQ25_0.symm.trans (Nodes.widePack_eq Q 11946 30 2 5 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
