module

public import Erdos699.EightOrd0162Poly188BData

/-!
# Taylor check at (2, 3) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP23_184 : Nat :=
  fastBlock! P 11946 35 2 3 184 5 0

private theorem qP23_184 : Nodes.pack (P.drop 184) 11946 35 2 3 0 = vP23_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP23_176 : Nat :=
  fastBlock! P 11946 35 2 3 176 8 vP23_184

private theorem pP23_176 :
    Nodes.pack ((P.drop 176).take 8) 11946 35 2 3 vP23_184 = vP23_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_176 : Nodes.pack (P.drop 176) 11946 35 2 3 0 = vP23_176 :=
  Nodes.suffix (start := 176) (count := 8) qP23_184 pP23_176

private noncomputable def vP23_168 : Nat :=
  fastBlock! P 11946 35 2 3 168 8 vP23_176

private theorem pP23_168 :
    Nodes.pack ((P.drop 168).take 8) 11946 35 2 3 vP23_176 = vP23_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_168 : Nodes.pack (P.drop 168) 11946 35 2 3 0 = vP23_168 :=
  Nodes.suffix (start := 168) (count := 8) qP23_176 pP23_168

private noncomputable def vP23_160 : Nat :=
  fastBlock! P 11946 35 2 3 160 8 vP23_168

private theorem pP23_160 :
    Nodes.pack ((P.drop 160).take 8) 11946 35 2 3 vP23_168 = vP23_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_160 : Nodes.pack (P.drop 160) 11946 35 2 3 0 = vP23_160 :=
  Nodes.suffix (start := 160) (count := 8) qP23_168 pP23_160

private noncomputable def vP23_152 : Nat :=
  fastBlock! P 11946 35 2 3 152 8 vP23_160

private theorem pP23_152 :
    Nodes.pack ((P.drop 152).take 8) 11946 35 2 3 vP23_160 = vP23_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_152 : Nodes.pack (P.drop 152) 11946 35 2 3 0 = vP23_152 :=
  Nodes.suffix (start := 152) (count := 8) qP23_160 pP23_152

private noncomputable def vP23_144 : Nat :=
  fastBlock! P 11946 35 2 3 144 8 vP23_152

private theorem pP23_144 :
    Nodes.pack ((P.drop 144).take 8) 11946 35 2 3 vP23_152 = vP23_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_144 : Nodes.pack (P.drop 144) 11946 35 2 3 0 = vP23_144 :=
  Nodes.suffix (start := 144) (count := 8) qP23_152 pP23_144

private noncomputable def vP23_136 : Nat :=
  fastBlock! P 11946 35 2 3 136 8 vP23_144

private theorem pP23_136 :
    Nodes.pack ((P.drop 136).take 8) 11946 35 2 3 vP23_144 = vP23_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_136 : Nodes.pack (P.drop 136) 11946 35 2 3 0 = vP23_136 :=
  Nodes.suffix (start := 136) (count := 8) qP23_144 pP23_136

private noncomputable def vP23_128 : Nat :=
  fastBlock! P 11946 35 2 3 128 8 vP23_136

private theorem pP23_128 :
    Nodes.pack ((P.drop 128).take 8) 11946 35 2 3 vP23_136 = vP23_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_128 : Nodes.pack (P.drop 128) 11946 35 2 3 0 = vP23_128 :=
  Nodes.suffix (start := 128) (count := 8) qP23_136 pP23_128

private noncomputable def vP23_120 : Nat :=
  fastBlock! P 11946 35 2 3 120 8 vP23_128

private theorem pP23_120 :
    Nodes.pack ((P.drop 120).take 8) 11946 35 2 3 vP23_128 = vP23_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_120 : Nodes.pack (P.drop 120) 11946 35 2 3 0 = vP23_120 :=
  Nodes.suffix (start := 120) (count := 8) qP23_128 pP23_120

private noncomputable def vP23_112 : Nat :=
  fastBlock! P 11946 35 2 3 112 8 vP23_120

private theorem pP23_112 :
    Nodes.pack ((P.drop 112).take 8) 11946 35 2 3 vP23_120 = vP23_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_112 : Nodes.pack (P.drop 112) 11946 35 2 3 0 = vP23_112 :=
  Nodes.suffix (start := 112) (count := 8) qP23_120 pP23_112

private noncomputable def vP23_104 : Nat :=
  fastBlock! P 11946 35 2 3 104 8 vP23_112

private theorem pP23_104 :
    Nodes.pack ((P.drop 104).take 8) 11946 35 2 3 vP23_112 = vP23_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_104 : Nodes.pack (P.drop 104) 11946 35 2 3 0 = vP23_104 :=
  Nodes.suffix (start := 104) (count := 8) qP23_112 pP23_104

private noncomputable def vP23_96 : Nat :=
  fastBlock! P 11946 35 2 3 96 8 vP23_104

private theorem pP23_96 :
    Nodes.pack ((P.drop 96).take 8) 11946 35 2 3 vP23_104 = vP23_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_96 : Nodes.pack (P.drop 96) 11946 35 2 3 0 = vP23_96 :=
  Nodes.suffix (start := 96) (count := 8) qP23_104 pP23_96

private noncomputable def vP23_88 : Nat :=
  fastBlock! P 11946 35 2 3 88 8 vP23_96

private theorem pP23_88 :
    Nodes.pack ((P.drop 88).take 8) 11946 35 2 3 vP23_96 = vP23_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_88 : Nodes.pack (P.drop 88) 11946 35 2 3 0 = vP23_88 :=
  Nodes.suffix (start := 88) (count := 8) qP23_96 pP23_88

private noncomputable def vP23_80 : Nat :=
  fastBlock! P 11946 35 2 3 80 8 vP23_88

private theorem pP23_80 :
    Nodes.pack ((P.drop 80).take 8) 11946 35 2 3 vP23_88 = vP23_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_80 : Nodes.pack (P.drop 80) 11946 35 2 3 0 = vP23_80 :=
  Nodes.suffix (start := 80) (count := 8) qP23_88 pP23_80

private noncomputable def vP23_72 : Nat :=
  fastBlock! P 11946 35 2 3 72 8 vP23_80

private theorem pP23_72 :
    Nodes.pack ((P.drop 72).take 8) 11946 35 2 3 vP23_80 = vP23_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_72 : Nodes.pack (P.drop 72) 11946 35 2 3 0 = vP23_72 :=
  Nodes.suffix (start := 72) (count := 8) qP23_80 pP23_72

private noncomputable def vP23_64 : Nat :=
  fastBlock! P 11946 35 2 3 64 8 vP23_72

private theorem pP23_64 :
    Nodes.pack ((P.drop 64).take 8) 11946 35 2 3 vP23_72 = vP23_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_64 : Nodes.pack (P.drop 64) 11946 35 2 3 0 = vP23_64 :=
  Nodes.suffix (start := 64) (count := 8) qP23_72 pP23_64

private noncomputable def vP23_56 : Nat :=
  fastBlock! P 11946 35 2 3 56 8 vP23_64

private theorem pP23_56 :
    Nodes.pack ((P.drop 56).take 8) 11946 35 2 3 vP23_64 = vP23_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_56 : Nodes.pack (P.drop 56) 11946 35 2 3 0 = vP23_56 :=
  Nodes.suffix (start := 56) (count := 8) qP23_64 pP23_56

private noncomputable def vP23_48 : Nat :=
  fastBlock! P 11946 35 2 3 48 8 vP23_56

private theorem pP23_48 :
    Nodes.pack ((P.drop 48).take 8) 11946 35 2 3 vP23_56 = vP23_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_48 : Nodes.pack (P.drop 48) 11946 35 2 3 0 = vP23_48 :=
  Nodes.suffix (start := 48) (count := 8) qP23_56 pP23_48

private noncomputable def vP23_40 : Nat :=
  fastBlock! P 11946 35 2 3 40 8 vP23_48

private theorem pP23_40 :
    Nodes.pack ((P.drop 40).take 8) 11946 35 2 3 vP23_48 = vP23_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_40 : Nodes.pack (P.drop 40) 11946 35 2 3 0 = vP23_40 :=
  Nodes.suffix (start := 40) (count := 8) qP23_48 pP23_40

private noncomputable def vP23_32 : Nat :=
  fastBlock! P 11946 35 2 3 32 8 vP23_40

private theorem pP23_32 :
    Nodes.pack ((P.drop 32).take 8) 11946 35 2 3 vP23_40 = vP23_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_32 : Nodes.pack (P.drop 32) 11946 35 2 3 0 = vP23_32 :=
  Nodes.suffix (start := 32) (count := 8) qP23_40 pP23_32

private noncomputable def vP23_24 : Nat :=
  fastBlock! P 11946 35 2 3 24 8 vP23_32

private theorem pP23_24 :
    Nodes.pack ((P.drop 24).take 8) 11946 35 2 3 vP23_32 = vP23_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_24 : Nodes.pack (P.drop 24) 11946 35 2 3 0 = vP23_24 :=
  Nodes.suffix (start := 24) (count := 8) qP23_32 pP23_24

private noncomputable def vP23_16 : Nat :=
  fastBlock! P 11946 35 2 3 16 8 vP23_24

private theorem pP23_16 :
    Nodes.pack ((P.drop 16).take 8) 11946 35 2 3 vP23_24 = vP23_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_16 : Nodes.pack (P.drop 16) 11946 35 2 3 0 = vP23_16 :=
  Nodes.suffix (start := 16) (count := 8) qP23_24 pP23_16

private noncomputable def vP23_8 : Nat :=
  fastBlock! P 11946 35 2 3 8 8 vP23_16

private theorem pP23_8 :
    Nodes.pack ((P.drop 8).take 8) 11946 35 2 3 vP23_16 = vP23_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_8 : Nodes.pack (P.drop 8) 11946 35 2 3 0 = vP23_8 :=
  Nodes.suffix (start := 8) (count := 8) qP23_16 pP23_8

private noncomputable def vP23_0 : Nat :=
  fastBlock! P 11946 35 2 3 0 8 vP23_8

private theorem pP23_0 :
    Nodes.pack (P.take 8) 11946 35 2 3 vP23_8 = vP23_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP23_0 : Nodes.pack P 11946 35 2 3 0 = vP23_0 :=
  Nodes.first (count := 8) qP23_8 pP23_0

private noncomputable def vQ23_184 : Nat :=
  fastBlock! Q 11946 35 2 3 184 5 0

private theorem qQ23_184 : Nodes.pack (Q.drop 184) 11946 35 2 3 0 = vQ23_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ23_176 : Nat :=
  fastBlock! Q 11946 35 2 3 176 8 vQ23_184

private theorem pQ23_176 :
    Nodes.pack ((Q.drop 176).take 8) 11946 35 2 3 vQ23_184 = vQ23_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_176 : Nodes.pack (Q.drop 176) 11946 35 2 3 0 = vQ23_176 :=
  Nodes.suffix (start := 176) (count := 8) qQ23_184 pQ23_176

private noncomputable def vQ23_168 : Nat :=
  fastBlock! Q 11946 35 2 3 168 8 vQ23_176

private theorem pQ23_168 :
    Nodes.pack ((Q.drop 168).take 8) 11946 35 2 3 vQ23_176 = vQ23_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_168 : Nodes.pack (Q.drop 168) 11946 35 2 3 0 = vQ23_168 :=
  Nodes.suffix (start := 168) (count := 8) qQ23_176 pQ23_168

private noncomputable def vQ23_160 : Nat :=
  fastBlock! Q 11946 35 2 3 160 8 vQ23_168

private theorem pQ23_160 :
    Nodes.pack ((Q.drop 160).take 8) 11946 35 2 3 vQ23_168 = vQ23_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_160 : Nodes.pack (Q.drop 160) 11946 35 2 3 0 = vQ23_160 :=
  Nodes.suffix (start := 160) (count := 8) qQ23_168 pQ23_160

private noncomputable def vQ23_152 : Nat :=
  fastBlock! Q 11946 35 2 3 152 8 vQ23_160

private theorem pQ23_152 :
    Nodes.pack ((Q.drop 152).take 8) 11946 35 2 3 vQ23_160 = vQ23_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_152 : Nodes.pack (Q.drop 152) 11946 35 2 3 0 = vQ23_152 :=
  Nodes.suffix (start := 152) (count := 8) qQ23_160 pQ23_152

private noncomputable def vQ23_144 : Nat :=
  fastBlock! Q 11946 35 2 3 144 8 vQ23_152

private theorem pQ23_144 :
    Nodes.pack ((Q.drop 144).take 8) 11946 35 2 3 vQ23_152 = vQ23_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_144 : Nodes.pack (Q.drop 144) 11946 35 2 3 0 = vQ23_144 :=
  Nodes.suffix (start := 144) (count := 8) qQ23_152 pQ23_144

private noncomputable def vQ23_136 : Nat :=
  fastBlock! Q 11946 35 2 3 136 8 vQ23_144

private theorem pQ23_136 :
    Nodes.pack ((Q.drop 136).take 8) 11946 35 2 3 vQ23_144 = vQ23_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_136 : Nodes.pack (Q.drop 136) 11946 35 2 3 0 = vQ23_136 :=
  Nodes.suffix (start := 136) (count := 8) qQ23_144 pQ23_136

private noncomputable def vQ23_128 : Nat :=
  fastBlock! Q 11946 35 2 3 128 8 vQ23_136

private theorem pQ23_128 :
    Nodes.pack ((Q.drop 128).take 8) 11946 35 2 3 vQ23_136 = vQ23_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_128 : Nodes.pack (Q.drop 128) 11946 35 2 3 0 = vQ23_128 :=
  Nodes.suffix (start := 128) (count := 8) qQ23_136 pQ23_128

private noncomputable def vQ23_120 : Nat :=
  fastBlock! Q 11946 35 2 3 120 8 vQ23_128

private theorem pQ23_120 :
    Nodes.pack ((Q.drop 120).take 8) 11946 35 2 3 vQ23_128 = vQ23_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_120 : Nodes.pack (Q.drop 120) 11946 35 2 3 0 = vQ23_120 :=
  Nodes.suffix (start := 120) (count := 8) qQ23_128 pQ23_120

private noncomputable def vQ23_112 : Nat :=
  fastBlock! Q 11946 35 2 3 112 8 vQ23_120

private theorem pQ23_112 :
    Nodes.pack ((Q.drop 112).take 8) 11946 35 2 3 vQ23_120 = vQ23_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_112 : Nodes.pack (Q.drop 112) 11946 35 2 3 0 = vQ23_112 :=
  Nodes.suffix (start := 112) (count := 8) qQ23_120 pQ23_112

private noncomputable def vQ23_104 : Nat :=
  fastBlock! Q 11946 35 2 3 104 8 vQ23_112

private theorem pQ23_104 :
    Nodes.pack ((Q.drop 104).take 8) 11946 35 2 3 vQ23_112 = vQ23_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_104 : Nodes.pack (Q.drop 104) 11946 35 2 3 0 = vQ23_104 :=
  Nodes.suffix (start := 104) (count := 8) qQ23_112 pQ23_104

private noncomputable def vQ23_96 : Nat :=
  fastBlock! Q 11946 35 2 3 96 8 vQ23_104

private theorem pQ23_96 :
    Nodes.pack ((Q.drop 96).take 8) 11946 35 2 3 vQ23_104 = vQ23_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_96 : Nodes.pack (Q.drop 96) 11946 35 2 3 0 = vQ23_96 :=
  Nodes.suffix (start := 96) (count := 8) qQ23_104 pQ23_96

private noncomputable def vQ23_88 : Nat :=
  fastBlock! Q 11946 35 2 3 88 8 vQ23_96

private theorem pQ23_88 :
    Nodes.pack ((Q.drop 88).take 8) 11946 35 2 3 vQ23_96 = vQ23_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_88 : Nodes.pack (Q.drop 88) 11946 35 2 3 0 = vQ23_88 :=
  Nodes.suffix (start := 88) (count := 8) qQ23_96 pQ23_88

private noncomputable def vQ23_80 : Nat :=
  fastBlock! Q 11946 35 2 3 80 8 vQ23_88

private theorem pQ23_80 :
    Nodes.pack ((Q.drop 80).take 8) 11946 35 2 3 vQ23_88 = vQ23_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_80 : Nodes.pack (Q.drop 80) 11946 35 2 3 0 = vQ23_80 :=
  Nodes.suffix (start := 80) (count := 8) qQ23_88 pQ23_80

private noncomputable def vQ23_72 : Nat :=
  fastBlock! Q 11946 35 2 3 72 8 vQ23_80

private theorem pQ23_72 :
    Nodes.pack ((Q.drop 72).take 8) 11946 35 2 3 vQ23_80 = vQ23_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_72 : Nodes.pack (Q.drop 72) 11946 35 2 3 0 = vQ23_72 :=
  Nodes.suffix (start := 72) (count := 8) qQ23_80 pQ23_72

private noncomputable def vQ23_64 : Nat :=
  fastBlock! Q 11946 35 2 3 64 8 vQ23_72

private theorem pQ23_64 :
    Nodes.pack ((Q.drop 64).take 8) 11946 35 2 3 vQ23_72 = vQ23_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_64 : Nodes.pack (Q.drop 64) 11946 35 2 3 0 = vQ23_64 :=
  Nodes.suffix (start := 64) (count := 8) qQ23_72 pQ23_64

private noncomputable def vQ23_56 : Nat :=
  fastBlock! Q 11946 35 2 3 56 8 vQ23_64

private theorem pQ23_56 :
    Nodes.pack ((Q.drop 56).take 8) 11946 35 2 3 vQ23_64 = vQ23_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_56 : Nodes.pack (Q.drop 56) 11946 35 2 3 0 = vQ23_56 :=
  Nodes.suffix (start := 56) (count := 8) qQ23_64 pQ23_56

private noncomputable def vQ23_48 : Nat :=
  fastBlock! Q 11946 35 2 3 48 8 vQ23_56

private theorem pQ23_48 :
    Nodes.pack ((Q.drop 48).take 8) 11946 35 2 3 vQ23_56 = vQ23_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_48 : Nodes.pack (Q.drop 48) 11946 35 2 3 0 = vQ23_48 :=
  Nodes.suffix (start := 48) (count := 8) qQ23_56 pQ23_48

private noncomputable def vQ23_40 : Nat :=
  fastBlock! Q 11946 35 2 3 40 8 vQ23_48

private theorem pQ23_40 :
    Nodes.pack ((Q.drop 40).take 8) 11946 35 2 3 vQ23_48 = vQ23_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_40 : Nodes.pack (Q.drop 40) 11946 35 2 3 0 = vQ23_40 :=
  Nodes.suffix (start := 40) (count := 8) qQ23_48 pQ23_40

private noncomputable def vQ23_32 : Nat :=
  fastBlock! Q 11946 35 2 3 32 8 vQ23_40

private theorem pQ23_32 :
    Nodes.pack ((Q.drop 32).take 8) 11946 35 2 3 vQ23_40 = vQ23_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_32 : Nodes.pack (Q.drop 32) 11946 35 2 3 0 = vQ23_32 :=
  Nodes.suffix (start := 32) (count := 8) qQ23_40 pQ23_32

private noncomputable def vQ23_24 : Nat :=
  fastBlock! Q 11946 35 2 3 24 8 vQ23_32

private theorem pQ23_24 :
    Nodes.pack ((Q.drop 24).take 8) 11946 35 2 3 vQ23_32 = vQ23_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_24 : Nodes.pack (Q.drop 24) 11946 35 2 3 0 = vQ23_24 :=
  Nodes.suffix (start := 24) (count := 8) qQ23_32 pQ23_24

private noncomputable def vQ23_16 : Nat :=
  fastBlock! Q 11946 35 2 3 16 8 vQ23_24

private theorem pQ23_16 :
    Nodes.pack ((Q.drop 16).take 8) 11946 35 2 3 vQ23_24 = vQ23_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_16 : Nodes.pack (Q.drop 16) 11946 35 2 3 0 = vQ23_16 :=
  Nodes.suffix (start := 16) (count := 8) qQ23_24 pQ23_16

private noncomputable def vQ23_8 : Nat :=
  fastBlock! Q 11946 35 2 3 8 8 vQ23_16

private theorem pQ23_8 :
    Nodes.pack ((Q.drop 8).take 8) 11946 35 2 3 vQ23_16 = vQ23_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_8 : Nodes.pack (Q.drop 8) 11946 35 2 3 0 = vQ23_8 :=
  Nodes.suffix (start := 8) (count := 8) qQ23_16 pQ23_8

private noncomputable def vQ23_0 : Nat :=
  fastBlock! Q 11946 35 2 3 0 8 vQ23_8

private theorem pQ23_0 :
    Nodes.pack (Q.take 8) 11946 35 2 3 vQ23_8 = vQ23_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ23_0 : Nodes.pack Q 11946 35 2 3 0 = vQ23_0 :=
  Nodes.first (count := 8) qQ23_8 pQ23_0

theorem verifyB23 : Nodes.widePack P 11946 35 2 3 0 = Nodes.widePack Q 11946 35 2 3 0 := by
  exact (Nodes.widePack_eq P 11946 35 2 3 0).trans
    (qP23_0.trans ((show vP23_0 = vQ23_0 from rfl).trans
      (qQ23_0.symm.trans (Nodes.widePack_eq Q 11946 35 2 3 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
