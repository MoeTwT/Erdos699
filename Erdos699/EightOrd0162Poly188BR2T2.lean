module

public import Erdos699.EightOrd0162Poly188BData

/-!
# Taylor check at (2, 2) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP22_184 : Nat :=
  fastBlock! P 11946 34 2 2 184 5 0

private theorem qP22_184 : Nodes.pack (P.drop 184) 11946 34 2 2 0 = vP22_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP22_176 : Nat :=
  fastBlock! P 11946 34 2 2 176 8 vP22_184

private theorem pP22_176 :
    Nodes.pack ((P.drop 176).take 8) 11946 34 2 2 vP22_184 = vP22_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_176 : Nodes.pack (P.drop 176) 11946 34 2 2 0 = vP22_176 :=
  Nodes.suffix (start := 176) (count := 8) qP22_184 pP22_176

private noncomputable def vP22_168 : Nat :=
  fastBlock! P 11946 34 2 2 168 8 vP22_176

private theorem pP22_168 :
    Nodes.pack ((P.drop 168).take 8) 11946 34 2 2 vP22_176 = vP22_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_168 : Nodes.pack (P.drop 168) 11946 34 2 2 0 = vP22_168 :=
  Nodes.suffix (start := 168) (count := 8) qP22_176 pP22_168

private noncomputable def vP22_160 : Nat :=
  fastBlock! P 11946 34 2 2 160 8 vP22_168

private theorem pP22_160 :
    Nodes.pack ((P.drop 160).take 8) 11946 34 2 2 vP22_168 = vP22_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_160 : Nodes.pack (P.drop 160) 11946 34 2 2 0 = vP22_160 :=
  Nodes.suffix (start := 160) (count := 8) qP22_168 pP22_160

private noncomputable def vP22_152 : Nat :=
  fastBlock! P 11946 34 2 2 152 8 vP22_160

private theorem pP22_152 :
    Nodes.pack ((P.drop 152).take 8) 11946 34 2 2 vP22_160 = vP22_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_152 : Nodes.pack (P.drop 152) 11946 34 2 2 0 = vP22_152 :=
  Nodes.suffix (start := 152) (count := 8) qP22_160 pP22_152

private noncomputable def vP22_144 : Nat :=
  fastBlock! P 11946 34 2 2 144 8 vP22_152

private theorem pP22_144 :
    Nodes.pack ((P.drop 144).take 8) 11946 34 2 2 vP22_152 = vP22_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_144 : Nodes.pack (P.drop 144) 11946 34 2 2 0 = vP22_144 :=
  Nodes.suffix (start := 144) (count := 8) qP22_152 pP22_144

private noncomputable def vP22_136 : Nat :=
  fastBlock! P 11946 34 2 2 136 8 vP22_144

private theorem pP22_136 :
    Nodes.pack ((P.drop 136).take 8) 11946 34 2 2 vP22_144 = vP22_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_136 : Nodes.pack (P.drop 136) 11946 34 2 2 0 = vP22_136 :=
  Nodes.suffix (start := 136) (count := 8) qP22_144 pP22_136

private noncomputable def vP22_128 : Nat :=
  fastBlock! P 11946 34 2 2 128 8 vP22_136

private theorem pP22_128 :
    Nodes.pack ((P.drop 128).take 8) 11946 34 2 2 vP22_136 = vP22_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_128 : Nodes.pack (P.drop 128) 11946 34 2 2 0 = vP22_128 :=
  Nodes.suffix (start := 128) (count := 8) qP22_136 pP22_128

private noncomputable def vP22_120 : Nat :=
  fastBlock! P 11946 34 2 2 120 8 vP22_128

private theorem pP22_120 :
    Nodes.pack ((P.drop 120).take 8) 11946 34 2 2 vP22_128 = vP22_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_120 : Nodes.pack (P.drop 120) 11946 34 2 2 0 = vP22_120 :=
  Nodes.suffix (start := 120) (count := 8) qP22_128 pP22_120

private noncomputable def vP22_112 : Nat :=
  fastBlock! P 11946 34 2 2 112 8 vP22_120

private theorem pP22_112 :
    Nodes.pack ((P.drop 112).take 8) 11946 34 2 2 vP22_120 = vP22_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_112 : Nodes.pack (P.drop 112) 11946 34 2 2 0 = vP22_112 :=
  Nodes.suffix (start := 112) (count := 8) qP22_120 pP22_112

private noncomputable def vP22_104 : Nat :=
  fastBlock! P 11946 34 2 2 104 8 vP22_112

private theorem pP22_104 :
    Nodes.pack ((P.drop 104).take 8) 11946 34 2 2 vP22_112 = vP22_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_104 : Nodes.pack (P.drop 104) 11946 34 2 2 0 = vP22_104 :=
  Nodes.suffix (start := 104) (count := 8) qP22_112 pP22_104

private noncomputable def vP22_96 : Nat :=
  fastBlock! P 11946 34 2 2 96 8 vP22_104

private theorem pP22_96 :
    Nodes.pack ((P.drop 96).take 8) 11946 34 2 2 vP22_104 = vP22_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_96 : Nodes.pack (P.drop 96) 11946 34 2 2 0 = vP22_96 :=
  Nodes.suffix (start := 96) (count := 8) qP22_104 pP22_96

private noncomputable def vP22_88 : Nat :=
  fastBlock! P 11946 34 2 2 88 8 vP22_96

private theorem pP22_88 :
    Nodes.pack ((P.drop 88).take 8) 11946 34 2 2 vP22_96 = vP22_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_88 : Nodes.pack (P.drop 88) 11946 34 2 2 0 = vP22_88 :=
  Nodes.suffix (start := 88) (count := 8) qP22_96 pP22_88

private noncomputable def vP22_80 : Nat :=
  fastBlock! P 11946 34 2 2 80 8 vP22_88

private theorem pP22_80 :
    Nodes.pack ((P.drop 80).take 8) 11946 34 2 2 vP22_88 = vP22_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_80 : Nodes.pack (P.drop 80) 11946 34 2 2 0 = vP22_80 :=
  Nodes.suffix (start := 80) (count := 8) qP22_88 pP22_80

private noncomputable def vP22_72 : Nat :=
  fastBlock! P 11946 34 2 2 72 8 vP22_80

private theorem pP22_72 :
    Nodes.pack ((P.drop 72).take 8) 11946 34 2 2 vP22_80 = vP22_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_72 : Nodes.pack (P.drop 72) 11946 34 2 2 0 = vP22_72 :=
  Nodes.suffix (start := 72) (count := 8) qP22_80 pP22_72

private noncomputable def vP22_64 : Nat :=
  fastBlock! P 11946 34 2 2 64 8 vP22_72

private theorem pP22_64 :
    Nodes.pack ((P.drop 64).take 8) 11946 34 2 2 vP22_72 = vP22_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_64 : Nodes.pack (P.drop 64) 11946 34 2 2 0 = vP22_64 :=
  Nodes.suffix (start := 64) (count := 8) qP22_72 pP22_64

private noncomputable def vP22_56 : Nat :=
  fastBlock! P 11946 34 2 2 56 8 vP22_64

private theorem pP22_56 :
    Nodes.pack ((P.drop 56).take 8) 11946 34 2 2 vP22_64 = vP22_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_56 : Nodes.pack (P.drop 56) 11946 34 2 2 0 = vP22_56 :=
  Nodes.suffix (start := 56) (count := 8) qP22_64 pP22_56

private noncomputable def vP22_48 : Nat :=
  fastBlock! P 11946 34 2 2 48 8 vP22_56

private theorem pP22_48 :
    Nodes.pack ((P.drop 48).take 8) 11946 34 2 2 vP22_56 = vP22_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_48 : Nodes.pack (P.drop 48) 11946 34 2 2 0 = vP22_48 :=
  Nodes.suffix (start := 48) (count := 8) qP22_56 pP22_48

private noncomputable def vP22_40 : Nat :=
  fastBlock! P 11946 34 2 2 40 8 vP22_48

private theorem pP22_40 :
    Nodes.pack ((P.drop 40).take 8) 11946 34 2 2 vP22_48 = vP22_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_40 : Nodes.pack (P.drop 40) 11946 34 2 2 0 = vP22_40 :=
  Nodes.suffix (start := 40) (count := 8) qP22_48 pP22_40

private noncomputable def vP22_32 : Nat :=
  fastBlock! P 11946 34 2 2 32 8 vP22_40

private theorem pP22_32 :
    Nodes.pack ((P.drop 32).take 8) 11946 34 2 2 vP22_40 = vP22_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_32 : Nodes.pack (P.drop 32) 11946 34 2 2 0 = vP22_32 :=
  Nodes.suffix (start := 32) (count := 8) qP22_40 pP22_32

private noncomputable def vP22_24 : Nat :=
  fastBlock! P 11946 34 2 2 24 8 vP22_32

private theorem pP22_24 :
    Nodes.pack ((P.drop 24).take 8) 11946 34 2 2 vP22_32 = vP22_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_24 : Nodes.pack (P.drop 24) 11946 34 2 2 0 = vP22_24 :=
  Nodes.suffix (start := 24) (count := 8) qP22_32 pP22_24

private noncomputable def vP22_16 : Nat :=
  fastBlock! P 11946 34 2 2 16 8 vP22_24

private theorem pP22_16 :
    Nodes.pack ((P.drop 16).take 8) 11946 34 2 2 vP22_24 = vP22_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_16 : Nodes.pack (P.drop 16) 11946 34 2 2 0 = vP22_16 :=
  Nodes.suffix (start := 16) (count := 8) qP22_24 pP22_16

private noncomputable def vP22_8 : Nat :=
  fastBlock! P 11946 34 2 2 8 8 vP22_16

private theorem pP22_8 :
    Nodes.pack ((P.drop 8).take 8) 11946 34 2 2 vP22_16 = vP22_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_8 : Nodes.pack (P.drop 8) 11946 34 2 2 0 = vP22_8 :=
  Nodes.suffix (start := 8) (count := 8) qP22_16 pP22_8

private noncomputable def vP22_0 : Nat :=
  fastBlock! P 11946 34 2 2 0 8 vP22_8

private theorem pP22_0 :
    Nodes.pack (P.take 8) 11946 34 2 2 vP22_8 = vP22_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_0 : Nodes.pack P 11946 34 2 2 0 = vP22_0 :=
  Nodes.first (count := 8) qP22_8 pP22_0

private noncomputable def vQ22_184 : Nat :=
  fastBlock! Q 11946 34 2 2 184 5 0

private theorem qQ22_184 : Nodes.pack (Q.drop 184) 11946 34 2 2 0 = vQ22_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ22_176 : Nat :=
  fastBlock! Q 11946 34 2 2 176 8 vQ22_184

private theorem pQ22_176 :
    Nodes.pack ((Q.drop 176).take 8) 11946 34 2 2 vQ22_184 = vQ22_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_176 : Nodes.pack (Q.drop 176) 11946 34 2 2 0 = vQ22_176 :=
  Nodes.suffix (start := 176) (count := 8) qQ22_184 pQ22_176

private noncomputable def vQ22_168 : Nat :=
  fastBlock! Q 11946 34 2 2 168 8 vQ22_176

private theorem pQ22_168 :
    Nodes.pack ((Q.drop 168).take 8) 11946 34 2 2 vQ22_176 = vQ22_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_168 : Nodes.pack (Q.drop 168) 11946 34 2 2 0 = vQ22_168 :=
  Nodes.suffix (start := 168) (count := 8) qQ22_176 pQ22_168

private noncomputable def vQ22_160 : Nat :=
  fastBlock! Q 11946 34 2 2 160 8 vQ22_168

private theorem pQ22_160 :
    Nodes.pack ((Q.drop 160).take 8) 11946 34 2 2 vQ22_168 = vQ22_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_160 : Nodes.pack (Q.drop 160) 11946 34 2 2 0 = vQ22_160 :=
  Nodes.suffix (start := 160) (count := 8) qQ22_168 pQ22_160

private noncomputable def vQ22_152 : Nat :=
  fastBlock! Q 11946 34 2 2 152 8 vQ22_160

private theorem pQ22_152 :
    Nodes.pack ((Q.drop 152).take 8) 11946 34 2 2 vQ22_160 = vQ22_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_152 : Nodes.pack (Q.drop 152) 11946 34 2 2 0 = vQ22_152 :=
  Nodes.suffix (start := 152) (count := 8) qQ22_160 pQ22_152

private noncomputable def vQ22_144 : Nat :=
  fastBlock! Q 11946 34 2 2 144 8 vQ22_152

private theorem pQ22_144 :
    Nodes.pack ((Q.drop 144).take 8) 11946 34 2 2 vQ22_152 = vQ22_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_144 : Nodes.pack (Q.drop 144) 11946 34 2 2 0 = vQ22_144 :=
  Nodes.suffix (start := 144) (count := 8) qQ22_152 pQ22_144

private noncomputable def vQ22_136 : Nat :=
  fastBlock! Q 11946 34 2 2 136 8 vQ22_144

private theorem pQ22_136 :
    Nodes.pack ((Q.drop 136).take 8) 11946 34 2 2 vQ22_144 = vQ22_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_136 : Nodes.pack (Q.drop 136) 11946 34 2 2 0 = vQ22_136 :=
  Nodes.suffix (start := 136) (count := 8) qQ22_144 pQ22_136

private noncomputable def vQ22_128 : Nat :=
  fastBlock! Q 11946 34 2 2 128 8 vQ22_136

private theorem pQ22_128 :
    Nodes.pack ((Q.drop 128).take 8) 11946 34 2 2 vQ22_136 = vQ22_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_128 : Nodes.pack (Q.drop 128) 11946 34 2 2 0 = vQ22_128 :=
  Nodes.suffix (start := 128) (count := 8) qQ22_136 pQ22_128

private noncomputable def vQ22_120 : Nat :=
  fastBlock! Q 11946 34 2 2 120 8 vQ22_128

private theorem pQ22_120 :
    Nodes.pack ((Q.drop 120).take 8) 11946 34 2 2 vQ22_128 = vQ22_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_120 : Nodes.pack (Q.drop 120) 11946 34 2 2 0 = vQ22_120 :=
  Nodes.suffix (start := 120) (count := 8) qQ22_128 pQ22_120

private noncomputable def vQ22_112 : Nat :=
  fastBlock! Q 11946 34 2 2 112 8 vQ22_120

private theorem pQ22_112 :
    Nodes.pack ((Q.drop 112).take 8) 11946 34 2 2 vQ22_120 = vQ22_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_112 : Nodes.pack (Q.drop 112) 11946 34 2 2 0 = vQ22_112 :=
  Nodes.suffix (start := 112) (count := 8) qQ22_120 pQ22_112

private noncomputable def vQ22_104 : Nat :=
  fastBlock! Q 11946 34 2 2 104 8 vQ22_112

private theorem pQ22_104 :
    Nodes.pack ((Q.drop 104).take 8) 11946 34 2 2 vQ22_112 = vQ22_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_104 : Nodes.pack (Q.drop 104) 11946 34 2 2 0 = vQ22_104 :=
  Nodes.suffix (start := 104) (count := 8) qQ22_112 pQ22_104

private noncomputable def vQ22_96 : Nat :=
  fastBlock! Q 11946 34 2 2 96 8 vQ22_104

private theorem pQ22_96 :
    Nodes.pack ((Q.drop 96).take 8) 11946 34 2 2 vQ22_104 = vQ22_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_96 : Nodes.pack (Q.drop 96) 11946 34 2 2 0 = vQ22_96 :=
  Nodes.suffix (start := 96) (count := 8) qQ22_104 pQ22_96

private noncomputable def vQ22_88 : Nat :=
  fastBlock! Q 11946 34 2 2 88 8 vQ22_96

private theorem pQ22_88 :
    Nodes.pack ((Q.drop 88).take 8) 11946 34 2 2 vQ22_96 = vQ22_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_88 : Nodes.pack (Q.drop 88) 11946 34 2 2 0 = vQ22_88 :=
  Nodes.suffix (start := 88) (count := 8) qQ22_96 pQ22_88

private noncomputable def vQ22_80 : Nat :=
  fastBlock! Q 11946 34 2 2 80 8 vQ22_88

private theorem pQ22_80 :
    Nodes.pack ((Q.drop 80).take 8) 11946 34 2 2 vQ22_88 = vQ22_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_80 : Nodes.pack (Q.drop 80) 11946 34 2 2 0 = vQ22_80 :=
  Nodes.suffix (start := 80) (count := 8) qQ22_88 pQ22_80

private noncomputable def vQ22_72 : Nat :=
  fastBlock! Q 11946 34 2 2 72 8 vQ22_80

private theorem pQ22_72 :
    Nodes.pack ((Q.drop 72).take 8) 11946 34 2 2 vQ22_80 = vQ22_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_72 : Nodes.pack (Q.drop 72) 11946 34 2 2 0 = vQ22_72 :=
  Nodes.suffix (start := 72) (count := 8) qQ22_80 pQ22_72

private noncomputable def vQ22_64 : Nat :=
  fastBlock! Q 11946 34 2 2 64 8 vQ22_72

private theorem pQ22_64 :
    Nodes.pack ((Q.drop 64).take 8) 11946 34 2 2 vQ22_72 = vQ22_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_64 : Nodes.pack (Q.drop 64) 11946 34 2 2 0 = vQ22_64 :=
  Nodes.suffix (start := 64) (count := 8) qQ22_72 pQ22_64

private noncomputable def vQ22_56 : Nat :=
  fastBlock! Q 11946 34 2 2 56 8 vQ22_64

private theorem pQ22_56 :
    Nodes.pack ((Q.drop 56).take 8) 11946 34 2 2 vQ22_64 = vQ22_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_56 : Nodes.pack (Q.drop 56) 11946 34 2 2 0 = vQ22_56 :=
  Nodes.suffix (start := 56) (count := 8) qQ22_64 pQ22_56

private noncomputable def vQ22_48 : Nat :=
  fastBlock! Q 11946 34 2 2 48 8 vQ22_56

private theorem pQ22_48 :
    Nodes.pack ((Q.drop 48).take 8) 11946 34 2 2 vQ22_56 = vQ22_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_48 : Nodes.pack (Q.drop 48) 11946 34 2 2 0 = vQ22_48 :=
  Nodes.suffix (start := 48) (count := 8) qQ22_56 pQ22_48

private noncomputable def vQ22_40 : Nat :=
  fastBlock! Q 11946 34 2 2 40 8 vQ22_48

private theorem pQ22_40 :
    Nodes.pack ((Q.drop 40).take 8) 11946 34 2 2 vQ22_48 = vQ22_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_40 : Nodes.pack (Q.drop 40) 11946 34 2 2 0 = vQ22_40 :=
  Nodes.suffix (start := 40) (count := 8) qQ22_48 pQ22_40

private noncomputable def vQ22_32 : Nat :=
  fastBlock! Q 11946 34 2 2 32 8 vQ22_40

private theorem pQ22_32 :
    Nodes.pack ((Q.drop 32).take 8) 11946 34 2 2 vQ22_40 = vQ22_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_32 : Nodes.pack (Q.drop 32) 11946 34 2 2 0 = vQ22_32 :=
  Nodes.suffix (start := 32) (count := 8) qQ22_40 pQ22_32

private noncomputable def vQ22_24 : Nat :=
  fastBlock! Q 11946 34 2 2 24 8 vQ22_32

private theorem pQ22_24 :
    Nodes.pack ((Q.drop 24).take 8) 11946 34 2 2 vQ22_32 = vQ22_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_24 : Nodes.pack (Q.drop 24) 11946 34 2 2 0 = vQ22_24 :=
  Nodes.suffix (start := 24) (count := 8) qQ22_32 pQ22_24

private noncomputable def vQ22_16 : Nat :=
  fastBlock! Q 11946 34 2 2 16 8 vQ22_24

private theorem pQ22_16 :
    Nodes.pack ((Q.drop 16).take 8) 11946 34 2 2 vQ22_24 = vQ22_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_16 : Nodes.pack (Q.drop 16) 11946 34 2 2 0 = vQ22_16 :=
  Nodes.suffix (start := 16) (count := 8) qQ22_24 pQ22_16

private noncomputable def vQ22_8 : Nat :=
  fastBlock! Q 11946 34 2 2 8 8 vQ22_16

private theorem pQ22_8 :
    Nodes.pack ((Q.drop 8).take 8) 11946 34 2 2 vQ22_16 = vQ22_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_8 : Nodes.pack (Q.drop 8) 11946 34 2 2 0 = vQ22_8 :=
  Nodes.suffix (start := 8) (count := 8) qQ22_16 pQ22_8

private noncomputable def vQ22_0 : Nat :=
  fastBlock! Q 11946 34 2 2 0 8 vQ22_8

private theorem pQ22_0 :
    Nodes.pack (Q.take 8) 11946 34 2 2 vQ22_8 = vQ22_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_0 : Nodes.pack Q 11946 34 2 2 0 = vQ22_0 :=
  Nodes.first (count := 8) qQ22_8 pQ22_0

theorem verifyB22 : Nodes.widePack P 11946 34 2 2 0 = Nodes.widePack Q 11946 34 2 2 0 := by
  exact (Nodes.widePack_eq P 11946 34 2 2 0).trans
    (qP22_0.trans ((show vP22_0 = vQ22_0 from rfl).trans
      (qQ22_0.symm.trans (Nodes.widePack_eq Q 11946 34 2 2 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
