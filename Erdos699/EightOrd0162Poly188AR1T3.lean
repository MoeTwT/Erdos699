module

public import Erdos699.EightOrd0162Poly188AData

/-!
# Taylor check at (1, 3) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL13_184 : Nat :=
  fastBlock! L 11946 36 1 3 184 5 0

private theorem qL13_184 : Nodes.pack (L.drop 184) 11946 36 1 3 0 = vL13_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL13_176 : Nat :=
  fastBlock! L 11946 36 1 3 176 8 vL13_184

private theorem pL13_176 :
    Nodes.pack ((L.drop 176).take 8) 11946 36 1 3 vL13_184 = vL13_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_176 : Nodes.pack (L.drop 176) 11946 36 1 3 0 = vL13_176 :=
  Nodes.suffix (start := 176) (count := 8) qL13_184 pL13_176

private noncomputable def vL13_168 : Nat :=
  fastBlock! L 11946 36 1 3 168 8 vL13_176

private theorem pL13_168 :
    Nodes.pack ((L.drop 168).take 8) 11946 36 1 3 vL13_176 = vL13_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_168 : Nodes.pack (L.drop 168) 11946 36 1 3 0 = vL13_168 :=
  Nodes.suffix (start := 168) (count := 8) qL13_176 pL13_168

private noncomputable def vL13_160 : Nat :=
  fastBlock! L 11946 36 1 3 160 8 vL13_168

private theorem pL13_160 :
    Nodes.pack ((L.drop 160).take 8) 11946 36 1 3 vL13_168 = vL13_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_160 : Nodes.pack (L.drop 160) 11946 36 1 3 0 = vL13_160 :=
  Nodes.suffix (start := 160) (count := 8) qL13_168 pL13_160

private noncomputable def vL13_152 : Nat :=
  fastBlock! L 11946 36 1 3 152 8 vL13_160

private theorem pL13_152 :
    Nodes.pack ((L.drop 152).take 8) 11946 36 1 3 vL13_160 = vL13_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_152 : Nodes.pack (L.drop 152) 11946 36 1 3 0 = vL13_152 :=
  Nodes.suffix (start := 152) (count := 8) qL13_160 pL13_152

private noncomputable def vL13_144 : Nat :=
  fastBlock! L 11946 36 1 3 144 8 vL13_152

private theorem pL13_144 :
    Nodes.pack ((L.drop 144).take 8) 11946 36 1 3 vL13_152 = vL13_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_144 : Nodes.pack (L.drop 144) 11946 36 1 3 0 = vL13_144 :=
  Nodes.suffix (start := 144) (count := 8) qL13_152 pL13_144

private noncomputable def vL13_136 : Nat :=
  fastBlock! L 11946 36 1 3 136 8 vL13_144

private theorem pL13_136 :
    Nodes.pack ((L.drop 136).take 8) 11946 36 1 3 vL13_144 = vL13_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_136 : Nodes.pack (L.drop 136) 11946 36 1 3 0 = vL13_136 :=
  Nodes.suffix (start := 136) (count := 8) qL13_144 pL13_136

private noncomputable def vL13_128 : Nat :=
  fastBlock! L 11946 36 1 3 128 8 vL13_136

private theorem pL13_128 :
    Nodes.pack ((L.drop 128).take 8) 11946 36 1 3 vL13_136 = vL13_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_128 : Nodes.pack (L.drop 128) 11946 36 1 3 0 = vL13_128 :=
  Nodes.suffix (start := 128) (count := 8) qL13_136 pL13_128

private noncomputable def vL13_120 : Nat :=
  fastBlock! L 11946 36 1 3 120 8 vL13_128

private theorem pL13_120 :
    Nodes.pack ((L.drop 120).take 8) 11946 36 1 3 vL13_128 = vL13_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_120 : Nodes.pack (L.drop 120) 11946 36 1 3 0 = vL13_120 :=
  Nodes.suffix (start := 120) (count := 8) qL13_128 pL13_120

private noncomputable def vL13_112 : Nat :=
  fastBlock! L 11946 36 1 3 112 8 vL13_120

private theorem pL13_112 :
    Nodes.pack ((L.drop 112).take 8) 11946 36 1 3 vL13_120 = vL13_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_112 : Nodes.pack (L.drop 112) 11946 36 1 3 0 = vL13_112 :=
  Nodes.suffix (start := 112) (count := 8) qL13_120 pL13_112

private noncomputable def vL13_104 : Nat :=
  fastBlock! L 11946 36 1 3 104 8 vL13_112

private theorem pL13_104 :
    Nodes.pack ((L.drop 104).take 8) 11946 36 1 3 vL13_112 = vL13_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_104 : Nodes.pack (L.drop 104) 11946 36 1 3 0 = vL13_104 :=
  Nodes.suffix (start := 104) (count := 8) qL13_112 pL13_104

private noncomputable def vL13_96 : Nat :=
  fastBlock! L 11946 36 1 3 96 8 vL13_104

private theorem pL13_96 :
    Nodes.pack ((L.drop 96).take 8) 11946 36 1 3 vL13_104 = vL13_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_96 : Nodes.pack (L.drop 96) 11946 36 1 3 0 = vL13_96 :=
  Nodes.suffix (start := 96) (count := 8) qL13_104 pL13_96

private noncomputable def vL13_88 : Nat :=
  fastBlock! L 11946 36 1 3 88 8 vL13_96

private theorem pL13_88 :
    Nodes.pack ((L.drop 88).take 8) 11946 36 1 3 vL13_96 = vL13_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_88 : Nodes.pack (L.drop 88) 11946 36 1 3 0 = vL13_88 :=
  Nodes.suffix (start := 88) (count := 8) qL13_96 pL13_88

private noncomputable def vL13_80 : Nat :=
  fastBlock! L 11946 36 1 3 80 8 vL13_88

private theorem pL13_80 :
    Nodes.pack ((L.drop 80).take 8) 11946 36 1 3 vL13_88 = vL13_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_80 : Nodes.pack (L.drop 80) 11946 36 1 3 0 = vL13_80 :=
  Nodes.suffix (start := 80) (count := 8) qL13_88 pL13_80

private noncomputable def vL13_72 : Nat :=
  fastBlock! L 11946 36 1 3 72 8 vL13_80

private theorem pL13_72 :
    Nodes.pack ((L.drop 72).take 8) 11946 36 1 3 vL13_80 = vL13_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_72 : Nodes.pack (L.drop 72) 11946 36 1 3 0 = vL13_72 :=
  Nodes.suffix (start := 72) (count := 8) qL13_80 pL13_72

private noncomputable def vL13_64 : Nat :=
  fastBlock! L 11946 36 1 3 64 8 vL13_72

private theorem pL13_64 :
    Nodes.pack ((L.drop 64).take 8) 11946 36 1 3 vL13_72 = vL13_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_64 : Nodes.pack (L.drop 64) 11946 36 1 3 0 = vL13_64 :=
  Nodes.suffix (start := 64) (count := 8) qL13_72 pL13_64

private noncomputable def vL13_56 : Nat :=
  fastBlock! L 11946 36 1 3 56 8 vL13_64

private theorem pL13_56 :
    Nodes.pack ((L.drop 56).take 8) 11946 36 1 3 vL13_64 = vL13_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_56 : Nodes.pack (L.drop 56) 11946 36 1 3 0 = vL13_56 :=
  Nodes.suffix (start := 56) (count := 8) qL13_64 pL13_56

private noncomputable def vL13_48 : Nat :=
  fastBlock! L 11946 36 1 3 48 8 vL13_56

private theorem pL13_48 :
    Nodes.pack ((L.drop 48).take 8) 11946 36 1 3 vL13_56 = vL13_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_48 : Nodes.pack (L.drop 48) 11946 36 1 3 0 = vL13_48 :=
  Nodes.suffix (start := 48) (count := 8) qL13_56 pL13_48

private noncomputable def vL13_40 : Nat :=
  fastBlock! L 11946 36 1 3 40 8 vL13_48

private theorem pL13_40 :
    Nodes.pack ((L.drop 40).take 8) 11946 36 1 3 vL13_48 = vL13_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_40 : Nodes.pack (L.drop 40) 11946 36 1 3 0 = vL13_40 :=
  Nodes.suffix (start := 40) (count := 8) qL13_48 pL13_40

private noncomputable def vL13_32 : Nat :=
  fastBlock! L 11946 36 1 3 32 8 vL13_40

private theorem pL13_32 :
    Nodes.pack ((L.drop 32).take 8) 11946 36 1 3 vL13_40 = vL13_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_32 : Nodes.pack (L.drop 32) 11946 36 1 3 0 = vL13_32 :=
  Nodes.suffix (start := 32) (count := 8) qL13_40 pL13_32

private noncomputable def vL13_24 : Nat :=
  fastBlock! L 11946 36 1 3 24 8 vL13_32

private theorem pL13_24 :
    Nodes.pack ((L.drop 24).take 8) 11946 36 1 3 vL13_32 = vL13_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_24 : Nodes.pack (L.drop 24) 11946 36 1 3 0 = vL13_24 :=
  Nodes.suffix (start := 24) (count := 8) qL13_32 pL13_24

private noncomputable def vL13_16 : Nat :=
  fastBlock! L 11946 36 1 3 16 8 vL13_24

private theorem pL13_16 :
    Nodes.pack ((L.drop 16).take 8) 11946 36 1 3 vL13_24 = vL13_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_16 : Nodes.pack (L.drop 16) 11946 36 1 3 0 = vL13_16 :=
  Nodes.suffix (start := 16) (count := 8) qL13_24 pL13_16

private noncomputable def vL13_8 : Nat :=
  fastBlock! L 11946 36 1 3 8 8 vL13_16

private theorem pL13_8 :
    Nodes.pack ((L.drop 8).take 8) 11946 36 1 3 vL13_16 = vL13_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_8 : Nodes.pack (L.drop 8) 11946 36 1 3 0 = vL13_8 :=
  Nodes.suffix (start := 8) (count := 8) qL13_16 pL13_8

private noncomputable def vL13_0 : Nat :=
  fastBlock! L 11946 36 1 3 0 8 vL13_8

private theorem pL13_0 :
    Nodes.pack (L.take 8) 11946 36 1 3 vL13_8 = vL13_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_0 : Nodes.pack L 11946 36 1 3 0 = vL13_0 :=
  Nodes.first (count := 8) qL13_8 pL13_0

private noncomputable def vR13_184 : Nat :=
  fastBlock! R 11946 36 1 3 184 5 0

private theorem qR13_184 : Nodes.pack (R.drop 184) 11946 36 1 3 0 = vR13_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR13_176 : Nat :=
  fastBlock! R 11946 36 1 3 176 8 vR13_184

private theorem pR13_176 :
    Nodes.pack ((R.drop 176).take 8) 11946 36 1 3 vR13_184 = vR13_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_176 : Nodes.pack (R.drop 176) 11946 36 1 3 0 = vR13_176 :=
  Nodes.suffix (start := 176) (count := 8) qR13_184 pR13_176

private noncomputable def vR13_168 : Nat :=
  fastBlock! R 11946 36 1 3 168 8 vR13_176

private theorem pR13_168 :
    Nodes.pack ((R.drop 168).take 8) 11946 36 1 3 vR13_176 = vR13_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_168 : Nodes.pack (R.drop 168) 11946 36 1 3 0 = vR13_168 :=
  Nodes.suffix (start := 168) (count := 8) qR13_176 pR13_168

private noncomputable def vR13_160 : Nat :=
  fastBlock! R 11946 36 1 3 160 8 vR13_168

private theorem pR13_160 :
    Nodes.pack ((R.drop 160).take 8) 11946 36 1 3 vR13_168 = vR13_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_160 : Nodes.pack (R.drop 160) 11946 36 1 3 0 = vR13_160 :=
  Nodes.suffix (start := 160) (count := 8) qR13_168 pR13_160

private noncomputable def vR13_152 : Nat :=
  fastBlock! R 11946 36 1 3 152 8 vR13_160

private theorem pR13_152 :
    Nodes.pack ((R.drop 152).take 8) 11946 36 1 3 vR13_160 = vR13_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_152 : Nodes.pack (R.drop 152) 11946 36 1 3 0 = vR13_152 :=
  Nodes.suffix (start := 152) (count := 8) qR13_160 pR13_152

private noncomputable def vR13_144 : Nat :=
  fastBlock! R 11946 36 1 3 144 8 vR13_152

private theorem pR13_144 :
    Nodes.pack ((R.drop 144).take 8) 11946 36 1 3 vR13_152 = vR13_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_144 : Nodes.pack (R.drop 144) 11946 36 1 3 0 = vR13_144 :=
  Nodes.suffix (start := 144) (count := 8) qR13_152 pR13_144

private noncomputable def vR13_136 : Nat :=
  fastBlock! R 11946 36 1 3 136 8 vR13_144

private theorem pR13_136 :
    Nodes.pack ((R.drop 136).take 8) 11946 36 1 3 vR13_144 = vR13_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_136 : Nodes.pack (R.drop 136) 11946 36 1 3 0 = vR13_136 :=
  Nodes.suffix (start := 136) (count := 8) qR13_144 pR13_136

private noncomputable def vR13_128 : Nat :=
  fastBlock! R 11946 36 1 3 128 8 vR13_136

private theorem pR13_128 :
    Nodes.pack ((R.drop 128).take 8) 11946 36 1 3 vR13_136 = vR13_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_128 : Nodes.pack (R.drop 128) 11946 36 1 3 0 = vR13_128 :=
  Nodes.suffix (start := 128) (count := 8) qR13_136 pR13_128

private noncomputable def vR13_120 : Nat :=
  fastBlock! R 11946 36 1 3 120 8 vR13_128

private theorem pR13_120 :
    Nodes.pack ((R.drop 120).take 8) 11946 36 1 3 vR13_128 = vR13_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_120 : Nodes.pack (R.drop 120) 11946 36 1 3 0 = vR13_120 :=
  Nodes.suffix (start := 120) (count := 8) qR13_128 pR13_120

private noncomputable def vR13_112 : Nat :=
  fastBlock! R 11946 36 1 3 112 8 vR13_120

private theorem pR13_112 :
    Nodes.pack ((R.drop 112).take 8) 11946 36 1 3 vR13_120 = vR13_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_112 : Nodes.pack (R.drop 112) 11946 36 1 3 0 = vR13_112 :=
  Nodes.suffix (start := 112) (count := 8) qR13_120 pR13_112

private noncomputable def vR13_104 : Nat :=
  fastBlock! R 11946 36 1 3 104 8 vR13_112

private theorem pR13_104 :
    Nodes.pack ((R.drop 104).take 8) 11946 36 1 3 vR13_112 = vR13_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_104 : Nodes.pack (R.drop 104) 11946 36 1 3 0 = vR13_104 :=
  Nodes.suffix (start := 104) (count := 8) qR13_112 pR13_104

private noncomputable def vR13_96 : Nat :=
  fastBlock! R 11946 36 1 3 96 8 vR13_104

private theorem pR13_96 :
    Nodes.pack ((R.drop 96).take 8) 11946 36 1 3 vR13_104 = vR13_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_96 : Nodes.pack (R.drop 96) 11946 36 1 3 0 = vR13_96 :=
  Nodes.suffix (start := 96) (count := 8) qR13_104 pR13_96

private noncomputable def vR13_88 : Nat :=
  fastBlock! R 11946 36 1 3 88 8 vR13_96

private theorem pR13_88 :
    Nodes.pack ((R.drop 88).take 8) 11946 36 1 3 vR13_96 = vR13_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_88 : Nodes.pack (R.drop 88) 11946 36 1 3 0 = vR13_88 :=
  Nodes.suffix (start := 88) (count := 8) qR13_96 pR13_88

private noncomputable def vR13_80 : Nat :=
  fastBlock! R 11946 36 1 3 80 8 vR13_88

private theorem pR13_80 :
    Nodes.pack ((R.drop 80).take 8) 11946 36 1 3 vR13_88 = vR13_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_80 : Nodes.pack (R.drop 80) 11946 36 1 3 0 = vR13_80 :=
  Nodes.suffix (start := 80) (count := 8) qR13_88 pR13_80

private noncomputable def vR13_72 : Nat :=
  fastBlock! R 11946 36 1 3 72 8 vR13_80

private theorem pR13_72 :
    Nodes.pack ((R.drop 72).take 8) 11946 36 1 3 vR13_80 = vR13_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_72 : Nodes.pack (R.drop 72) 11946 36 1 3 0 = vR13_72 :=
  Nodes.suffix (start := 72) (count := 8) qR13_80 pR13_72

private noncomputable def vR13_64 : Nat :=
  fastBlock! R 11946 36 1 3 64 8 vR13_72

private theorem pR13_64 :
    Nodes.pack ((R.drop 64).take 8) 11946 36 1 3 vR13_72 = vR13_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_64 : Nodes.pack (R.drop 64) 11946 36 1 3 0 = vR13_64 :=
  Nodes.suffix (start := 64) (count := 8) qR13_72 pR13_64

private noncomputable def vR13_56 : Nat :=
  fastBlock! R 11946 36 1 3 56 8 vR13_64

private theorem pR13_56 :
    Nodes.pack ((R.drop 56).take 8) 11946 36 1 3 vR13_64 = vR13_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_56 : Nodes.pack (R.drop 56) 11946 36 1 3 0 = vR13_56 :=
  Nodes.suffix (start := 56) (count := 8) qR13_64 pR13_56

private noncomputable def vR13_48 : Nat :=
  fastBlock! R 11946 36 1 3 48 8 vR13_56

private theorem pR13_48 :
    Nodes.pack ((R.drop 48).take 8) 11946 36 1 3 vR13_56 = vR13_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_48 : Nodes.pack (R.drop 48) 11946 36 1 3 0 = vR13_48 :=
  Nodes.suffix (start := 48) (count := 8) qR13_56 pR13_48

private noncomputable def vR13_40 : Nat :=
  fastBlock! R 11946 36 1 3 40 8 vR13_48

private theorem pR13_40 :
    Nodes.pack ((R.drop 40).take 8) 11946 36 1 3 vR13_48 = vR13_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_40 : Nodes.pack (R.drop 40) 11946 36 1 3 0 = vR13_40 :=
  Nodes.suffix (start := 40) (count := 8) qR13_48 pR13_40

private noncomputable def vR13_32 : Nat :=
  fastBlock! R 11946 36 1 3 32 8 vR13_40

private theorem pR13_32 :
    Nodes.pack ((R.drop 32).take 8) 11946 36 1 3 vR13_40 = vR13_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_32 : Nodes.pack (R.drop 32) 11946 36 1 3 0 = vR13_32 :=
  Nodes.suffix (start := 32) (count := 8) qR13_40 pR13_32

private noncomputable def vR13_24 : Nat :=
  fastBlock! R 11946 36 1 3 24 8 vR13_32

private theorem pR13_24 :
    Nodes.pack ((R.drop 24).take 8) 11946 36 1 3 vR13_32 = vR13_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_24 : Nodes.pack (R.drop 24) 11946 36 1 3 0 = vR13_24 :=
  Nodes.suffix (start := 24) (count := 8) qR13_32 pR13_24

private noncomputable def vR13_16 : Nat :=
  fastBlock! R 11946 36 1 3 16 8 vR13_24

private theorem pR13_16 :
    Nodes.pack ((R.drop 16).take 8) 11946 36 1 3 vR13_24 = vR13_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_16 : Nodes.pack (R.drop 16) 11946 36 1 3 0 = vR13_16 :=
  Nodes.suffix (start := 16) (count := 8) qR13_24 pR13_16

private noncomputable def vR13_8 : Nat :=
  fastBlock! R 11946 36 1 3 8 8 vR13_16

private theorem pR13_8 :
    Nodes.pack ((R.drop 8).take 8) 11946 36 1 3 vR13_16 = vR13_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_8 : Nodes.pack (R.drop 8) 11946 36 1 3 0 = vR13_8 :=
  Nodes.suffix (start := 8) (count := 8) qR13_16 pR13_8

private noncomputable def vR13_0 : Nat :=
  fastBlock! R 11946 36 1 3 0 8 vR13_8

private theorem pR13_0 :
    Nodes.pack (R.take 8) 11946 36 1 3 vR13_8 = vR13_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_0 : Nodes.pack R 11946 36 1 3 0 = vR13_0 :=
  Nodes.first (count := 8) qR13_8 pR13_0

theorem verifyA13 : Nodes.widePack L 11946 36 1 3 0 = Nodes.widePack R 11946 36 1 3 0 := by
  exact (Nodes.widePack_eq L 11946 36 1 3 0).trans
    (qL13_0.trans ((show vL13_0 = vR13_0 from rfl).trans
      (qR13_0.symm.trans (Nodes.widePack_eq R 11946 36 1 3 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
