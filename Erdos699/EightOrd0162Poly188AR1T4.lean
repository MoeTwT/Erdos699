module

public import Erdos699.EightOrd0162Poly188AData

/-!
# Taylor check at (1, 4) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL14_184 : Nat :=
  fastBlock! L 11946 41 1 4 184 5 0

private theorem qL14_184 : Nodes.pack (L.drop 184) 11946 41 1 4 0 = vL14_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL14_176 : Nat :=
  fastBlock! L 11946 41 1 4 176 8 vL14_184

private theorem pL14_176 :
    Nodes.pack ((L.drop 176).take 8) 11946 41 1 4 vL14_184 = vL14_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL14_176 : Nodes.pack (L.drop 176) 11946 41 1 4 0 = vL14_176 :=
  Nodes.suffix (start := 176) (count := 8) qL14_184 pL14_176

private noncomputable def vL14_168 : Nat :=
  fastBlock! L 11946 41 1 4 168 8 vL14_176

private theorem pL14_168 :
    Nodes.pack ((L.drop 168).take 8) 11946 41 1 4 vL14_176 = vL14_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL14_168 : Nodes.pack (L.drop 168) 11946 41 1 4 0 = vL14_168 :=
  Nodes.suffix (start := 168) (count := 8) qL14_176 pL14_168

private noncomputable def vL14_160 : Nat :=
  fastBlock! L 11946 41 1 4 160 8 vL14_168

private theorem pL14_160 :
    Nodes.pack ((L.drop 160).take 8) 11946 41 1 4 vL14_168 = vL14_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL14_160 : Nodes.pack (L.drop 160) 11946 41 1 4 0 = vL14_160 :=
  Nodes.suffix (start := 160) (count := 8) qL14_168 pL14_160

private noncomputable def vL14_152 : Nat :=
  fastBlock! L 11946 41 1 4 152 8 vL14_160

private theorem pL14_152 :
    Nodes.pack ((L.drop 152).take 8) 11946 41 1 4 vL14_160 = vL14_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL14_152 : Nodes.pack (L.drop 152) 11946 41 1 4 0 = vL14_152 :=
  Nodes.suffix (start := 152) (count := 8) qL14_160 pL14_152

private noncomputable def vL14_144 : Nat :=
  fastBlock! L 11946 41 1 4 144 8 vL14_152

private theorem pL14_144 :
    Nodes.pack ((L.drop 144).take 8) 11946 41 1 4 vL14_152 = vL14_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL14_144 : Nodes.pack (L.drop 144) 11946 41 1 4 0 = vL14_144 :=
  Nodes.suffix (start := 144) (count := 8) qL14_152 pL14_144

private noncomputable def vL14_136 : Nat :=
  fastBlock! L 11946 41 1 4 136 8 vL14_144

private theorem pL14_136 :
    Nodes.pack ((L.drop 136).take 8) 11946 41 1 4 vL14_144 = vL14_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL14_136 : Nodes.pack (L.drop 136) 11946 41 1 4 0 = vL14_136 :=
  Nodes.suffix (start := 136) (count := 8) qL14_144 pL14_136

private noncomputable def vL14_128 : Nat :=
  fastBlock! L 11946 41 1 4 128 8 vL14_136

private theorem pL14_128 :
    Nodes.pack ((L.drop 128).take 8) 11946 41 1 4 vL14_136 = vL14_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL14_128 : Nodes.pack (L.drop 128) 11946 41 1 4 0 = vL14_128 :=
  Nodes.suffix (start := 128) (count := 8) qL14_136 pL14_128

private noncomputable def vL14_120 : Nat :=
  fastBlock! L 11946 41 1 4 120 8 vL14_128

private theorem pL14_120 :
    Nodes.pack ((L.drop 120).take 8) 11946 41 1 4 vL14_128 = vL14_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL14_120 : Nodes.pack (L.drop 120) 11946 41 1 4 0 = vL14_120 :=
  Nodes.suffix (start := 120) (count := 8) qL14_128 pL14_120

private noncomputable def vL14_112 : Nat :=
  fastBlock! L 11946 41 1 4 112 8 vL14_120

private theorem pL14_112 :
    Nodes.pack ((L.drop 112).take 8) 11946 41 1 4 vL14_120 = vL14_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL14_112 : Nodes.pack (L.drop 112) 11946 41 1 4 0 = vL14_112 :=
  Nodes.suffix (start := 112) (count := 8) qL14_120 pL14_112

private noncomputable def vL14_104 : Nat :=
  fastBlock! L 11946 41 1 4 104 8 vL14_112

private theorem pL14_104 :
    Nodes.pack ((L.drop 104).take 8) 11946 41 1 4 vL14_112 = vL14_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL14_104 : Nodes.pack (L.drop 104) 11946 41 1 4 0 = vL14_104 :=
  Nodes.suffix (start := 104) (count := 8) qL14_112 pL14_104

private noncomputable def vL14_96 : Nat :=
  fastBlock! L 11946 41 1 4 96 8 vL14_104

private theorem pL14_96 :
    Nodes.pack ((L.drop 96).take 8) 11946 41 1 4 vL14_104 = vL14_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL14_96 : Nodes.pack (L.drop 96) 11946 41 1 4 0 = vL14_96 :=
  Nodes.suffix (start := 96) (count := 8) qL14_104 pL14_96

private noncomputable def vL14_88 : Nat :=
  fastBlock! L 11946 41 1 4 88 8 vL14_96

private theorem pL14_88 :
    Nodes.pack ((L.drop 88).take 8) 11946 41 1 4 vL14_96 = vL14_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL14_88 : Nodes.pack (L.drop 88) 11946 41 1 4 0 = vL14_88 :=
  Nodes.suffix (start := 88) (count := 8) qL14_96 pL14_88

private noncomputable def vL14_80 : Nat :=
  fastBlock! L 11946 41 1 4 80 8 vL14_88

private theorem pL14_80 :
    Nodes.pack ((L.drop 80).take 8) 11946 41 1 4 vL14_88 = vL14_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL14_80 : Nodes.pack (L.drop 80) 11946 41 1 4 0 = vL14_80 :=
  Nodes.suffix (start := 80) (count := 8) qL14_88 pL14_80

private noncomputable def vL14_72 : Nat :=
  fastBlock! L 11946 41 1 4 72 8 vL14_80

private theorem pL14_72 :
    Nodes.pack ((L.drop 72).take 8) 11946 41 1 4 vL14_80 = vL14_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL14_72 : Nodes.pack (L.drop 72) 11946 41 1 4 0 = vL14_72 :=
  Nodes.suffix (start := 72) (count := 8) qL14_80 pL14_72

private noncomputable def vL14_64 : Nat :=
  fastBlock! L 11946 41 1 4 64 8 vL14_72

private theorem pL14_64 :
    Nodes.pack ((L.drop 64).take 8) 11946 41 1 4 vL14_72 = vL14_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL14_64 : Nodes.pack (L.drop 64) 11946 41 1 4 0 = vL14_64 :=
  Nodes.suffix (start := 64) (count := 8) qL14_72 pL14_64

private noncomputable def vL14_56 : Nat :=
  fastBlock! L 11946 41 1 4 56 8 vL14_64

private theorem pL14_56 :
    Nodes.pack ((L.drop 56).take 8) 11946 41 1 4 vL14_64 = vL14_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL14_56 : Nodes.pack (L.drop 56) 11946 41 1 4 0 = vL14_56 :=
  Nodes.suffix (start := 56) (count := 8) qL14_64 pL14_56

private noncomputable def vL14_48 : Nat :=
  fastBlock! L 11946 41 1 4 48 8 vL14_56

private theorem pL14_48 :
    Nodes.pack ((L.drop 48).take 8) 11946 41 1 4 vL14_56 = vL14_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL14_48 : Nodes.pack (L.drop 48) 11946 41 1 4 0 = vL14_48 :=
  Nodes.suffix (start := 48) (count := 8) qL14_56 pL14_48

private noncomputable def vL14_40 : Nat :=
  fastBlock! L 11946 41 1 4 40 8 vL14_48

private theorem pL14_40 :
    Nodes.pack ((L.drop 40).take 8) 11946 41 1 4 vL14_48 = vL14_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL14_40 : Nodes.pack (L.drop 40) 11946 41 1 4 0 = vL14_40 :=
  Nodes.suffix (start := 40) (count := 8) qL14_48 pL14_40

private noncomputable def vL14_32 : Nat :=
  fastBlock! L 11946 41 1 4 32 8 vL14_40

private theorem pL14_32 :
    Nodes.pack ((L.drop 32).take 8) 11946 41 1 4 vL14_40 = vL14_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL14_32 : Nodes.pack (L.drop 32) 11946 41 1 4 0 = vL14_32 :=
  Nodes.suffix (start := 32) (count := 8) qL14_40 pL14_32

private noncomputable def vL14_24 : Nat :=
  fastBlock! L 11946 41 1 4 24 8 vL14_32

private theorem pL14_24 :
    Nodes.pack ((L.drop 24).take 8) 11946 41 1 4 vL14_32 = vL14_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL14_24 : Nodes.pack (L.drop 24) 11946 41 1 4 0 = vL14_24 :=
  Nodes.suffix (start := 24) (count := 8) qL14_32 pL14_24

private noncomputable def vL14_16 : Nat :=
  fastBlock! L 11946 41 1 4 16 8 vL14_24

private theorem pL14_16 :
    Nodes.pack ((L.drop 16).take 8) 11946 41 1 4 vL14_24 = vL14_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL14_16 : Nodes.pack (L.drop 16) 11946 41 1 4 0 = vL14_16 :=
  Nodes.suffix (start := 16) (count := 8) qL14_24 pL14_16

private noncomputable def vL14_8 : Nat :=
  fastBlock! L 11946 41 1 4 8 8 vL14_16

private theorem pL14_8 :
    Nodes.pack ((L.drop 8).take 8) 11946 41 1 4 vL14_16 = vL14_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL14_8 : Nodes.pack (L.drop 8) 11946 41 1 4 0 = vL14_8 :=
  Nodes.suffix (start := 8) (count := 8) qL14_16 pL14_8

private noncomputable def vL14_0 : Nat :=
  fastBlock! L 11946 41 1 4 0 8 vL14_8

private theorem pL14_0 :
    Nodes.pack (L.take 8) 11946 41 1 4 vL14_8 = vL14_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL14_0 : Nodes.pack L 11946 41 1 4 0 = vL14_0 :=
  Nodes.first (count := 8) qL14_8 pL14_0

private noncomputable def vR14_184 : Nat :=
  fastBlock! R 11946 41 1 4 184 5 0

private theorem qR14_184 : Nodes.pack (R.drop 184) 11946 41 1 4 0 = vR14_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR14_176 : Nat :=
  fastBlock! R 11946 41 1 4 176 8 vR14_184

private theorem pR14_176 :
    Nodes.pack ((R.drop 176).take 8) 11946 41 1 4 vR14_184 = vR14_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR14_176 : Nodes.pack (R.drop 176) 11946 41 1 4 0 = vR14_176 :=
  Nodes.suffix (start := 176) (count := 8) qR14_184 pR14_176

private noncomputable def vR14_168 : Nat :=
  fastBlock! R 11946 41 1 4 168 8 vR14_176

private theorem pR14_168 :
    Nodes.pack ((R.drop 168).take 8) 11946 41 1 4 vR14_176 = vR14_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR14_168 : Nodes.pack (R.drop 168) 11946 41 1 4 0 = vR14_168 :=
  Nodes.suffix (start := 168) (count := 8) qR14_176 pR14_168

private noncomputable def vR14_160 : Nat :=
  fastBlock! R 11946 41 1 4 160 8 vR14_168

private theorem pR14_160 :
    Nodes.pack ((R.drop 160).take 8) 11946 41 1 4 vR14_168 = vR14_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR14_160 : Nodes.pack (R.drop 160) 11946 41 1 4 0 = vR14_160 :=
  Nodes.suffix (start := 160) (count := 8) qR14_168 pR14_160

private noncomputable def vR14_152 : Nat :=
  fastBlock! R 11946 41 1 4 152 8 vR14_160

private theorem pR14_152 :
    Nodes.pack ((R.drop 152).take 8) 11946 41 1 4 vR14_160 = vR14_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR14_152 : Nodes.pack (R.drop 152) 11946 41 1 4 0 = vR14_152 :=
  Nodes.suffix (start := 152) (count := 8) qR14_160 pR14_152

private noncomputable def vR14_144 : Nat :=
  fastBlock! R 11946 41 1 4 144 8 vR14_152

private theorem pR14_144 :
    Nodes.pack ((R.drop 144).take 8) 11946 41 1 4 vR14_152 = vR14_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR14_144 : Nodes.pack (R.drop 144) 11946 41 1 4 0 = vR14_144 :=
  Nodes.suffix (start := 144) (count := 8) qR14_152 pR14_144

private noncomputable def vR14_136 : Nat :=
  fastBlock! R 11946 41 1 4 136 8 vR14_144

private theorem pR14_136 :
    Nodes.pack ((R.drop 136).take 8) 11946 41 1 4 vR14_144 = vR14_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR14_136 : Nodes.pack (R.drop 136) 11946 41 1 4 0 = vR14_136 :=
  Nodes.suffix (start := 136) (count := 8) qR14_144 pR14_136

private noncomputable def vR14_128 : Nat :=
  fastBlock! R 11946 41 1 4 128 8 vR14_136

private theorem pR14_128 :
    Nodes.pack ((R.drop 128).take 8) 11946 41 1 4 vR14_136 = vR14_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR14_128 : Nodes.pack (R.drop 128) 11946 41 1 4 0 = vR14_128 :=
  Nodes.suffix (start := 128) (count := 8) qR14_136 pR14_128

private noncomputable def vR14_120 : Nat :=
  fastBlock! R 11946 41 1 4 120 8 vR14_128

private theorem pR14_120 :
    Nodes.pack ((R.drop 120).take 8) 11946 41 1 4 vR14_128 = vR14_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR14_120 : Nodes.pack (R.drop 120) 11946 41 1 4 0 = vR14_120 :=
  Nodes.suffix (start := 120) (count := 8) qR14_128 pR14_120

private noncomputable def vR14_112 : Nat :=
  fastBlock! R 11946 41 1 4 112 8 vR14_120

private theorem pR14_112 :
    Nodes.pack ((R.drop 112).take 8) 11946 41 1 4 vR14_120 = vR14_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR14_112 : Nodes.pack (R.drop 112) 11946 41 1 4 0 = vR14_112 :=
  Nodes.suffix (start := 112) (count := 8) qR14_120 pR14_112

private noncomputable def vR14_104 : Nat :=
  fastBlock! R 11946 41 1 4 104 8 vR14_112

private theorem pR14_104 :
    Nodes.pack ((R.drop 104).take 8) 11946 41 1 4 vR14_112 = vR14_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR14_104 : Nodes.pack (R.drop 104) 11946 41 1 4 0 = vR14_104 :=
  Nodes.suffix (start := 104) (count := 8) qR14_112 pR14_104

private noncomputable def vR14_96 : Nat :=
  fastBlock! R 11946 41 1 4 96 8 vR14_104

private theorem pR14_96 :
    Nodes.pack ((R.drop 96).take 8) 11946 41 1 4 vR14_104 = vR14_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR14_96 : Nodes.pack (R.drop 96) 11946 41 1 4 0 = vR14_96 :=
  Nodes.suffix (start := 96) (count := 8) qR14_104 pR14_96

private noncomputable def vR14_88 : Nat :=
  fastBlock! R 11946 41 1 4 88 8 vR14_96

private theorem pR14_88 :
    Nodes.pack ((R.drop 88).take 8) 11946 41 1 4 vR14_96 = vR14_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR14_88 : Nodes.pack (R.drop 88) 11946 41 1 4 0 = vR14_88 :=
  Nodes.suffix (start := 88) (count := 8) qR14_96 pR14_88

private noncomputable def vR14_80 : Nat :=
  fastBlock! R 11946 41 1 4 80 8 vR14_88

private theorem pR14_80 :
    Nodes.pack ((R.drop 80).take 8) 11946 41 1 4 vR14_88 = vR14_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR14_80 : Nodes.pack (R.drop 80) 11946 41 1 4 0 = vR14_80 :=
  Nodes.suffix (start := 80) (count := 8) qR14_88 pR14_80

private noncomputable def vR14_72 : Nat :=
  fastBlock! R 11946 41 1 4 72 8 vR14_80

private theorem pR14_72 :
    Nodes.pack ((R.drop 72).take 8) 11946 41 1 4 vR14_80 = vR14_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR14_72 : Nodes.pack (R.drop 72) 11946 41 1 4 0 = vR14_72 :=
  Nodes.suffix (start := 72) (count := 8) qR14_80 pR14_72

private noncomputable def vR14_64 : Nat :=
  fastBlock! R 11946 41 1 4 64 8 vR14_72

private theorem pR14_64 :
    Nodes.pack ((R.drop 64).take 8) 11946 41 1 4 vR14_72 = vR14_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR14_64 : Nodes.pack (R.drop 64) 11946 41 1 4 0 = vR14_64 :=
  Nodes.suffix (start := 64) (count := 8) qR14_72 pR14_64

private noncomputable def vR14_56 : Nat :=
  fastBlock! R 11946 41 1 4 56 8 vR14_64

private theorem pR14_56 :
    Nodes.pack ((R.drop 56).take 8) 11946 41 1 4 vR14_64 = vR14_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR14_56 : Nodes.pack (R.drop 56) 11946 41 1 4 0 = vR14_56 :=
  Nodes.suffix (start := 56) (count := 8) qR14_64 pR14_56

private noncomputable def vR14_48 : Nat :=
  fastBlock! R 11946 41 1 4 48 8 vR14_56

private theorem pR14_48 :
    Nodes.pack ((R.drop 48).take 8) 11946 41 1 4 vR14_56 = vR14_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR14_48 : Nodes.pack (R.drop 48) 11946 41 1 4 0 = vR14_48 :=
  Nodes.suffix (start := 48) (count := 8) qR14_56 pR14_48

private noncomputable def vR14_40 : Nat :=
  fastBlock! R 11946 41 1 4 40 8 vR14_48

private theorem pR14_40 :
    Nodes.pack ((R.drop 40).take 8) 11946 41 1 4 vR14_48 = vR14_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR14_40 : Nodes.pack (R.drop 40) 11946 41 1 4 0 = vR14_40 :=
  Nodes.suffix (start := 40) (count := 8) qR14_48 pR14_40

private noncomputable def vR14_32 : Nat :=
  fastBlock! R 11946 41 1 4 32 8 vR14_40

private theorem pR14_32 :
    Nodes.pack ((R.drop 32).take 8) 11946 41 1 4 vR14_40 = vR14_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR14_32 : Nodes.pack (R.drop 32) 11946 41 1 4 0 = vR14_32 :=
  Nodes.suffix (start := 32) (count := 8) qR14_40 pR14_32

private noncomputable def vR14_24 : Nat :=
  fastBlock! R 11946 41 1 4 24 8 vR14_32

private theorem pR14_24 :
    Nodes.pack ((R.drop 24).take 8) 11946 41 1 4 vR14_32 = vR14_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR14_24 : Nodes.pack (R.drop 24) 11946 41 1 4 0 = vR14_24 :=
  Nodes.suffix (start := 24) (count := 8) qR14_32 pR14_24

private noncomputable def vR14_16 : Nat :=
  fastBlock! R 11946 41 1 4 16 8 vR14_24

private theorem pR14_16 :
    Nodes.pack ((R.drop 16).take 8) 11946 41 1 4 vR14_24 = vR14_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR14_16 : Nodes.pack (R.drop 16) 11946 41 1 4 0 = vR14_16 :=
  Nodes.suffix (start := 16) (count := 8) qR14_24 pR14_16

private noncomputable def vR14_8 : Nat :=
  fastBlock! R 11946 41 1 4 8 8 vR14_16

private theorem pR14_8 :
    Nodes.pack ((R.drop 8).take 8) 11946 41 1 4 vR14_16 = vR14_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR14_8 : Nodes.pack (R.drop 8) 11946 41 1 4 0 = vR14_8 :=
  Nodes.suffix (start := 8) (count := 8) qR14_16 pR14_8

private noncomputable def vR14_0 : Nat :=
  fastBlock! R 11946 41 1 4 0 8 vR14_8

private theorem pR14_0 :
    Nodes.pack (R.take 8) 11946 41 1 4 vR14_8 = vR14_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR14_0 : Nodes.pack R 11946 41 1 4 0 = vR14_0 :=
  Nodes.first (count := 8) qR14_8 pR14_0

theorem verifyA14 : Nodes.widePack L 11946 41 1 4 0 = Nodes.widePack R 11946 41 1 4 0 := by
  exact (Nodes.widePack_eq L 11946 41 1 4 0).trans
    (qL14_0.trans ((show vL14_0 = vR14_0 from rfl).trans
      (qR14_0.symm.trans (Nodes.widePack_eq R 11946 41 1 4 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
