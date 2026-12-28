module

public import Erdos699.EightOrd0162Poly188AData

/-!
# Taylor check at (0, 4) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL04_184 : Nat :=
  fastBlock! L 11946 40 0 4 184 5 0

private theorem qL04_184 : Nodes.pack (L.drop 184) 11946 40 0 4 0 = vL04_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL04_176 : Nat :=
  fastBlock! L 11946 40 0 4 176 8 vL04_184

private theorem pL04_176 :
    Nodes.pack ((L.drop 176).take 8) 11946 40 0 4 vL04_184 = vL04_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_176 : Nodes.pack (L.drop 176) 11946 40 0 4 0 = vL04_176 :=
  Nodes.suffix (start := 176) (count := 8) qL04_184 pL04_176

private noncomputable def vL04_168 : Nat :=
  fastBlock! L 11946 40 0 4 168 8 vL04_176

private theorem pL04_168 :
    Nodes.pack ((L.drop 168).take 8) 11946 40 0 4 vL04_176 = vL04_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_168 : Nodes.pack (L.drop 168) 11946 40 0 4 0 = vL04_168 :=
  Nodes.suffix (start := 168) (count := 8) qL04_176 pL04_168

private noncomputable def vL04_160 : Nat :=
  fastBlock! L 11946 40 0 4 160 8 vL04_168

private theorem pL04_160 :
    Nodes.pack ((L.drop 160).take 8) 11946 40 0 4 vL04_168 = vL04_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_160 : Nodes.pack (L.drop 160) 11946 40 0 4 0 = vL04_160 :=
  Nodes.suffix (start := 160) (count := 8) qL04_168 pL04_160

private noncomputable def vL04_152 : Nat :=
  fastBlock! L 11946 40 0 4 152 8 vL04_160

private theorem pL04_152 :
    Nodes.pack ((L.drop 152).take 8) 11946 40 0 4 vL04_160 = vL04_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_152 : Nodes.pack (L.drop 152) 11946 40 0 4 0 = vL04_152 :=
  Nodes.suffix (start := 152) (count := 8) qL04_160 pL04_152

private noncomputable def vL04_144 : Nat :=
  fastBlock! L 11946 40 0 4 144 8 vL04_152

private theorem pL04_144 :
    Nodes.pack ((L.drop 144).take 8) 11946 40 0 4 vL04_152 = vL04_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_144 : Nodes.pack (L.drop 144) 11946 40 0 4 0 = vL04_144 :=
  Nodes.suffix (start := 144) (count := 8) qL04_152 pL04_144

private noncomputable def vL04_136 : Nat :=
  fastBlock! L 11946 40 0 4 136 8 vL04_144

private theorem pL04_136 :
    Nodes.pack ((L.drop 136).take 8) 11946 40 0 4 vL04_144 = vL04_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_136 : Nodes.pack (L.drop 136) 11946 40 0 4 0 = vL04_136 :=
  Nodes.suffix (start := 136) (count := 8) qL04_144 pL04_136

private noncomputable def vL04_128 : Nat :=
  fastBlock! L 11946 40 0 4 128 8 vL04_136

private theorem pL04_128 :
    Nodes.pack ((L.drop 128).take 8) 11946 40 0 4 vL04_136 = vL04_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_128 : Nodes.pack (L.drop 128) 11946 40 0 4 0 = vL04_128 :=
  Nodes.suffix (start := 128) (count := 8) qL04_136 pL04_128

private noncomputable def vL04_120 : Nat :=
  fastBlock! L 11946 40 0 4 120 8 vL04_128

private theorem pL04_120 :
    Nodes.pack ((L.drop 120).take 8) 11946 40 0 4 vL04_128 = vL04_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_120 : Nodes.pack (L.drop 120) 11946 40 0 4 0 = vL04_120 :=
  Nodes.suffix (start := 120) (count := 8) qL04_128 pL04_120

private noncomputable def vL04_112 : Nat :=
  fastBlock! L 11946 40 0 4 112 8 vL04_120

private theorem pL04_112 :
    Nodes.pack ((L.drop 112).take 8) 11946 40 0 4 vL04_120 = vL04_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_112 : Nodes.pack (L.drop 112) 11946 40 0 4 0 = vL04_112 :=
  Nodes.suffix (start := 112) (count := 8) qL04_120 pL04_112

private noncomputable def vL04_104 : Nat :=
  fastBlock! L 11946 40 0 4 104 8 vL04_112

private theorem pL04_104 :
    Nodes.pack ((L.drop 104).take 8) 11946 40 0 4 vL04_112 = vL04_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_104 : Nodes.pack (L.drop 104) 11946 40 0 4 0 = vL04_104 :=
  Nodes.suffix (start := 104) (count := 8) qL04_112 pL04_104

private noncomputable def vL04_96 : Nat :=
  fastBlock! L 11946 40 0 4 96 8 vL04_104

private theorem pL04_96 :
    Nodes.pack ((L.drop 96).take 8) 11946 40 0 4 vL04_104 = vL04_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_96 : Nodes.pack (L.drop 96) 11946 40 0 4 0 = vL04_96 :=
  Nodes.suffix (start := 96) (count := 8) qL04_104 pL04_96

private noncomputable def vL04_88 : Nat :=
  fastBlock! L 11946 40 0 4 88 8 vL04_96

private theorem pL04_88 :
    Nodes.pack ((L.drop 88).take 8) 11946 40 0 4 vL04_96 = vL04_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_88 : Nodes.pack (L.drop 88) 11946 40 0 4 0 = vL04_88 :=
  Nodes.suffix (start := 88) (count := 8) qL04_96 pL04_88

private noncomputable def vL04_80 : Nat :=
  fastBlock! L 11946 40 0 4 80 8 vL04_88

private theorem pL04_80 :
    Nodes.pack ((L.drop 80).take 8) 11946 40 0 4 vL04_88 = vL04_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_80 : Nodes.pack (L.drop 80) 11946 40 0 4 0 = vL04_80 :=
  Nodes.suffix (start := 80) (count := 8) qL04_88 pL04_80

private noncomputable def vL04_72 : Nat :=
  fastBlock! L 11946 40 0 4 72 8 vL04_80

private theorem pL04_72 :
    Nodes.pack ((L.drop 72).take 8) 11946 40 0 4 vL04_80 = vL04_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_72 : Nodes.pack (L.drop 72) 11946 40 0 4 0 = vL04_72 :=
  Nodes.suffix (start := 72) (count := 8) qL04_80 pL04_72

private noncomputable def vL04_64 : Nat :=
  fastBlock! L 11946 40 0 4 64 8 vL04_72

private theorem pL04_64 :
    Nodes.pack ((L.drop 64).take 8) 11946 40 0 4 vL04_72 = vL04_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_64 : Nodes.pack (L.drop 64) 11946 40 0 4 0 = vL04_64 :=
  Nodes.suffix (start := 64) (count := 8) qL04_72 pL04_64

private noncomputable def vL04_56 : Nat :=
  fastBlock! L 11946 40 0 4 56 8 vL04_64

private theorem pL04_56 :
    Nodes.pack ((L.drop 56).take 8) 11946 40 0 4 vL04_64 = vL04_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_56 : Nodes.pack (L.drop 56) 11946 40 0 4 0 = vL04_56 :=
  Nodes.suffix (start := 56) (count := 8) qL04_64 pL04_56

private noncomputable def vL04_48 : Nat :=
  fastBlock! L 11946 40 0 4 48 8 vL04_56

private theorem pL04_48 :
    Nodes.pack ((L.drop 48).take 8) 11946 40 0 4 vL04_56 = vL04_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_48 : Nodes.pack (L.drop 48) 11946 40 0 4 0 = vL04_48 :=
  Nodes.suffix (start := 48) (count := 8) qL04_56 pL04_48

private noncomputable def vL04_40 : Nat :=
  fastBlock! L 11946 40 0 4 40 8 vL04_48

private theorem pL04_40 :
    Nodes.pack ((L.drop 40).take 8) 11946 40 0 4 vL04_48 = vL04_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_40 : Nodes.pack (L.drop 40) 11946 40 0 4 0 = vL04_40 :=
  Nodes.suffix (start := 40) (count := 8) qL04_48 pL04_40

private noncomputable def vL04_32 : Nat :=
  fastBlock! L 11946 40 0 4 32 8 vL04_40

private theorem pL04_32 :
    Nodes.pack ((L.drop 32).take 8) 11946 40 0 4 vL04_40 = vL04_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_32 : Nodes.pack (L.drop 32) 11946 40 0 4 0 = vL04_32 :=
  Nodes.suffix (start := 32) (count := 8) qL04_40 pL04_32

private noncomputable def vL04_24 : Nat :=
  fastBlock! L 11946 40 0 4 24 8 vL04_32

private theorem pL04_24 :
    Nodes.pack ((L.drop 24).take 8) 11946 40 0 4 vL04_32 = vL04_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_24 : Nodes.pack (L.drop 24) 11946 40 0 4 0 = vL04_24 :=
  Nodes.suffix (start := 24) (count := 8) qL04_32 pL04_24

private noncomputable def vL04_16 : Nat :=
  fastBlock! L 11946 40 0 4 16 8 vL04_24

private theorem pL04_16 :
    Nodes.pack ((L.drop 16).take 8) 11946 40 0 4 vL04_24 = vL04_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_16 : Nodes.pack (L.drop 16) 11946 40 0 4 0 = vL04_16 :=
  Nodes.suffix (start := 16) (count := 8) qL04_24 pL04_16

private noncomputable def vL04_8 : Nat :=
  fastBlock! L 11946 40 0 4 8 8 vL04_16

private theorem pL04_8 :
    Nodes.pack ((L.drop 8).take 8) 11946 40 0 4 vL04_16 = vL04_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_8 : Nodes.pack (L.drop 8) 11946 40 0 4 0 = vL04_8 :=
  Nodes.suffix (start := 8) (count := 8) qL04_16 pL04_8

private noncomputable def vL04_0 : Nat :=
  fastBlock! L 11946 40 0 4 0 8 vL04_8

private theorem pL04_0 :
    Nodes.pack (L.take 8) 11946 40 0 4 vL04_8 = vL04_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_0 : Nodes.pack L 11946 40 0 4 0 = vL04_0 :=
  Nodes.first (count := 8) qL04_8 pL04_0

private noncomputable def vR04_184 : Nat :=
  fastBlock! R 11946 40 0 4 184 5 0

private theorem qR04_184 : Nodes.pack (R.drop 184) 11946 40 0 4 0 = vR04_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR04_176 : Nat :=
  fastBlock! R 11946 40 0 4 176 8 vR04_184

private theorem pR04_176 :
    Nodes.pack ((R.drop 176).take 8) 11946 40 0 4 vR04_184 = vR04_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_176 : Nodes.pack (R.drop 176) 11946 40 0 4 0 = vR04_176 :=
  Nodes.suffix (start := 176) (count := 8) qR04_184 pR04_176

private noncomputable def vR04_168 : Nat :=
  fastBlock! R 11946 40 0 4 168 8 vR04_176

private theorem pR04_168 :
    Nodes.pack ((R.drop 168).take 8) 11946 40 0 4 vR04_176 = vR04_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_168 : Nodes.pack (R.drop 168) 11946 40 0 4 0 = vR04_168 :=
  Nodes.suffix (start := 168) (count := 8) qR04_176 pR04_168

private noncomputable def vR04_160 : Nat :=
  fastBlock! R 11946 40 0 4 160 8 vR04_168

private theorem pR04_160 :
    Nodes.pack ((R.drop 160).take 8) 11946 40 0 4 vR04_168 = vR04_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_160 : Nodes.pack (R.drop 160) 11946 40 0 4 0 = vR04_160 :=
  Nodes.suffix (start := 160) (count := 8) qR04_168 pR04_160

private noncomputable def vR04_152 : Nat :=
  fastBlock! R 11946 40 0 4 152 8 vR04_160

private theorem pR04_152 :
    Nodes.pack ((R.drop 152).take 8) 11946 40 0 4 vR04_160 = vR04_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_152 : Nodes.pack (R.drop 152) 11946 40 0 4 0 = vR04_152 :=
  Nodes.suffix (start := 152) (count := 8) qR04_160 pR04_152

private noncomputable def vR04_144 : Nat :=
  fastBlock! R 11946 40 0 4 144 8 vR04_152

private theorem pR04_144 :
    Nodes.pack ((R.drop 144).take 8) 11946 40 0 4 vR04_152 = vR04_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_144 : Nodes.pack (R.drop 144) 11946 40 0 4 0 = vR04_144 :=
  Nodes.suffix (start := 144) (count := 8) qR04_152 pR04_144

private noncomputable def vR04_136 : Nat :=
  fastBlock! R 11946 40 0 4 136 8 vR04_144

private theorem pR04_136 :
    Nodes.pack ((R.drop 136).take 8) 11946 40 0 4 vR04_144 = vR04_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_136 : Nodes.pack (R.drop 136) 11946 40 0 4 0 = vR04_136 :=
  Nodes.suffix (start := 136) (count := 8) qR04_144 pR04_136

private noncomputable def vR04_128 : Nat :=
  fastBlock! R 11946 40 0 4 128 8 vR04_136

private theorem pR04_128 :
    Nodes.pack ((R.drop 128).take 8) 11946 40 0 4 vR04_136 = vR04_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_128 : Nodes.pack (R.drop 128) 11946 40 0 4 0 = vR04_128 :=
  Nodes.suffix (start := 128) (count := 8) qR04_136 pR04_128

private noncomputable def vR04_120 : Nat :=
  fastBlock! R 11946 40 0 4 120 8 vR04_128

private theorem pR04_120 :
    Nodes.pack ((R.drop 120).take 8) 11946 40 0 4 vR04_128 = vR04_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_120 : Nodes.pack (R.drop 120) 11946 40 0 4 0 = vR04_120 :=
  Nodes.suffix (start := 120) (count := 8) qR04_128 pR04_120

private noncomputable def vR04_112 : Nat :=
  fastBlock! R 11946 40 0 4 112 8 vR04_120

private theorem pR04_112 :
    Nodes.pack ((R.drop 112).take 8) 11946 40 0 4 vR04_120 = vR04_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_112 : Nodes.pack (R.drop 112) 11946 40 0 4 0 = vR04_112 :=
  Nodes.suffix (start := 112) (count := 8) qR04_120 pR04_112

private noncomputable def vR04_104 : Nat :=
  fastBlock! R 11946 40 0 4 104 8 vR04_112

private theorem pR04_104 :
    Nodes.pack ((R.drop 104).take 8) 11946 40 0 4 vR04_112 = vR04_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_104 : Nodes.pack (R.drop 104) 11946 40 0 4 0 = vR04_104 :=
  Nodes.suffix (start := 104) (count := 8) qR04_112 pR04_104

private noncomputable def vR04_96 : Nat :=
  fastBlock! R 11946 40 0 4 96 8 vR04_104

private theorem pR04_96 :
    Nodes.pack ((R.drop 96).take 8) 11946 40 0 4 vR04_104 = vR04_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_96 : Nodes.pack (R.drop 96) 11946 40 0 4 0 = vR04_96 :=
  Nodes.suffix (start := 96) (count := 8) qR04_104 pR04_96

private noncomputable def vR04_88 : Nat :=
  fastBlock! R 11946 40 0 4 88 8 vR04_96

private theorem pR04_88 :
    Nodes.pack ((R.drop 88).take 8) 11946 40 0 4 vR04_96 = vR04_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_88 : Nodes.pack (R.drop 88) 11946 40 0 4 0 = vR04_88 :=
  Nodes.suffix (start := 88) (count := 8) qR04_96 pR04_88

private noncomputable def vR04_80 : Nat :=
  fastBlock! R 11946 40 0 4 80 8 vR04_88

private theorem pR04_80 :
    Nodes.pack ((R.drop 80).take 8) 11946 40 0 4 vR04_88 = vR04_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_80 : Nodes.pack (R.drop 80) 11946 40 0 4 0 = vR04_80 :=
  Nodes.suffix (start := 80) (count := 8) qR04_88 pR04_80

private noncomputable def vR04_72 : Nat :=
  fastBlock! R 11946 40 0 4 72 8 vR04_80

private theorem pR04_72 :
    Nodes.pack ((R.drop 72).take 8) 11946 40 0 4 vR04_80 = vR04_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_72 : Nodes.pack (R.drop 72) 11946 40 0 4 0 = vR04_72 :=
  Nodes.suffix (start := 72) (count := 8) qR04_80 pR04_72

private noncomputable def vR04_64 : Nat :=
  fastBlock! R 11946 40 0 4 64 8 vR04_72

private theorem pR04_64 :
    Nodes.pack ((R.drop 64).take 8) 11946 40 0 4 vR04_72 = vR04_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_64 : Nodes.pack (R.drop 64) 11946 40 0 4 0 = vR04_64 :=
  Nodes.suffix (start := 64) (count := 8) qR04_72 pR04_64

private noncomputable def vR04_56 : Nat :=
  fastBlock! R 11946 40 0 4 56 8 vR04_64

private theorem pR04_56 :
    Nodes.pack ((R.drop 56).take 8) 11946 40 0 4 vR04_64 = vR04_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_56 : Nodes.pack (R.drop 56) 11946 40 0 4 0 = vR04_56 :=
  Nodes.suffix (start := 56) (count := 8) qR04_64 pR04_56

private noncomputable def vR04_48 : Nat :=
  fastBlock! R 11946 40 0 4 48 8 vR04_56

private theorem pR04_48 :
    Nodes.pack ((R.drop 48).take 8) 11946 40 0 4 vR04_56 = vR04_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_48 : Nodes.pack (R.drop 48) 11946 40 0 4 0 = vR04_48 :=
  Nodes.suffix (start := 48) (count := 8) qR04_56 pR04_48

private noncomputable def vR04_40 : Nat :=
  fastBlock! R 11946 40 0 4 40 8 vR04_48

private theorem pR04_40 :
    Nodes.pack ((R.drop 40).take 8) 11946 40 0 4 vR04_48 = vR04_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_40 : Nodes.pack (R.drop 40) 11946 40 0 4 0 = vR04_40 :=
  Nodes.suffix (start := 40) (count := 8) qR04_48 pR04_40

private noncomputable def vR04_32 : Nat :=
  fastBlock! R 11946 40 0 4 32 8 vR04_40

private theorem pR04_32 :
    Nodes.pack ((R.drop 32).take 8) 11946 40 0 4 vR04_40 = vR04_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_32 : Nodes.pack (R.drop 32) 11946 40 0 4 0 = vR04_32 :=
  Nodes.suffix (start := 32) (count := 8) qR04_40 pR04_32

private noncomputable def vR04_24 : Nat :=
  fastBlock! R 11946 40 0 4 24 8 vR04_32

private theorem pR04_24 :
    Nodes.pack ((R.drop 24).take 8) 11946 40 0 4 vR04_32 = vR04_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_24 : Nodes.pack (R.drop 24) 11946 40 0 4 0 = vR04_24 :=
  Nodes.suffix (start := 24) (count := 8) qR04_32 pR04_24

private noncomputable def vR04_16 : Nat :=
  fastBlock! R 11946 40 0 4 16 8 vR04_24

private theorem pR04_16 :
    Nodes.pack ((R.drop 16).take 8) 11946 40 0 4 vR04_24 = vR04_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_16 : Nodes.pack (R.drop 16) 11946 40 0 4 0 = vR04_16 :=
  Nodes.suffix (start := 16) (count := 8) qR04_24 pR04_16

private noncomputable def vR04_8 : Nat :=
  fastBlock! R 11946 40 0 4 8 8 vR04_16

private theorem pR04_8 :
    Nodes.pack ((R.drop 8).take 8) 11946 40 0 4 vR04_16 = vR04_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_8 : Nodes.pack (R.drop 8) 11946 40 0 4 0 = vR04_8 :=
  Nodes.suffix (start := 8) (count := 8) qR04_16 pR04_8

private noncomputable def vR04_0 : Nat :=
  fastBlock! R 11946 40 0 4 0 8 vR04_8

private theorem pR04_0 :
    Nodes.pack (R.take 8) 11946 40 0 4 vR04_8 = vR04_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_0 : Nodes.pack R 11946 40 0 4 0 = vR04_0 :=
  Nodes.first (count := 8) qR04_8 pR04_0

theorem verifyA04 : Nodes.widePack L 11946 40 0 4 0 = Nodes.widePack R 11946 40 0 4 0 := by
  exact (Nodes.widePack_eq L 11946 40 0 4 0).trans
    (qL04_0.trans ((show vL04_0 = vR04_0 from rfl).trans
      (qR04_0.symm.trans (Nodes.widePack_eq R 11946 40 0 4 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
