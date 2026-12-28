module

public import Erdos699.EightOrd0162Poly188AData

/-!
# Taylor check at (2, 2) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL22_184 : Nat :=
  fastBlock! L 11946 34 2 2 184 5 0

private theorem qL22_184 : Nodes.pack (L.drop 184) 11946 34 2 2 0 = vL22_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL22_176 : Nat :=
  fastBlock! L 11946 34 2 2 176 8 vL22_184

private theorem pL22_176 :
    Nodes.pack ((L.drop 176).take 8) 11946 34 2 2 vL22_184 = vL22_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_176 : Nodes.pack (L.drop 176) 11946 34 2 2 0 = vL22_176 :=
  Nodes.suffix (start := 176) (count := 8) qL22_184 pL22_176

private noncomputable def vL22_168 : Nat :=
  fastBlock! L 11946 34 2 2 168 8 vL22_176

private theorem pL22_168 :
    Nodes.pack ((L.drop 168).take 8) 11946 34 2 2 vL22_176 = vL22_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_168 : Nodes.pack (L.drop 168) 11946 34 2 2 0 = vL22_168 :=
  Nodes.suffix (start := 168) (count := 8) qL22_176 pL22_168

private noncomputable def vL22_160 : Nat :=
  fastBlock! L 11946 34 2 2 160 8 vL22_168

private theorem pL22_160 :
    Nodes.pack ((L.drop 160).take 8) 11946 34 2 2 vL22_168 = vL22_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_160 : Nodes.pack (L.drop 160) 11946 34 2 2 0 = vL22_160 :=
  Nodes.suffix (start := 160) (count := 8) qL22_168 pL22_160

private noncomputable def vL22_152 : Nat :=
  fastBlock! L 11946 34 2 2 152 8 vL22_160

private theorem pL22_152 :
    Nodes.pack ((L.drop 152).take 8) 11946 34 2 2 vL22_160 = vL22_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_152 : Nodes.pack (L.drop 152) 11946 34 2 2 0 = vL22_152 :=
  Nodes.suffix (start := 152) (count := 8) qL22_160 pL22_152

private noncomputable def vL22_144 : Nat :=
  fastBlock! L 11946 34 2 2 144 8 vL22_152

private theorem pL22_144 :
    Nodes.pack ((L.drop 144).take 8) 11946 34 2 2 vL22_152 = vL22_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_144 : Nodes.pack (L.drop 144) 11946 34 2 2 0 = vL22_144 :=
  Nodes.suffix (start := 144) (count := 8) qL22_152 pL22_144

private noncomputable def vL22_136 : Nat :=
  fastBlock! L 11946 34 2 2 136 8 vL22_144

private theorem pL22_136 :
    Nodes.pack ((L.drop 136).take 8) 11946 34 2 2 vL22_144 = vL22_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_136 : Nodes.pack (L.drop 136) 11946 34 2 2 0 = vL22_136 :=
  Nodes.suffix (start := 136) (count := 8) qL22_144 pL22_136

private noncomputable def vL22_128 : Nat :=
  fastBlock! L 11946 34 2 2 128 8 vL22_136

private theorem pL22_128 :
    Nodes.pack ((L.drop 128).take 8) 11946 34 2 2 vL22_136 = vL22_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_128 : Nodes.pack (L.drop 128) 11946 34 2 2 0 = vL22_128 :=
  Nodes.suffix (start := 128) (count := 8) qL22_136 pL22_128

private noncomputable def vL22_120 : Nat :=
  fastBlock! L 11946 34 2 2 120 8 vL22_128

private theorem pL22_120 :
    Nodes.pack ((L.drop 120).take 8) 11946 34 2 2 vL22_128 = vL22_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_120 : Nodes.pack (L.drop 120) 11946 34 2 2 0 = vL22_120 :=
  Nodes.suffix (start := 120) (count := 8) qL22_128 pL22_120

private noncomputable def vL22_112 : Nat :=
  fastBlock! L 11946 34 2 2 112 8 vL22_120

private theorem pL22_112 :
    Nodes.pack ((L.drop 112).take 8) 11946 34 2 2 vL22_120 = vL22_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_112 : Nodes.pack (L.drop 112) 11946 34 2 2 0 = vL22_112 :=
  Nodes.suffix (start := 112) (count := 8) qL22_120 pL22_112

private noncomputable def vL22_104 : Nat :=
  fastBlock! L 11946 34 2 2 104 8 vL22_112

private theorem pL22_104 :
    Nodes.pack ((L.drop 104).take 8) 11946 34 2 2 vL22_112 = vL22_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_104 : Nodes.pack (L.drop 104) 11946 34 2 2 0 = vL22_104 :=
  Nodes.suffix (start := 104) (count := 8) qL22_112 pL22_104

private noncomputable def vL22_96 : Nat :=
  fastBlock! L 11946 34 2 2 96 8 vL22_104

private theorem pL22_96 :
    Nodes.pack ((L.drop 96).take 8) 11946 34 2 2 vL22_104 = vL22_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_96 : Nodes.pack (L.drop 96) 11946 34 2 2 0 = vL22_96 :=
  Nodes.suffix (start := 96) (count := 8) qL22_104 pL22_96

private noncomputable def vL22_88 : Nat :=
  fastBlock! L 11946 34 2 2 88 8 vL22_96

private theorem pL22_88 :
    Nodes.pack ((L.drop 88).take 8) 11946 34 2 2 vL22_96 = vL22_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_88 : Nodes.pack (L.drop 88) 11946 34 2 2 0 = vL22_88 :=
  Nodes.suffix (start := 88) (count := 8) qL22_96 pL22_88

private noncomputable def vL22_80 : Nat :=
  fastBlock! L 11946 34 2 2 80 8 vL22_88

private theorem pL22_80 :
    Nodes.pack ((L.drop 80).take 8) 11946 34 2 2 vL22_88 = vL22_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_80 : Nodes.pack (L.drop 80) 11946 34 2 2 0 = vL22_80 :=
  Nodes.suffix (start := 80) (count := 8) qL22_88 pL22_80

private noncomputable def vL22_72 : Nat :=
  fastBlock! L 11946 34 2 2 72 8 vL22_80

private theorem pL22_72 :
    Nodes.pack ((L.drop 72).take 8) 11946 34 2 2 vL22_80 = vL22_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_72 : Nodes.pack (L.drop 72) 11946 34 2 2 0 = vL22_72 :=
  Nodes.suffix (start := 72) (count := 8) qL22_80 pL22_72

private noncomputable def vL22_64 : Nat :=
  fastBlock! L 11946 34 2 2 64 8 vL22_72

private theorem pL22_64 :
    Nodes.pack ((L.drop 64).take 8) 11946 34 2 2 vL22_72 = vL22_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_64 : Nodes.pack (L.drop 64) 11946 34 2 2 0 = vL22_64 :=
  Nodes.suffix (start := 64) (count := 8) qL22_72 pL22_64

private noncomputable def vL22_56 : Nat :=
  fastBlock! L 11946 34 2 2 56 8 vL22_64

private theorem pL22_56 :
    Nodes.pack ((L.drop 56).take 8) 11946 34 2 2 vL22_64 = vL22_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_56 : Nodes.pack (L.drop 56) 11946 34 2 2 0 = vL22_56 :=
  Nodes.suffix (start := 56) (count := 8) qL22_64 pL22_56

private noncomputable def vL22_48 : Nat :=
  fastBlock! L 11946 34 2 2 48 8 vL22_56

private theorem pL22_48 :
    Nodes.pack ((L.drop 48).take 8) 11946 34 2 2 vL22_56 = vL22_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_48 : Nodes.pack (L.drop 48) 11946 34 2 2 0 = vL22_48 :=
  Nodes.suffix (start := 48) (count := 8) qL22_56 pL22_48

private noncomputable def vL22_40 : Nat :=
  fastBlock! L 11946 34 2 2 40 8 vL22_48

private theorem pL22_40 :
    Nodes.pack ((L.drop 40).take 8) 11946 34 2 2 vL22_48 = vL22_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_40 : Nodes.pack (L.drop 40) 11946 34 2 2 0 = vL22_40 :=
  Nodes.suffix (start := 40) (count := 8) qL22_48 pL22_40

private noncomputable def vL22_32 : Nat :=
  fastBlock! L 11946 34 2 2 32 8 vL22_40

private theorem pL22_32 :
    Nodes.pack ((L.drop 32).take 8) 11946 34 2 2 vL22_40 = vL22_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_32 : Nodes.pack (L.drop 32) 11946 34 2 2 0 = vL22_32 :=
  Nodes.suffix (start := 32) (count := 8) qL22_40 pL22_32

private noncomputable def vL22_24 : Nat :=
  fastBlock! L 11946 34 2 2 24 8 vL22_32

private theorem pL22_24 :
    Nodes.pack ((L.drop 24).take 8) 11946 34 2 2 vL22_32 = vL22_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_24 : Nodes.pack (L.drop 24) 11946 34 2 2 0 = vL22_24 :=
  Nodes.suffix (start := 24) (count := 8) qL22_32 pL22_24

private noncomputable def vL22_16 : Nat :=
  fastBlock! L 11946 34 2 2 16 8 vL22_24

private theorem pL22_16 :
    Nodes.pack ((L.drop 16).take 8) 11946 34 2 2 vL22_24 = vL22_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_16 : Nodes.pack (L.drop 16) 11946 34 2 2 0 = vL22_16 :=
  Nodes.suffix (start := 16) (count := 8) qL22_24 pL22_16

private noncomputable def vL22_8 : Nat :=
  fastBlock! L 11946 34 2 2 8 8 vL22_16

private theorem pL22_8 :
    Nodes.pack ((L.drop 8).take 8) 11946 34 2 2 vL22_16 = vL22_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_8 : Nodes.pack (L.drop 8) 11946 34 2 2 0 = vL22_8 :=
  Nodes.suffix (start := 8) (count := 8) qL22_16 pL22_8

private noncomputable def vL22_0 : Nat :=
  fastBlock! L 11946 34 2 2 0 8 vL22_8

private theorem pL22_0 :
    Nodes.pack (L.take 8) 11946 34 2 2 vL22_8 = vL22_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_0 : Nodes.pack L 11946 34 2 2 0 = vL22_0 :=
  Nodes.first (count := 8) qL22_8 pL22_0

private noncomputable def vR22_184 : Nat :=
  fastBlock! R 11946 34 2 2 184 5 0

private theorem qR22_184 : Nodes.pack (R.drop 184) 11946 34 2 2 0 = vR22_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR22_176 : Nat :=
  fastBlock! R 11946 34 2 2 176 8 vR22_184

private theorem pR22_176 :
    Nodes.pack ((R.drop 176).take 8) 11946 34 2 2 vR22_184 = vR22_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_176 : Nodes.pack (R.drop 176) 11946 34 2 2 0 = vR22_176 :=
  Nodes.suffix (start := 176) (count := 8) qR22_184 pR22_176

private noncomputable def vR22_168 : Nat :=
  fastBlock! R 11946 34 2 2 168 8 vR22_176

private theorem pR22_168 :
    Nodes.pack ((R.drop 168).take 8) 11946 34 2 2 vR22_176 = vR22_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_168 : Nodes.pack (R.drop 168) 11946 34 2 2 0 = vR22_168 :=
  Nodes.suffix (start := 168) (count := 8) qR22_176 pR22_168

private noncomputable def vR22_160 : Nat :=
  fastBlock! R 11946 34 2 2 160 8 vR22_168

private theorem pR22_160 :
    Nodes.pack ((R.drop 160).take 8) 11946 34 2 2 vR22_168 = vR22_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_160 : Nodes.pack (R.drop 160) 11946 34 2 2 0 = vR22_160 :=
  Nodes.suffix (start := 160) (count := 8) qR22_168 pR22_160

private noncomputable def vR22_152 : Nat :=
  fastBlock! R 11946 34 2 2 152 8 vR22_160

private theorem pR22_152 :
    Nodes.pack ((R.drop 152).take 8) 11946 34 2 2 vR22_160 = vR22_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_152 : Nodes.pack (R.drop 152) 11946 34 2 2 0 = vR22_152 :=
  Nodes.suffix (start := 152) (count := 8) qR22_160 pR22_152

private noncomputable def vR22_144 : Nat :=
  fastBlock! R 11946 34 2 2 144 8 vR22_152

private theorem pR22_144 :
    Nodes.pack ((R.drop 144).take 8) 11946 34 2 2 vR22_152 = vR22_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_144 : Nodes.pack (R.drop 144) 11946 34 2 2 0 = vR22_144 :=
  Nodes.suffix (start := 144) (count := 8) qR22_152 pR22_144

private noncomputable def vR22_136 : Nat :=
  fastBlock! R 11946 34 2 2 136 8 vR22_144

private theorem pR22_136 :
    Nodes.pack ((R.drop 136).take 8) 11946 34 2 2 vR22_144 = vR22_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_136 : Nodes.pack (R.drop 136) 11946 34 2 2 0 = vR22_136 :=
  Nodes.suffix (start := 136) (count := 8) qR22_144 pR22_136

private noncomputable def vR22_128 : Nat :=
  fastBlock! R 11946 34 2 2 128 8 vR22_136

private theorem pR22_128 :
    Nodes.pack ((R.drop 128).take 8) 11946 34 2 2 vR22_136 = vR22_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_128 : Nodes.pack (R.drop 128) 11946 34 2 2 0 = vR22_128 :=
  Nodes.suffix (start := 128) (count := 8) qR22_136 pR22_128

private noncomputable def vR22_120 : Nat :=
  fastBlock! R 11946 34 2 2 120 8 vR22_128

private theorem pR22_120 :
    Nodes.pack ((R.drop 120).take 8) 11946 34 2 2 vR22_128 = vR22_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_120 : Nodes.pack (R.drop 120) 11946 34 2 2 0 = vR22_120 :=
  Nodes.suffix (start := 120) (count := 8) qR22_128 pR22_120

private noncomputable def vR22_112 : Nat :=
  fastBlock! R 11946 34 2 2 112 8 vR22_120

private theorem pR22_112 :
    Nodes.pack ((R.drop 112).take 8) 11946 34 2 2 vR22_120 = vR22_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_112 : Nodes.pack (R.drop 112) 11946 34 2 2 0 = vR22_112 :=
  Nodes.suffix (start := 112) (count := 8) qR22_120 pR22_112

private noncomputable def vR22_104 : Nat :=
  fastBlock! R 11946 34 2 2 104 8 vR22_112

private theorem pR22_104 :
    Nodes.pack ((R.drop 104).take 8) 11946 34 2 2 vR22_112 = vR22_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_104 : Nodes.pack (R.drop 104) 11946 34 2 2 0 = vR22_104 :=
  Nodes.suffix (start := 104) (count := 8) qR22_112 pR22_104

private noncomputable def vR22_96 : Nat :=
  fastBlock! R 11946 34 2 2 96 8 vR22_104

private theorem pR22_96 :
    Nodes.pack ((R.drop 96).take 8) 11946 34 2 2 vR22_104 = vR22_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_96 : Nodes.pack (R.drop 96) 11946 34 2 2 0 = vR22_96 :=
  Nodes.suffix (start := 96) (count := 8) qR22_104 pR22_96

private noncomputable def vR22_88 : Nat :=
  fastBlock! R 11946 34 2 2 88 8 vR22_96

private theorem pR22_88 :
    Nodes.pack ((R.drop 88).take 8) 11946 34 2 2 vR22_96 = vR22_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_88 : Nodes.pack (R.drop 88) 11946 34 2 2 0 = vR22_88 :=
  Nodes.suffix (start := 88) (count := 8) qR22_96 pR22_88

private noncomputable def vR22_80 : Nat :=
  fastBlock! R 11946 34 2 2 80 8 vR22_88

private theorem pR22_80 :
    Nodes.pack ((R.drop 80).take 8) 11946 34 2 2 vR22_88 = vR22_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_80 : Nodes.pack (R.drop 80) 11946 34 2 2 0 = vR22_80 :=
  Nodes.suffix (start := 80) (count := 8) qR22_88 pR22_80

private noncomputable def vR22_72 : Nat :=
  fastBlock! R 11946 34 2 2 72 8 vR22_80

private theorem pR22_72 :
    Nodes.pack ((R.drop 72).take 8) 11946 34 2 2 vR22_80 = vR22_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_72 : Nodes.pack (R.drop 72) 11946 34 2 2 0 = vR22_72 :=
  Nodes.suffix (start := 72) (count := 8) qR22_80 pR22_72

private noncomputable def vR22_64 : Nat :=
  fastBlock! R 11946 34 2 2 64 8 vR22_72

private theorem pR22_64 :
    Nodes.pack ((R.drop 64).take 8) 11946 34 2 2 vR22_72 = vR22_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_64 : Nodes.pack (R.drop 64) 11946 34 2 2 0 = vR22_64 :=
  Nodes.suffix (start := 64) (count := 8) qR22_72 pR22_64

private noncomputable def vR22_56 : Nat :=
  fastBlock! R 11946 34 2 2 56 8 vR22_64

private theorem pR22_56 :
    Nodes.pack ((R.drop 56).take 8) 11946 34 2 2 vR22_64 = vR22_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_56 : Nodes.pack (R.drop 56) 11946 34 2 2 0 = vR22_56 :=
  Nodes.suffix (start := 56) (count := 8) qR22_64 pR22_56

private noncomputable def vR22_48 : Nat :=
  fastBlock! R 11946 34 2 2 48 8 vR22_56

private theorem pR22_48 :
    Nodes.pack ((R.drop 48).take 8) 11946 34 2 2 vR22_56 = vR22_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_48 : Nodes.pack (R.drop 48) 11946 34 2 2 0 = vR22_48 :=
  Nodes.suffix (start := 48) (count := 8) qR22_56 pR22_48

private noncomputable def vR22_40 : Nat :=
  fastBlock! R 11946 34 2 2 40 8 vR22_48

private theorem pR22_40 :
    Nodes.pack ((R.drop 40).take 8) 11946 34 2 2 vR22_48 = vR22_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_40 : Nodes.pack (R.drop 40) 11946 34 2 2 0 = vR22_40 :=
  Nodes.suffix (start := 40) (count := 8) qR22_48 pR22_40

private noncomputable def vR22_32 : Nat :=
  fastBlock! R 11946 34 2 2 32 8 vR22_40

private theorem pR22_32 :
    Nodes.pack ((R.drop 32).take 8) 11946 34 2 2 vR22_40 = vR22_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_32 : Nodes.pack (R.drop 32) 11946 34 2 2 0 = vR22_32 :=
  Nodes.suffix (start := 32) (count := 8) qR22_40 pR22_32

private noncomputable def vR22_24 : Nat :=
  fastBlock! R 11946 34 2 2 24 8 vR22_32

private theorem pR22_24 :
    Nodes.pack ((R.drop 24).take 8) 11946 34 2 2 vR22_32 = vR22_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_24 : Nodes.pack (R.drop 24) 11946 34 2 2 0 = vR22_24 :=
  Nodes.suffix (start := 24) (count := 8) qR22_32 pR22_24

private noncomputable def vR22_16 : Nat :=
  fastBlock! R 11946 34 2 2 16 8 vR22_24

private theorem pR22_16 :
    Nodes.pack ((R.drop 16).take 8) 11946 34 2 2 vR22_24 = vR22_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_16 : Nodes.pack (R.drop 16) 11946 34 2 2 0 = vR22_16 :=
  Nodes.suffix (start := 16) (count := 8) qR22_24 pR22_16

private noncomputable def vR22_8 : Nat :=
  fastBlock! R 11946 34 2 2 8 8 vR22_16

private theorem pR22_8 :
    Nodes.pack ((R.drop 8).take 8) 11946 34 2 2 vR22_16 = vR22_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_8 : Nodes.pack (R.drop 8) 11946 34 2 2 0 = vR22_8 :=
  Nodes.suffix (start := 8) (count := 8) qR22_16 pR22_8

private noncomputable def vR22_0 : Nat :=
  fastBlock! R 11946 34 2 2 0 8 vR22_8

private theorem pR22_0 :
    Nodes.pack (R.take 8) 11946 34 2 2 vR22_8 = vR22_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_0 : Nodes.pack R 11946 34 2 2 0 = vR22_0 :=
  Nodes.first (count := 8) qR22_8 pR22_0

theorem verifyA22 : Nodes.widePack L 11946 34 2 2 0 = Nodes.widePack R 11946 34 2 2 0 := by
  exact (Nodes.widePack_eq L 11946 34 2 2 0).trans
    (qL22_0.trans ((show vL22_0 = vR22_0 from rfl).trans
      (qR22_0.symm.trans (Nodes.widePack_eq R 11946 34 2 2 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
