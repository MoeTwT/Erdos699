module

public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0143Poly232AData

/-!
# Smaller Taylor checks for first coordinate 2, form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL22_228 : Nat :=
  fastBlock! L 23500 11 2 2 228 5 0

private theorem qL22_228 : Nodes.pack (L.drop 228) 23500 11 2 2 0 = vL22_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL22_216 : Nat :=
  fastBlock! L 23500 11 2 2 216 12 vL22_228

private theorem pL22_216 :
    Nodes.pack ((L.drop 216).take 12) 23500 11 2 2 vL22_228 = vL22_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_216 : Nodes.pack (L.drop 216) 23500 11 2 2 0 = vL22_216 :=
  Nodes.suffix (start := 216) (count := 12) qL22_228 pL22_216

private noncomputable def vL22_204 : Nat :=
  fastBlock! L 23500 11 2 2 204 12 vL22_216

private theorem pL22_204 :
    Nodes.pack ((L.drop 204).take 12) 23500 11 2 2 vL22_216 = vL22_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_204 : Nodes.pack (L.drop 204) 23500 11 2 2 0 = vL22_204 :=
  Nodes.suffix (start := 204) (count := 12) qL22_216 pL22_204

private noncomputable def vL22_192 : Nat :=
  fastBlock! L 23500 11 2 2 192 12 vL22_204

private theorem pL22_192 :
    Nodes.pack ((L.drop 192).take 12) 23500 11 2 2 vL22_204 = vL22_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_192 : Nodes.pack (L.drop 192) 23500 11 2 2 0 = vL22_192 :=
  Nodes.suffix (start := 192) (count := 12) qL22_204 pL22_192

private noncomputable def vL22_180 : Nat :=
  fastBlock! L 23500 11 2 2 180 12 vL22_192

private theorem pL22_180 :
    Nodes.pack ((L.drop 180).take 12) 23500 11 2 2 vL22_192 = vL22_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_180 : Nodes.pack (L.drop 180) 23500 11 2 2 0 = vL22_180 :=
  Nodes.suffix (start := 180) (count := 12) qL22_192 pL22_180

private noncomputable def vL22_168 : Nat :=
  fastBlock! L 23500 11 2 2 168 12 vL22_180

private theorem pL22_168 :
    Nodes.pack ((L.drop 168).take 12) 23500 11 2 2 vL22_180 = vL22_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_168 : Nodes.pack (L.drop 168) 23500 11 2 2 0 = vL22_168 :=
  Nodes.suffix (start := 168) (count := 12) qL22_180 pL22_168

private noncomputable def vL22_156 : Nat :=
  fastBlock! L 23500 11 2 2 156 12 vL22_168

private theorem pL22_156 :
    Nodes.pack ((L.drop 156).take 12) 23500 11 2 2 vL22_168 = vL22_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_156 : Nodes.pack (L.drop 156) 23500 11 2 2 0 = vL22_156 :=
  Nodes.suffix (start := 156) (count := 12) qL22_168 pL22_156

private noncomputable def vL22_144 : Nat :=
  fastBlock! L 23500 11 2 2 144 12 vL22_156

private theorem pL22_144 :
    Nodes.pack ((L.drop 144).take 12) 23500 11 2 2 vL22_156 = vL22_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_144 : Nodes.pack (L.drop 144) 23500 11 2 2 0 = vL22_144 :=
  Nodes.suffix (start := 144) (count := 12) qL22_156 pL22_144

private noncomputable def vL22_132 : Nat :=
  fastBlock! L 23500 11 2 2 132 12 vL22_144

private theorem pL22_132 :
    Nodes.pack ((L.drop 132).take 12) 23500 11 2 2 vL22_144 = vL22_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_132 : Nodes.pack (L.drop 132) 23500 11 2 2 0 = vL22_132 :=
  Nodes.suffix (start := 132) (count := 12) qL22_144 pL22_132

private noncomputable def vL22_120 : Nat :=
  fastBlock! L 23500 11 2 2 120 12 vL22_132

private theorem pL22_120 :
    Nodes.pack ((L.drop 120).take 12) 23500 11 2 2 vL22_132 = vL22_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_120 : Nodes.pack (L.drop 120) 23500 11 2 2 0 = vL22_120 :=
  Nodes.suffix (start := 120) (count := 12) qL22_132 pL22_120

private noncomputable def vL22_108 : Nat :=
  fastBlock! L 23500 11 2 2 108 12 vL22_120

private theorem pL22_108 :
    Nodes.pack ((L.drop 108).take 12) 23500 11 2 2 vL22_120 = vL22_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_108 : Nodes.pack (L.drop 108) 23500 11 2 2 0 = vL22_108 :=
  Nodes.suffix (start := 108) (count := 12) qL22_120 pL22_108

private noncomputable def vL22_96 : Nat :=
  fastBlock! L 23500 11 2 2 96 12 vL22_108

private theorem pL22_96 :
    Nodes.pack ((L.drop 96).take 12) 23500 11 2 2 vL22_108 = vL22_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_96 : Nodes.pack (L.drop 96) 23500 11 2 2 0 = vL22_96 :=
  Nodes.suffix (start := 96) (count := 12) qL22_108 pL22_96

private noncomputable def vL22_84 : Nat :=
  fastBlock! L 23500 11 2 2 84 12 vL22_96

private theorem pL22_84 :
    Nodes.pack ((L.drop 84).take 12) 23500 11 2 2 vL22_96 = vL22_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_84 : Nodes.pack (L.drop 84) 23500 11 2 2 0 = vL22_84 :=
  Nodes.suffix (start := 84) (count := 12) qL22_96 pL22_84

private noncomputable def vL22_72 : Nat :=
  fastBlock! L 23500 11 2 2 72 12 vL22_84

private theorem pL22_72 :
    Nodes.pack ((L.drop 72).take 12) 23500 11 2 2 vL22_84 = vL22_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_72 : Nodes.pack (L.drop 72) 23500 11 2 2 0 = vL22_72 :=
  Nodes.suffix (start := 72) (count := 12) qL22_84 pL22_72

private noncomputable def vL22_60 : Nat :=
  fastBlock! L 23500 11 2 2 60 12 vL22_72

private theorem pL22_60 :
    Nodes.pack ((L.drop 60).take 12) 23500 11 2 2 vL22_72 = vL22_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_60 : Nodes.pack (L.drop 60) 23500 11 2 2 0 = vL22_60 :=
  Nodes.suffix (start := 60) (count := 12) qL22_72 pL22_60

private noncomputable def vL22_48 : Nat :=
  fastBlock! L 23500 11 2 2 48 12 vL22_60

private theorem pL22_48 :
    Nodes.pack ((L.drop 48).take 12) 23500 11 2 2 vL22_60 = vL22_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_48 : Nodes.pack (L.drop 48) 23500 11 2 2 0 = vL22_48 :=
  Nodes.suffix (start := 48) (count := 12) qL22_60 pL22_48

private noncomputable def vL22_36 : Nat :=
  fastBlock! L 23500 11 2 2 36 12 vL22_48

private theorem pL22_36 :
    Nodes.pack ((L.drop 36).take 12) 23500 11 2 2 vL22_48 = vL22_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_36 : Nodes.pack (L.drop 36) 23500 11 2 2 0 = vL22_36 :=
  Nodes.suffix (start := 36) (count := 12) qL22_48 pL22_36

private noncomputable def vL22_24 : Nat :=
  fastBlock! L 23500 11 2 2 24 12 vL22_36

private theorem pL22_24 :
    Nodes.pack ((L.drop 24).take 12) 23500 11 2 2 vL22_36 = vL22_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_24 : Nodes.pack (L.drop 24) 23500 11 2 2 0 = vL22_24 :=
  Nodes.suffix (start := 24) (count := 12) qL22_36 pL22_24

private noncomputable def vL22_12 : Nat :=
  fastBlock! L 23500 11 2 2 12 12 vL22_24

private theorem pL22_12 :
    Nodes.pack ((L.drop 12).take 12) 23500 11 2 2 vL22_24 = vL22_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_12 : Nodes.pack (L.drop 12) 23500 11 2 2 0 = vL22_12 :=
  Nodes.suffix (start := 12) (count := 12) qL22_24 pL22_12

private noncomputable def vL22_0 : Nat :=
  fastBlock! L 23500 11 2 2 0 12 vL22_12

private theorem pL22_0 :
    Nodes.pack (L.take 12) 23500 11 2 2 vL22_12 = vL22_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL22_0 : Nodes.pack L 23500 11 2 2 0 = vL22_0 :=
  Nodes.first (count := 12) qL22_12 pL22_0

private noncomputable def vR22_228 : Nat :=
  fastBlock! R 23500 11 2 2 228 5 0

private theorem qR22_228 : Nodes.pack (R.drop 228) 23500 11 2 2 0 = vR22_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR22_216 : Nat :=
  fastBlock! R 23500 11 2 2 216 12 vR22_228

private theorem pR22_216 :
    Nodes.pack ((R.drop 216).take 12) 23500 11 2 2 vR22_228 = vR22_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_216 : Nodes.pack (R.drop 216) 23500 11 2 2 0 = vR22_216 :=
  Nodes.suffix (start := 216) (count := 12) qR22_228 pR22_216

private noncomputable def vR22_204 : Nat :=
  fastBlock! R 23500 11 2 2 204 12 vR22_216

private theorem pR22_204 :
    Nodes.pack ((R.drop 204).take 12) 23500 11 2 2 vR22_216 = vR22_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_204 : Nodes.pack (R.drop 204) 23500 11 2 2 0 = vR22_204 :=
  Nodes.suffix (start := 204) (count := 12) qR22_216 pR22_204

private noncomputable def vR22_192 : Nat :=
  fastBlock! R 23500 11 2 2 192 12 vR22_204

private theorem pR22_192 :
    Nodes.pack ((R.drop 192).take 12) 23500 11 2 2 vR22_204 = vR22_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_192 : Nodes.pack (R.drop 192) 23500 11 2 2 0 = vR22_192 :=
  Nodes.suffix (start := 192) (count := 12) qR22_204 pR22_192

private noncomputable def vR22_180 : Nat :=
  fastBlock! R 23500 11 2 2 180 12 vR22_192

private theorem pR22_180 :
    Nodes.pack ((R.drop 180).take 12) 23500 11 2 2 vR22_192 = vR22_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_180 : Nodes.pack (R.drop 180) 23500 11 2 2 0 = vR22_180 :=
  Nodes.suffix (start := 180) (count := 12) qR22_192 pR22_180

private noncomputable def vR22_168 : Nat :=
  fastBlock! R 23500 11 2 2 168 12 vR22_180

private theorem pR22_168 :
    Nodes.pack ((R.drop 168).take 12) 23500 11 2 2 vR22_180 = vR22_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_168 : Nodes.pack (R.drop 168) 23500 11 2 2 0 = vR22_168 :=
  Nodes.suffix (start := 168) (count := 12) qR22_180 pR22_168

private noncomputable def vR22_156 : Nat :=
  fastBlock! R 23500 11 2 2 156 12 vR22_168

private theorem pR22_156 :
    Nodes.pack ((R.drop 156).take 12) 23500 11 2 2 vR22_168 = vR22_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_156 : Nodes.pack (R.drop 156) 23500 11 2 2 0 = vR22_156 :=
  Nodes.suffix (start := 156) (count := 12) qR22_168 pR22_156

private noncomputable def vR22_144 : Nat :=
  fastBlock! R 23500 11 2 2 144 12 vR22_156

private theorem pR22_144 :
    Nodes.pack ((R.drop 144).take 12) 23500 11 2 2 vR22_156 = vR22_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_144 : Nodes.pack (R.drop 144) 23500 11 2 2 0 = vR22_144 :=
  Nodes.suffix (start := 144) (count := 12) qR22_156 pR22_144

private noncomputable def vR22_132 : Nat :=
  fastBlock! R 23500 11 2 2 132 12 vR22_144

private theorem pR22_132 :
    Nodes.pack ((R.drop 132).take 12) 23500 11 2 2 vR22_144 = vR22_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_132 : Nodes.pack (R.drop 132) 23500 11 2 2 0 = vR22_132 :=
  Nodes.suffix (start := 132) (count := 12) qR22_144 pR22_132

private noncomputable def vR22_120 : Nat :=
  fastBlock! R 23500 11 2 2 120 12 vR22_132

private theorem pR22_120 :
    Nodes.pack ((R.drop 120).take 12) 23500 11 2 2 vR22_132 = vR22_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_120 : Nodes.pack (R.drop 120) 23500 11 2 2 0 = vR22_120 :=
  Nodes.suffix (start := 120) (count := 12) qR22_132 pR22_120

private noncomputable def vR22_108 : Nat :=
  fastBlock! R 23500 11 2 2 108 12 vR22_120

private theorem pR22_108 :
    Nodes.pack ((R.drop 108).take 12) 23500 11 2 2 vR22_120 = vR22_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_108 : Nodes.pack (R.drop 108) 23500 11 2 2 0 = vR22_108 :=
  Nodes.suffix (start := 108) (count := 12) qR22_120 pR22_108

private noncomputable def vR22_96 : Nat :=
  fastBlock! R 23500 11 2 2 96 12 vR22_108

private theorem pR22_96 :
    Nodes.pack ((R.drop 96).take 12) 23500 11 2 2 vR22_108 = vR22_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_96 : Nodes.pack (R.drop 96) 23500 11 2 2 0 = vR22_96 :=
  Nodes.suffix (start := 96) (count := 12) qR22_108 pR22_96

private noncomputable def vR22_84 : Nat :=
  fastBlock! R 23500 11 2 2 84 12 vR22_96

private theorem pR22_84 :
    Nodes.pack ((R.drop 84).take 12) 23500 11 2 2 vR22_96 = vR22_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_84 : Nodes.pack (R.drop 84) 23500 11 2 2 0 = vR22_84 :=
  Nodes.suffix (start := 84) (count := 12) qR22_96 pR22_84

private noncomputable def vR22_72 : Nat :=
  fastBlock! R 23500 11 2 2 72 12 vR22_84

private theorem pR22_72 :
    Nodes.pack ((R.drop 72).take 12) 23500 11 2 2 vR22_84 = vR22_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_72 : Nodes.pack (R.drop 72) 23500 11 2 2 0 = vR22_72 :=
  Nodes.suffix (start := 72) (count := 12) qR22_84 pR22_72

private noncomputable def vR22_60 : Nat :=
  fastBlock! R 23500 11 2 2 60 12 vR22_72

private theorem pR22_60 :
    Nodes.pack ((R.drop 60).take 12) 23500 11 2 2 vR22_72 = vR22_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_60 : Nodes.pack (R.drop 60) 23500 11 2 2 0 = vR22_60 :=
  Nodes.suffix (start := 60) (count := 12) qR22_72 pR22_60

private noncomputable def vR22_48 : Nat :=
  fastBlock! R 23500 11 2 2 48 12 vR22_60

private theorem pR22_48 :
    Nodes.pack ((R.drop 48).take 12) 23500 11 2 2 vR22_60 = vR22_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_48 : Nodes.pack (R.drop 48) 23500 11 2 2 0 = vR22_48 :=
  Nodes.suffix (start := 48) (count := 12) qR22_60 pR22_48

private noncomputable def vR22_36 : Nat :=
  fastBlock! R 23500 11 2 2 36 12 vR22_48

private theorem pR22_36 :
    Nodes.pack ((R.drop 36).take 12) 23500 11 2 2 vR22_48 = vR22_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_36 : Nodes.pack (R.drop 36) 23500 11 2 2 0 = vR22_36 :=
  Nodes.suffix (start := 36) (count := 12) qR22_48 pR22_36

private noncomputable def vR22_24 : Nat :=
  fastBlock! R 23500 11 2 2 24 12 vR22_36

private theorem pR22_24 :
    Nodes.pack ((R.drop 24).take 12) 23500 11 2 2 vR22_36 = vR22_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_24 : Nodes.pack (R.drop 24) 23500 11 2 2 0 = vR22_24 :=
  Nodes.suffix (start := 24) (count := 12) qR22_36 pR22_24

private noncomputable def vR22_12 : Nat :=
  fastBlock! R 23500 11 2 2 12 12 vR22_24

private theorem pR22_12 :
    Nodes.pack ((R.drop 12).take 12) 23500 11 2 2 vR22_24 = vR22_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_12 : Nodes.pack (R.drop 12) 23500 11 2 2 0 = vR22_12 :=
  Nodes.suffix (start := 12) (count := 12) qR22_24 pR22_12

private noncomputable def vR22_0 : Nat :=
  fastBlock! R 23500 11 2 2 0 12 vR22_12

private theorem pR22_0 :
    Nodes.pack (R.take 12) 23500 11 2 2 vR22_12 = vR22_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR22_0 : Nodes.pack R 23500 11 2 2 0 = vR22_0 :=
  Nodes.first (count := 12) qR22_12 pR22_0

theorem verifyA22 : Nodes.widePack L 23500 11 2 2 0 = Nodes.widePack R 23500 11 2 2 0 := by
  exact (Nodes.widePack_eq L 23500 11 2 2 0).trans
    (qL22_0.trans ((show vL22_0 = vR22_0 from rfl).trans
      (qR22_0.symm.trans (Nodes.widePack_eq R 23500 11 2 2 0).symm)))

private noncomputable def vL25_232 : Nat :=
  fastBlock! L 23500 33 2 5 232 1 0

private theorem qL25_232 : Nodes.pack (L.drop 232) 23500 33 2 5 0 = vL25_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL25_224 : Nat :=
  fastBlock! L 23500 33 2 5 224 8 vL25_232

private theorem pL25_224 :
    Nodes.pack ((L.drop 224).take 8) 23500 33 2 5 vL25_232 = vL25_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_224 : Nodes.pack (L.drop 224) 23500 33 2 5 0 = vL25_224 :=
  Nodes.suffix (start := 224) (count := 8) qL25_232 pL25_224

private noncomputable def vL25_216 : Nat :=
  fastBlock! L 23500 33 2 5 216 8 vL25_224

private theorem pL25_216 :
    Nodes.pack ((L.drop 216).take 8) 23500 33 2 5 vL25_224 = vL25_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_216 : Nodes.pack (L.drop 216) 23500 33 2 5 0 = vL25_216 :=
  Nodes.suffix (start := 216) (count := 8) qL25_224 pL25_216

private noncomputable def vL25_208 : Nat :=
  fastBlock! L 23500 33 2 5 208 8 vL25_216

private theorem pL25_208 :
    Nodes.pack ((L.drop 208).take 8) 23500 33 2 5 vL25_216 = vL25_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_208 : Nodes.pack (L.drop 208) 23500 33 2 5 0 = vL25_208 :=
  Nodes.suffix (start := 208) (count := 8) qL25_216 pL25_208

private noncomputable def vL25_200 : Nat :=
  fastBlock! L 23500 33 2 5 200 8 vL25_208

private theorem pL25_200 :
    Nodes.pack ((L.drop 200).take 8) 23500 33 2 5 vL25_208 = vL25_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_200 : Nodes.pack (L.drop 200) 23500 33 2 5 0 = vL25_200 :=
  Nodes.suffix (start := 200) (count := 8) qL25_208 pL25_200

private noncomputable def vL25_192 : Nat :=
  fastBlock! L 23500 33 2 5 192 8 vL25_200

private theorem pL25_192 :
    Nodes.pack ((L.drop 192).take 8) 23500 33 2 5 vL25_200 = vL25_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_192 : Nodes.pack (L.drop 192) 23500 33 2 5 0 = vL25_192 :=
  Nodes.suffix (start := 192) (count := 8) qL25_200 pL25_192

private noncomputable def vL25_184 : Nat :=
  fastBlock! L 23500 33 2 5 184 8 vL25_192

private theorem pL25_184 :
    Nodes.pack ((L.drop 184).take 8) 23500 33 2 5 vL25_192 = vL25_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_184 : Nodes.pack (L.drop 184) 23500 33 2 5 0 = vL25_184 :=
  Nodes.suffix (start := 184) (count := 8) qL25_192 pL25_184

private noncomputable def vL25_176 : Nat :=
  fastBlock! L 23500 33 2 5 176 8 vL25_184

private theorem pL25_176 :
    Nodes.pack ((L.drop 176).take 8) 23500 33 2 5 vL25_184 = vL25_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_176 : Nodes.pack (L.drop 176) 23500 33 2 5 0 = vL25_176 :=
  Nodes.suffix (start := 176) (count := 8) qL25_184 pL25_176

private noncomputable def vL25_168 : Nat :=
  fastBlock! L 23500 33 2 5 168 8 vL25_176

private theorem pL25_168 :
    Nodes.pack ((L.drop 168).take 8) 23500 33 2 5 vL25_176 = vL25_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_168 : Nodes.pack (L.drop 168) 23500 33 2 5 0 = vL25_168 :=
  Nodes.suffix (start := 168) (count := 8) qL25_176 pL25_168

private noncomputable def vL25_160 : Nat :=
  fastBlock! L 23500 33 2 5 160 8 vL25_168

private theorem pL25_160 :
    Nodes.pack ((L.drop 160).take 8) 23500 33 2 5 vL25_168 = vL25_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_160 : Nodes.pack (L.drop 160) 23500 33 2 5 0 = vL25_160 :=
  Nodes.suffix (start := 160) (count := 8) qL25_168 pL25_160

private noncomputable def vL25_152 : Nat :=
  fastBlock! L 23500 33 2 5 152 8 vL25_160

private theorem pL25_152 :
    Nodes.pack ((L.drop 152).take 8) 23500 33 2 5 vL25_160 = vL25_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_152 : Nodes.pack (L.drop 152) 23500 33 2 5 0 = vL25_152 :=
  Nodes.suffix (start := 152) (count := 8) qL25_160 pL25_152

private noncomputable def vL25_144 : Nat :=
  fastBlock! L 23500 33 2 5 144 8 vL25_152

private theorem pL25_144 :
    Nodes.pack ((L.drop 144).take 8) 23500 33 2 5 vL25_152 = vL25_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_144 : Nodes.pack (L.drop 144) 23500 33 2 5 0 = vL25_144 :=
  Nodes.suffix (start := 144) (count := 8) qL25_152 pL25_144

private noncomputable def vL25_136 : Nat :=
  fastBlock! L 23500 33 2 5 136 8 vL25_144

private theorem pL25_136 :
    Nodes.pack ((L.drop 136).take 8) 23500 33 2 5 vL25_144 = vL25_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_136 : Nodes.pack (L.drop 136) 23500 33 2 5 0 = vL25_136 :=
  Nodes.suffix (start := 136) (count := 8) qL25_144 pL25_136

private noncomputable def vL25_128 : Nat :=
  fastBlock! L 23500 33 2 5 128 8 vL25_136

private theorem pL25_128 :
    Nodes.pack ((L.drop 128).take 8) 23500 33 2 5 vL25_136 = vL25_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_128 : Nodes.pack (L.drop 128) 23500 33 2 5 0 = vL25_128 :=
  Nodes.suffix (start := 128) (count := 8) qL25_136 pL25_128

private noncomputable def vL25_120 : Nat :=
  fastBlock! L 23500 33 2 5 120 8 vL25_128

private theorem pL25_120 :
    Nodes.pack ((L.drop 120).take 8) 23500 33 2 5 vL25_128 = vL25_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_120 : Nodes.pack (L.drop 120) 23500 33 2 5 0 = vL25_120 :=
  Nodes.suffix (start := 120) (count := 8) qL25_128 pL25_120

private noncomputable def vL25_112 : Nat :=
  fastBlock! L 23500 33 2 5 112 8 vL25_120

private theorem pL25_112 :
    Nodes.pack ((L.drop 112).take 8) 23500 33 2 5 vL25_120 = vL25_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_112 : Nodes.pack (L.drop 112) 23500 33 2 5 0 = vL25_112 :=
  Nodes.suffix (start := 112) (count := 8) qL25_120 pL25_112

private noncomputable def vL25_104 : Nat :=
  fastBlock! L 23500 33 2 5 104 8 vL25_112

private theorem pL25_104 :
    Nodes.pack ((L.drop 104).take 8) 23500 33 2 5 vL25_112 = vL25_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_104 : Nodes.pack (L.drop 104) 23500 33 2 5 0 = vL25_104 :=
  Nodes.suffix (start := 104) (count := 8) qL25_112 pL25_104

private noncomputable def vL25_96 : Nat :=
  fastBlock! L 23500 33 2 5 96 8 vL25_104

private theorem pL25_96 :
    Nodes.pack ((L.drop 96).take 8) 23500 33 2 5 vL25_104 = vL25_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_96 : Nodes.pack (L.drop 96) 23500 33 2 5 0 = vL25_96 :=
  Nodes.suffix (start := 96) (count := 8) qL25_104 pL25_96

private noncomputable def vL25_88 : Nat :=
  fastBlock! L 23500 33 2 5 88 8 vL25_96

private theorem pL25_88 :
    Nodes.pack ((L.drop 88).take 8) 23500 33 2 5 vL25_96 = vL25_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_88 : Nodes.pack (L.drop 88) 23500 33 2 5 0 = vL25_88 :=
  Nodes.suffix (start := 88) (count := 8) qL25_96 pL25_88

private noncomputable def vL25_80 : Nat :=
  fastBlock! L 23500 33 2 5 80 8 vL25_88

private theorem pL25_80 :
    Nodes.pack ((L.drop 80).take 8) 23500 33 2 5 vL25_88 = vL25_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_80 : Nodes.pack (L.drop 80) 23500 33 2 5 0 = vL25_80 :=
  Nodes.suffix (start := 80) (count := 8) qL25_88 pL25_80

private noncomputable def vL25_72 : Nat :=
  fastBlock! L 23500 33 2 5 72 8 vL25_80

private theorem pL25_72 :
    Nodes.pack ((L.drop 72).take 8) 23500 33 2 5 vL25_80 = vL25_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_72 : Nodes.pack (L.drop 72) 23500 33 2 5 0 = vL25_72 :=
  Nodes.suffix (start := 72) (count := 8) qL25_80 pL25_72

private noncomputable def vL25_64 : Nat :=
  fastBlock! L 23500 33 2 5 64 8 vL25_72

private theorem pL25_64 :
    Nodes.pack ((L.drop 64).take 8) 23500 33 2 5 vL25_72 = vL25_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_64 : Nodes.pack (L.drop 64) 23500 33 2 5 0 = vL25_64 :=
  Nodes.suffix (start := 64) (count := 8) qL25_72 pL25_64

private noncomputable def vL25_56 : Nat :=
  fastBlock! L 23500 33 2 5 56 8 vL25_64

private theorem pL25_56 :
    Nodes.pack ((L.drop 56).take 8) 23500 33 2 5 vL25_64 = vL25_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_56 : Nodes.pack (L.drop 56) 23500 33 2 5 0 = vL25_56 :=
  Nodes.suffix (start := 56) (count := 8) qL25_64 pL25_56

private noncomputable def vL25_48 : Nat :=
  fastBlock! L 23500 33 2 5 48 8 vL25_56

private theorem pL25_48 :
    Nodes.pack ((L.drop 48).take 8) 23500 33 2 5 vL25_56 = vL25_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_48 : Nodes.pack (L.drop 48) 23500 33 2 5 0 = vL25_48 :=
  Nodes.suffix (start := 48) (count := 8) qL25_56 pL25_48

private noncomputable def vL25_40 : Nat :=
  fastBlock! L 23500 33 2 5 40 8 vL25_48

private theorem pL25_40 :
    Nodes.pack ((L.drop 40).take 8) 23500 33 2 5 vL25_48 = vL25_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_40 : Nodes.pack (L.drop 40) 23500 33 2 5 0 = vL25_40 :=
  Nodes.suffix (start := 40) (count := 8) qL25_48 pL25_40

private noncomputable def vL25_32 : Nat :=
  fastBlock! L 23500 33 2 5 32 8 vL25_40

private theorem pL25_32 :
    Nodes.pack ((L.drop 32).take 8) 23500 33 2 5 vL25_40 = vL25_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_32 : Nodes.pack (L.drop 32) 23500 33 2 5 0 = vL25_32 :=
  Nodes.suffix (start := 32) (count := 8) qL25_40 pL25_32

private noncomputable def vL25_24 : Nat :=
  fastBlock! L 23500 33 2 5 24 8 vL25_32

private theorem pL25_24 :
    Nodes.pack ((L.drop 24).take 8) 23500 33 2 5 vL25_32 = vL25_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_24 : Nodes.pack (L.drop 24) 23500 33 2 5 0 = vL25_24 :=
  Nodes.suffix (start := 24) (count := 8) qL25_32 pL25_24

private noncomputable def vL25_16 : Nat :=
  fastBlock! L 23500 33 2 5 16 8 vL25_24

private theorem pL25_16 :
    Nodes.pack ((L.drop 16).take 8) 23500 33 2 5 vL25_24 = vL25_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_16 : Nodes.pack (L.drop 16) 23500 33 2 5 0 = vL25_16 :=
  Nodes.suffix (start := 16) (count := 8) qL25_24 pL25_16

private noncomputable def vL25_8 : Nat :=
  fastBlock! L 23500 33 2 5 8 8 vL25_16

private theorem pL25_8 :
    Nodes.pack ((L.drop 8).take 8) 23500 33 2 5 vL25_16 = vL25_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_8 : Nodes.pack (L.drop 8) 23500 33 2 5 0 = vL25_8 :=
  Nodes.suffix (start := 8) (count := 8) qL25_16 pL25_8

private noncomputable def vL25_0 : Nat :=
  fastBlock! L 23500 33 2 5 0 8 vL25_8

private theorem pL25_0 :
    Nodes.pack (L.take 8) 23500 33 2 5 vL25_8 = vL25_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_0 : Nodes.pack L 23500 33 2 5 0 = vL25_0 :=
  Nodes.first (count := 8) qL25_8 pL25_0

private noncomputable def vR25_232 : Nat :=
  fastBlock! R 23500 33 2 5 232 1 0

private theorem qR25_232 : Nodes.pack (R.drop 232) 23500 33 2 5 0 = vR25_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR25_224 : Nat :=
  fastBlock! R 23500 33 2 5 224 8 vR25_232

private theorem pR25_224 :
    Nodes.pack ((R.drop 224).take 8) 23500 33 2 5 vR25_232 = vR25_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_224 : Nodes.pack (R.drop 224) 23500 33 2 5 0 = vR25_224 :=
  Nodes.suffix (start := 224) (count := 8) qR25_232 pR25_224

private noncomputable def vR25_216 : Nat :=
  fastBlock! R 23500 33 2 5 216 8 vR25_224

private theorem pR25_216 :
    Nodes.pack ((R.drop 216).take 8) 23500 33 2 5 vR25_224 = vR25_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_216 : Nodes.pack (R.drop 216) 23500 33 2 5 0 = vR25_216 :=
  Nodes.suffix (start := 216) (count := 8) qR25_224 pR25_216

private noncomputable def vR25_208 : Nat :=
  fastBlock! R 23500 33 2 5 208 8 vR25_216

private theorem pR25_208 :
    Nodes.pack ((R.drop 208).take 8) 23500 33 2 5 vR25_216 = vR25_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_208 : Nodes.pack (R.drop 208) 23500 33 2 5 0 = vR25_208 :=
  Nodes.suffix (start := 208) (count := 8) qR25_216 pR25_208

private noncomputable def vR25_200 : Nat :=
  fastBlock! R 23500 33 2 5 200 8 vR25_208

private theorem pR25_200 :
    Nodes.pack ((R.drop 200).take 8) 23500 33 2 5 vR25_208 = vR25_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_200 : Nodes.pack (R.drop 200) 23500 33 2 5 0 = vR25_200 :=
  Nodes.suffix (start := 200) (count := 8) qR25_208 pR25_200

private noncomputable def vR25_192 : Nat :=
  fastBlock! R 23500 33 2 5 192 8 vR25_200

private theorem pR25_192 :
    Nodes.pack ((R.drop 192).take 8) 23500 33 2 5 vR25_200 = vR25_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_192 : Nodes.pack (R.drop 192) 23500 33 2 5 0 = vR25_192 :=
  Nodes.suffix (start := 192) (count := 8) qR25_200 pR25_192

private noncomputable def vR25_184 : Nat :=
  fastBlock! R 23500 33 2 5 184 8 vR25_192

private theorem pR25_184 :
    Nodes.pack ((R.drop 184).take 8) 23500 33 2 5 vR25_192 = vR25_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_184 : Nodes.pack (R.drop 184) 23500 33 2 5 0 = vR25_184 :=
  Nodes.suffix (start := 184) (count := 8) qR25_192 pR25_184

private noncomputable def vR25_176 : Nat :=
  fastBlock! R 23500 33 2 5 176 8 vR25_184

private theorem pR25_176 :
    Nodes.pack ((R.drop 176).take 8) 23500 33 2 5 vR25_184 = vR25_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_176 : Nodes.pack (R.drop 176) 23500 33 2 5 0 = vR25_176 :=
  Nodes.suffix (start := 176) (count := 8) qR25_184 pR25_176

private noncomputable def vR25_168 : Nat :=
  fastBlock! R 23500 33 2 5 168 8 vR25_176

private theorem pR25_168 :
    Nodes.pack ((R.drop 168).take 8) 23500 33 2 5 vR25_176 = vR25_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_168 : Nodes.pack (R.drop 168) 23500 33 2 5 0 = vR25_168 :=
  Nodes.suffix (start := 168) (count := 8) qR25_176 pR25_168

private noncomputable def vR25_160 : Nat :=
  fastBlock! R 23500 33 2 5 160 8 vR25_168

private theorem pR25_160 :
    Nodes.pack ((R.drop 160).take 8) 23500 33 2 5 vR25_168 = vR25_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_160 : Nodes.pack (R.drop 160) 23500 33 2 5 0 = vR25_160 :=
  Nodes.suffix (start := 160) (count := 8) qR25_168 pR25_160

private noncomputable def vR25_152 : Nat :=
  fastBlock! R 23500 33 2 5 152 8 vR25_160

private theorem pR25_152 :
    Nodes.pack ((R.drop 152).take 8) 23500 33 2 5 vR25_160 = vR25_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_152 : Nodes.pack (R.drop 152) 23500 33 2 5 0 = vR25_152 :=
  Nodes.suffix (start := 152) (count := 8) qR25_160 pR25_152

private noncomputable def vR25_144 : Nat :=
  fastBlock! R 23500 33 2 5 144 8 vR25_152

private theorem pR25_144 :
    Nodes.pack ((R.drop 144).take 8) 23500 33 2 5 vR25_152 = vR25_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_144 : Nodes.pack (R.drop 144) 23500 33 2 5 0 = vR25_144 :=
  Nodes.suffix (start := 144) (count := 8) qR25_152 pR25_144

private noncomputable def vR25_136 : Nat :=
  fastBlock! R 23500 33 2 5 136 8 vR25_144

private theorem pR25_136 :
    Nodes.pack ((R.drop 136).take 8) 23500 33 2 5 vR25_144 = vR25_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_136 : Nodes.pack (R.drop 136) 23500 33 2 5 0 = vR25_136 :=
  Nodes.suffix (start := 136) (count := 8) qR25_144 pR25_136

private noncomputable def vR25_128 : Nat :=
  fastBlock! R 23500 33 2 5 128 8 vR25_136

private theorem pR25_128 :
    Nodes.pack ((R.drop 128).take 8) 23500 33 2 5 vR25_136 = vR25_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_128 : Nodes.pack (R.drop 128) 23500 33 2 5 0 = vR25_128 :=
  Nodes.suffix (start := 128) (count := 8) qR25_136 pR25_128

private noncomputable def vR25_120 : Nat :=
  fastBlock! R 23500 33 2 5 120 8 vR25_128

private theorem pR25_120 :
    Nodes.pack ((R.drop 120).take 8) 23500 33 2 5 vR25_128 = vR25_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_120 : Nodes.pack (R.drop 120) 23500 33 2 5 0 = vR25_120 :=
  Nodes.suffix (start := 120) (count := 8) qR25_128 pR25_120

private noncomputable def vR25_112 : Nat :=
  fastBlock! R 23500 33 2 5 112 8 vR25_120

private theorem pR25_112 :
    Nodes.pack ((R.drop 112).take 8) 23500 33 2 5 vR25_120 = vR25_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_112 : Nodes.pack (R.drop 112) 23500 33 2 5 0 = vR25_112 :=
  Nodes.suffix (start := 112) (count := 8) qR25_120 pR25_112

private noncomputable def vR25_104 : Nat :=
  fastBlock! R 23500 33 2 5 104 8 vR25_112

private theorem pR25_104 :
    Nodes.pack ((R.drop 104).take 8) 23500 33 2 5 vR25_112 = vR25_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_104 : Nodes.pack (R.drop 104) 23500 33 2 5 0 = vR25_104 :=
  Nodes.suffix (start := 104) (count := 8) qR25_112 pR25_104

private noncomputable def vR25_96 : Nat :=
  fastBlock! R 23500 33 2 5 96 8 vR25_104

private theorem pR25_96 :
    Nodes.pack ((R.drop 96).take 8) 23500 33 2 5 vR25_104 = vR25_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_96 : Nodes.pack (R.drop 96) 23500 33 2 5 0 = vR25_96 :=
  Nodes.suffix (start := 96) (count := 8) qR25_104 pR25_96

private noncomputable def vR25_88 : Nat :=
  fastBlock! R 23500 33 2 5 88 8 vR25_96

private theorem pR25_88 :
    Nodes.pack ((R.drop 88).take 8) 23500 33 2 5 vR25_96 = vR25_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_88 : Nodes.pack (R.drop 88) 23500 33 2 5 0 = vR25_88 :=
  Nodes.suffix (start := 88) (count := 8) qR25_96 pR25_88

private noncomputable def vR25_80 : Nat :=
  fastBlock! R 23500 33 2 5 80 8 vR25_88

private theorem pR25_80 :
    Nodes.pack ((R.drop 80).take 8) 23500 33 2 5 vR25_88 = vR25_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_80 : Nodes.pack (R.drop 80) 23500 33 2 5 0 = vR25_80 :=
  Nodes.suffix (start := 80) (count := 8) qR25_88 pR25_80

private noncomputable def vR25_72 : Nat :=
  fastBlock! R 23500 33 2 5 72 8 vR25_80

private theorem pR25_72 :
    Nodes.pack ((R.drop 72).take 8) 23500 33 2 5 vR25_80 = vR25_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_72 : Nodes.pack (R.drop 72) 23500 33 2 5 0 = vR25_72 :=
  Nodes.suffix (start := 72) (count := 8) qR25_80 pR25_72

private noncomputable def vR25_64 : Nat :=
  fastBlock! R 23500 33 2 5 64 8 vR25_72

private theorem pR25_64 :
    Nodes.pack ((R.drop 64).take 8) 23500 33 2 5 vR25_72 = vR25_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_64 : Nodes.pack (R.drop 64) 23500 33 2 5 0 = vR25_64 :=
  Nodes.suffix (start := 64) (count := 8) qR25_72 pR25_64

private noncomputable def vR25_56 : Nat :=
  fastBlock! R 23500 33 2 5 56 8 vR25_64

private theorem pR25_56 :
    Nodes.pack ((R.drop 56).take 8) 23500 33 2 5 vR25_64 = vR25_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_56 : Nodes.pack (R.drop 56) 23500 33 2 5 0 = vR25_56 :=
  Nodes.suffix (start := 56) (count := 8) qR25_64 pR25_56

private noncomputable def vR25_48 : Nat :=
  fastBlock! R 23500 33 2 5 48 8 vR25_56

private theorem pR25_48 :
    Nodes.pack ((R.drop 48).take 8) 23500 33 2 5 vR25_56 = vR25_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_48 : Nodes.pack (R.drop 48) 23500 33 2 5 0 = vR25_48 :=
  Nodes.suffix (start := 48) (count := 8) qR25_56 pR25_48

private noncomputable def vR25_40 : Nat :=
  fastBlock! R 23500 33 2 5 40 8 vR25_48

private theorem pR25_40 :
    Nodes.pack ((R.drop 40).take 8) 23500 33 2 5 vR25_48 = vR25_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_40 : Nodes.pack (R.drop 40) 23500 33 2 5 0 = vR25_40 :=
  Nodes.suffix (start := 40) (count := 8) qR25_48 pR25_40

private noncomputable def vR25_32 : Nat :=
  fastBlock! R 23500 33 2 5 32 8 vR25_40

private theorem pR25_32 :
    Nodes.pack ((R.drop 32).take 8) 23500 33 2 5 vR25_40 = vR25_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_32 : Nodes.pack (R.drop 32) 23500 33 2 5 0 = vR25_32 :=
  Nodes.suffix (start := 32) (count := 8) qR25_40 pR25_32

private noncomputable def vR25_24 : Nat :=
  fastBlock! R 23500 33 2 5 24 8 vR25_32

private theorem pR25_24 :
    Nodes.pack ((R.drop 24).take 8) 23500 33 2 5 vR25_32 = vR25_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_24 : Nodes.pack (R.drop 24) 23500 33 2 5 0 = vR25_24 :=
  Nodes.suffix (start := 24) (count := 8) qR25_32 pR25_24

private noncomputable def vR25_16 : Nat :=
  fastBlock! R 23500 33 2 5 16 8 vR25_24

private theorem pR25_16 :
    Nodes.pack ((R.drop 16).take 8) 23500 33 2 5 vR25_24 = vR25_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_16 : Nodes.pack (R.drop 16) 23500 33 2 5 0 = vR25_16 :=
  Nodes.suffix (start := 16) (count := 8) qR25_24 pR25_16

private noncomputable def vR25_8 : Nat :=
  fastBlock! R 23500 33 2 5 8 8 vR25_16

private theorem pR25_8 :
    Nodes.pack ((R.drop 8).take 8) 23500 33 2 5 vR25_16 = vR25_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_8 : Nodes.pack (R.drop 8) 23500 33 2 5 0 = vR25_8 :=
  Nodes.suffix (start := 8) (count := 8) qR25_16 pR25_8

private noncomputable def vR25_0 : Nat :=
  fastBlock! R 23500 33 2 5 0 8 vR25_8

private theorem pR25_0 :
    Nodes.pack (R.take 8) 23500 33 2 5 vR25_8 = vR25_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_0 : Nodes.pack R 23500 33 2 5 0 = vR25_0 :=
  Nodes.first (count := 8) qR25_8 pR25_0

theorem verifyA25 : Nodes.widePack L 23500 33 2 5 0 = Nodes.widePack R 23500 33 2 5 0 := by
  exact (Nodes.widePack_eq L 23500 33 2 5 0).trans
    (qL25_0.trans ((show vL25_0 = vR25_0 from rfl).trans
      (qR25_0.symm.trans (Nodes.widePack_eq R 23500 33 2 5 0).symm)))

end Erdos699.Peaks.Eight.Ord0143.P232
