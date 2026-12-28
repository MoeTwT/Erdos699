module

public import Erdos699.EightOrd0162Poly188AData

/-!
# Smaller Taylor checks for first coordinate 3, form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL33_180 : Nat :=
  fastBlock! L 11946 16 3 3 180 9 0

private theorem qL33_180 : Nodes.pack (L.drop 180) 11946 16 3 3 0 = vL33_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL33_168 : Nat :=
  fastBlock! L 11946 16 3 3 168 12 vL33_180

private theorem pL33_168 :
    Nodes.pack ((L.drop 168).take 12) 11946 16 3 3 vL33_180 = vL33_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_168 : Nodes.pack (L.drop 168) 11946 16 3 3 0 = vL33_168 :=
  Nodes.suffix (start := 168) (count := 12) qL33_180 pL33_168

private noncomputable def vL33_156 : Nat :=
  fastBlock! L 11946 16 3 3 156 12 vL33_168

private theorem pL33_156 :
    Nodes.pack ((L.drop 156).take 12) 11946 16 3 3 vL33_168 = vL33_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_156 : Nodes.pack (L.drop 156) 11946 16 3 3 0 = vL33_156 :=
  Nodes.suffix (start := 156) (count := 12) qL33_168 pL33_156

private noncomputable def vL33_144 : Nat :=
  fastBlock! L 11946 16 3 3 144 12 vL33_156

private theorem pL33_144 :
    Nodes.pack ((L.drop 144).take 12) 11946 16 3 3 vL33_156 = vL33_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_144 : Nodes.pack (L.drop 144) 11946 16 3 3 0 = vL33_144 :=
  Nodes.suffix (start := 144) (count := 12) qL33_156 pL33_144

private noncomputable def vL33_132 : Nat :=
  fastBlock! L 11946 16 3 3 132 12 vL33_144

private theorem pL33_132 :
    Nodes.pack ((L.drop 132).take 12) 11946 16 3 3 vL33_144 = vL33_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_132 : Nodes.pack (L.drop 132) 11946 16 3 3 0 = vL33_132 :=
  Nodes.suffix (start := 132) (count := 12) qL33_144 pL33_132

private noncomputable def vL33_120 : Nat :=
  fastBlock! L 11946 16 3 3 120 12 vL33_132

private theorem pL33_120 :
    Nodes.pack ((L.drop 120).take 12) 11946 16 3 3 vL33_132 = vL33_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_120 : Nodes.pack (L.drop 120) 11946 16 3 3 0 = vL33_120 :=
  Nodes.suffix (start := 120) (count := 12) qL33_132 pL33_120

private noncomputable def vL33_108 : Nat :=
  fastBlock! L 11946 16 3 3 108 12 vL33_120

private theorem pL33_108 :
    Nodes.pack ((L.drop 108).take 12) 11946 16 3 3 vL33_120 = vL33_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_108 : Nodes.pack (L.drop 108) 11946 16 3 3 0 = vL33_108 :=
  Nodes.suffix (start := 108) (count := 12) qL33_120 pL33_108

private noncomputable def vL33_96 : Nat :=
  fastBlock! L 11946 16 3 3 96 12 vL33_108

private theorem pL33_96 :
    Nodes.pack ((L.drop 96).take 12) 11946 16 3 3 vL33_108 = vL33_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_96 : Nodes.pack (L.drop 96) 11946 16 3 3 0 = vL33_96 :=
  Nodes.suffix (start := 96) (count := 12) qL33_108 pL33_96

private noncomputable def vL33_84 : Nat :=
  fastBlock! L 11946 16 3 3 84 12 vL33_96

private theorem pL33_84 :
    Nodes.pack ((L.drop 84).take 12) 11946 16 3 3 vL33_96 = vL33_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_84 : Nodes.pack (L.drop 84) 11946 16 3 3 0 = vL33_84 :=
  Nodes.suffix (start := 84) (count := 12) qL33_96 pL33_84

private noncomputable def vL33_72 : Nat :=
  fastBlock! L 11946 16 3 3 72 12 vL33_84

private theorem pL33_72 :
    Nodes.pack ((L.drop 72).take 12) 11946 16 3 3 vL33_84 = vL33_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_72 : Nodes.pack (L.drop 72) 11946 16 3 3 0 = vL33_72 :=
  Nodes.suffix (start := 72) (count := 12) qL33_84 pL33_72

private noncomputable def vL33_60 : Nat :=
  fastBlock! L 11946 16 3 3 60 12 vL33_72

private theorem pL33_60 :
    Nodes.pack ((L.drop 60).take 12) 11946 16 3 3 vL33_72 = vL33_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_60 : Nodes.pack (L.drop 60) 11946 16 3 3 0 = vL33_60 :=
  Nodes.suffix (start := 60) (count := 12) qL33_72 pL33_60

private noncomputable def vL33_48 : Nat :=
  fastBlock! L 11946 16 3 3 48 12 vL33_60

private theorem pL33_48 :
    Nodes.pack ((L.drop 48).take 12) 11946 16 3 3 vL33_60 = vL33_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_48 : Nodes.pack (L.drop 48) 11946 16 3 3 0 = vL33_48 :=
  Nodes.suffix (start := 48) (count := 12) qL33_60 pL33_48

private noncomputable def vL33_36 : Nat :=
  fastBlock! L 11946 16 3 3 36 12 vL33_48

private theorem pL33_36 :
    Nodes.pack ((L.drop 36).take 12) 11946 16 3 3 vL33_48 = vL33_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_36 : Nodes.pack (L.drop 36) 11946 16 3 3 0 = vL33_36 :=
  Nodes.suffix (start := 36) (count := 12) qL33_48 pL33_36

private noncomputable def vL33_24 : Nat :=
  fastBlock! L 11946 16 3 3 24 12 vL33_36

private theorem pL33_24 :
    Nodes.pack ((L.drop 24).take 12) 11946 16 3 3 vL33_36 = vL33_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_24 : Nodes.pack (L.drop 24) 11946 16 3 3 0 = vL33_24 :=
  Nodes.suffix (start := 24) (count := 12) qL33_36 pL33_24

private noncomputable def vL33_12 : Nat :=
  fastBlock! L 11946 16 3 3 12 12 vL33_24

private theorem pL33_12 :
    Nodes.pack ((L.drop 12).take 12) 11946 16 3 3 vL33_24 = vL33_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_12 : Nodes.pack (L.drop 12) 11946 16 3 3 0 = vL33_12 :=
  Nodes.suffix (start := 12) (count := 12) qL33_24 pL33_12

private noncomputable def vL33_0 : Nat :=
  fastBlock! L 11946 16 3 3 0 12 vL33_12

private theorem pL33_0 :
    Nodes.pack (L.take 12) 11946 16 3 3 vL33_12 = vL33_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL33_0 : Nodes.pack L 11946 16 3 3 0 = vL33_0 :=
  Nodes.first (count := 12) qL33_12 pL33_0

private noncomputable def vR33_180 : Nat :=
  fastBlock! R 11946 16 3 3 180 9 0

private theorem qR33_180 : Nodes.pack (R.drop 180) 11946 16 3 3 0 = vR33_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR33_168 : Nat :=
  fastBlock! R 11946 16 3 3 168 12 vR33_180

private theorem pR33_168 :
    Nodes.pack ((R.drop 168).take 12) 11946 16 3 3 vR33_180 = vR33_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_168 : Nodes.pack (R.drop 168) 11946 16 3 3 0 = vR33_168 :=
  Nodes.suffix (start := 168) (count := 12) qR33_180 pR33_168

private noncomputable def vR33_156 : Nat :=
  fastBlock! R 11946 16 3 3 156 12 vR33_168

private theorem pR33_156 :
    Nodes.pack ((R.drop 156).take 12) 11946 16 3 3 vR33_168 = vR33_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_156 : Nodes.pack (R.drop 156) 11946 16 3 3 0 = vR33_156 :=
  Nodes.suffix (start := 156) (count := 12) qR33_168 pR33_156

private noncomputable def vR33_144 : Nat :=
  fastBlock! R 11946 16 3 3 144 12 vR33_156

private theorem pR33_144 :
    Nodes.pack ((R.drop 144).take 12) 11946 16 3 3 vR33_156 = vR33_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_144 : Nodes.pack (R.drop 144) 11946 16 3 3 0 = vR33_144 :=
  Nodes.suffix (start := 144) (count := 12) qR33_156 pR33_144

private noncomputable def vR33_132 : Nat :=
  fastBlock! R 11946 16 3 3 132 12 vR33_144

private theorem pR33_132 :
    Nodes.pack ((R.drop 132).take 12) 11946 16 3 3 vR33_144 = vR33_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_132 : Nodes.pack (R.drop 132) 11946 16 3 3 0 = vR33_132 :=
  Nodes.suffix (start := 132) (count := 12) qR33_144 pR33_132

private noncomputable def vR33_120 : Nat :=
  fastBlock! R 11946 16 3 3 120 12 vR33_132

private theorem pR33_120 :
    Nodes.pack ((R.drop 120).take 12) 11946 16 3 3 vR33_132 = vR33_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_120 : Nodes.pack (R.drop 120) 11946 16 3 3 0 = vR33_120 :=
  Nodes.suffix (start := 120) (count := 12) qR33_132 pR33_120

private noncomputable def vR33_108 : Nat :=
  fastBlock! R 11946 16 3 3 108 12 vR33_120

private theorem pR33_108 :
    Nodes.pack ((R.drop 108).take 12) 11946 16 3 3 vR33_120 = vR33_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_108 : Nodes.pack (R.drop 108) 11946 16 3 3 0 = vR33_108 :=
  Nodes.suffix (start := 108) (count := 12) qR33_120 pR33_108

private noncomputable def vR33_96 : Nat :=
  fastBlock! R 11946 16 3 3 96 12 vR33_108

private theorem pR33_96 :
    Nodes.pack ((R.drop 96).take 12) 11946 16 3 3 vR33_108 = vR33_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_96 : Nodes.pack (R.drop 96) 11946 16 3 3 0 = vR33_96 :=
  Nodes.suffix (start := 96) (count := 12) qR33_108 pR33_96

private noncomputable def vR33_84 : Nat :=
  fastBlock! R 11946 16 3 3 84 12 vR33_96

private theorem pR33_84 :
    Nodes.pack ((R.drop 84).take 12) 11946 16 3 3 vR33_96 = vR33_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_84 : Nodes.pack (R.drop 84) 11946 16 3 3 0 = vR33_84 :=
  Nodes.suffix (start := 84) (count := 12) qR33_96 pR33_84

private noncomputable def vR33_72 : Nat :=
  fastBlock! R 11946 16 3 3 72 12 vR33_84

private theorem pR33_72 :
    Nodes.pack ((R.drop 72).take 12) 11946 16 3 3 vR33_84 = vR33_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_72 : Nodes.pack (R.drop 72) 11946 16 3 3 0 = vR33_72 :=
  Nodes.suffix (start := 72) (count := 12) qR33_84 pR33_72

private noncomputable def vR33_60 : Nat :=
  fastBlock! R 11946 16 3 3 60 12 vR33_72

private theorem pR33_60 :
    Nodes.pack ((R.drop 60).take 12) 11946 16 3 3 vR33_72 = vR33_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_60 : Nodes.pack (R.drop 60) 11946 16 3 3 0 = vR33_60 :=
  Nodes.suffix (start := 60) (count := 12) qR33_72 pR33_60

private noncomputable def vR33_48 : Nat :=
  fastBlock! R 11946 16 3 3 48 12 vR33_60

private theorem pR33_48 :
    Nodes.pack ((R.drop 48).take 12) 11946 16 3 3 vR33_60 = vR33_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_48 : Nodes.pack (R.drop 48) 11946 16 3 3 0 = vR33_48 :=
  Nodes.suffix (start := 48) (count := 12) qR33_60 pR33_48

private noncomputable def vR33_36 : Nat :=
  fastBlock! R 11946 16 3 3 36 12 vR33_48

private theorem pR33_36 :
    Nodes.pack ((R.drop 36).take 12) 11946 16 3 3 vR33_48 = vR33_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_36 : Nodes.pack (R.drop 36) 11946 16 3 3 0 = vR33_36 :=
  Nodes.suffix (start := 36) (count := 12) qR33_48 pR33_36

private noncomputable def vR33_24 : Nat :=
  fastBlock! R 11946 16 3 3 24 12 vR33_36

private theorem pR33_24 :
    Nodes.pack ((R.drop 24).take 12) 11946 16 3 3 vR33_36 = vR33_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_24 : Nodes.pack (R.drop 24) 11946 16 3 3 0 = vR33_24 :=
  Nodes.suffix (start := 24) (count := 12) qR33_36 pR33_24

private noncomputable def vR33_12 : Nat :=
  fastBlock! R 11946 16 3 3 12 12 vR33_24

private theorem pR33_12 :
    Nodes.pack ((R.drop 12).take 12) 11946 16 3 3 vR33_24 = vR33_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_12 : Nodes.pack (R.drop 12) 11946 16 3 3 0 = vR33_12 :=
  Nodes.suffix (start := 12) (count := 12) qR33_24 pR33_12

private noncomputable def vR33_0 : Nat :=
  fastBlock! R 11946 16 3 3 0 12 vR33_12

private theorem pR33_0 :
    Nodes.pack (R.take 12) 11946 16 3 3 vR33_12 = vR33_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR33_0 : Nodes.pack R 11946 16 3 3 0 = vR33_0 :=
  Nodes.first (count := 12) qR33_12 pR33_0

theorem verifyA33 : Nodes.widePack L 11946 16 3 3 0 = Nodes.widePack R 11946 16 3 3 0 := by
  exact (Nodes.widePack_eq L 11946 16 3 3 0).trans
    (qL33_0.trans ((show vL33_0 = vR33_0 from rfl).trans
      (qR33_0.symm.trans (Nodes.widePack_eq R 11946 16 3 3 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
