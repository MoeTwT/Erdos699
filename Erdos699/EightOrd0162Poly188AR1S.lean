module

public import Erdos699.EightOrd0162Poly188AData

/-!
# Smaller Taylor checks for first coordinate 1, form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL16_180 : Nat :=
  fastBlock! L 11946 8 1 6 180 9 0

private theorem qL16_180 : Nodes.pack (L.drop 180) 11946 8 1 6 0 = vL16_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL16_168 : Nat :=
  fastBlock! L 11946 8 1 6 168 12 vL16_180

private theorem pL16_168 :
    Nodes.pack ((L.drop 168).take 12) 11946 8 1 6 vL16_180 = vL16_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_168 : Nodes.pack (L.drop 168) 11946 8 1 6 0 = vL16_168 :=
  Nodes.suffix (start := 168) (count := 12) qL16_180 pL16_168

private noncomputable def vL16_156 : Nat :=
  fastBlock! L 11946 8 1 6 156 12 vL16_168

private theorem pL16_156 :
    Nodes.pack ((L.drop 156).take 12) 11946 8 1 6 vL16_168 = vL16_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_156 : Nodes.pack (L.drop 156) 11946 8 1 6 0 = vL16_156 :=
  Nodes.suffix (start := 156) (count := 12) qL16_168 pL16_156

private noncomputable def vL16_144 : Nat :=
  fastBlock! L 11946 8 1 6 144 12 vL16_156

private theorem pL16_144 :
    Nodes.pack ((L.drop 144).take 12) 11946 8 1 6 vL16_156 = vL16_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_144 : Nodes.pack (L.drop 144) 11946 8 1 6 0 = vL16_144 :=
  Nodes.suffix (start := 144) (count := 12) qL16_156 pL16_144

private noncomputable def vL16_132 : Nat :=
  fastBlock! L 11946 8 1 6 132 12 vL16_144

private theorem pL16_132 :
    Nodes.pack ((L.drop 132).take 12) 11946 8 1 6 vL16_144 = vL16_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_132 : Nodes.pack (L.drop 132) 11946 8 1 6 0 = vL16_132 :=
  Nodes.suffix (start := 132) (count := 12) qL16_144 pL16_132

private noncomputable def vL16_120 : Nat :=
  fastBlock! L 11946 8 1 6 120 12 vL16_132

private theorem pL16_120 :
    Nodes.pack ((L.drop 120).take 12) 11946 8 1 6 vL16_132 = vL16_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_120 : Nodes.pack (L.drop 120) 11946 8 1 6 0 = vL16_120 :=
  Nodes.suffix (start := 120) (count := 12) qL16_132 pL16_120

private noncomputable def vL16_108 : Nat :=
  fastBlock! L 11946 8 1 6 108 12 vL16_120

private theorem pL16_108 :
    Nodes.pack ((L.drop 108).take 12) 11946 8 1 6 vL16_120 = vL16_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_108 : Nodes.pack (L.drop 108) 11946 8 1 6 0 = vL16_108 :=
  Nodes.suffix (start := 108) (count := 12) qL16_120 pL16_108

private noncomputable def vL16_96 : Nat :=
  fastBlock! L 11946 8 1 6 96 12 vL16_108

private theorem pL16_96 :
    Nodes.pack ((L.drop 96).take 12) 11946 8 1 6 vL16_108 = vL16_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_96 : Nodes.pack (L.drop 96) 11946 8 1 6 0 = vL16_96 :=
  Nodes.suffix (start := 96) (count := 12) qL16_108 pL16_96

private noncomputable def vL16_84 : Nat :=
  fastBlock! L 11946 8 1 6 84 12 vL16_96

private theorem pL16_84 :
    Nodes.pack ((L.drop 84).take 12) 11946 8 1 6 vL16_96 = vL16_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_84 : Nodes.pack (L.drop 84) 11946 8 1 6 0 = vL16_84 :=
  Nodes.suffix (start := 84) (count := 12) qL16_96 pL16_84

private noncomputable def vL16_72 : Nat :=
  fastBlock! L 11946 8 1 6 72 12 vL16_84

private theorem pL16_72 :
    Nodes.pack ((L.drop 72).take 12) 11946 8 1 6 vL16_84 = vL16_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_72 : Nodes.pack (L.drop 72) 11946 8 1 6 0 = vL16_72 :=
  Nodes.suffix (start := 72) (count := 12) qL16_84 pL16_72

private noncomputable def vL16_60 : Nat :=
  fastBlock! L 11946 8 1 6 60 12 vL16_72

private theorem pL16_60 :
    Nodes.pack ((L.drop 60).take 12) 11946 8 1 6 vL16_72 = vL16_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_60 : Nodes.pack (L.drop 60) 11946 8 1 6 0 = vL16_60 :=
  Nodes.suffix (start := 60) (count := 12) qL16_72 pL16_60

private noncomputable def vL16_48 : Nat :=
  fastBlock! L 11946 8 1 6 48 12 vL16_60

private theorem pL16_48 :
    Nodes.pack ((L.drop 48).take 12) 11946 8 1 6 vL16_60 = vL16_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_48 : Nodes.pack (L.drop 48) 11946 8 1 6 0 = vL16_48 :=
  Nodes.suffix (start := 48) (count := 12) qL16_60 pL16_48

private noncomputable def vL16_36 : Nat :=
  fastBlock! L 11946 8 1 6 36 12 vL16_48

private theorem pL16_36 :
    Nodes.pack ((L.drop 36).take 12) 11946 8 1 6 vL16_48 = vL16_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_36 : Nodes.pack (L.drop 36) 11946 8 1 6 0 = vL16_36 :=
  Nodes.suffix (start := 36) (count := 12) qL16_48 pL16_36

private noncomputable def vL16_24 : Nat :=
  fastBlock! L 11946 8 1 6 24 12 vL16_36

private theorem pL16_24 :
    Nodes.pack ((L.drop 24).take 12) 11946 8 1 6 vL16_36 = vL16_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_24 : Nodes.pack (L.drop 24) 11946 8 1 6 0 = vL16_24 :=
  Nodes.suffix (start := 24) (count := 12) qL16_36 pL16_24

private noncomputable def vL16_12 : Nat :=
  fastBlock! L 11946 8 1 6 12 12 vL16_24

private theorem pL16_12 :
    Nodes.pack ((L.drop 12).take 12) 11946 8 1 6 vL16_24 = vL16_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_12 : Nodes.pack (L.drop 12) 11946 8 1 6 0 = vL16_12 :=
  Nodes.suffix (start := 12) (count := 12) qL16_24 pL16_12

private noncomputable def vL16_0 : Nat :=
  fastBlock! L 11946 8 1 6 0 12 vL16_12

private theorem pL16_0 :
    Nodes.pack (L.take 12) 11946 8 1 6 vL16_12 = vL16_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_0 : Nodes.pack L 11946 8 1 6 0 = vL16_0 :=
  Nodes.first (count := 12) qL16_12 pL16_0

private noncomputable def vR16_180 : Nat :=
  fastBlock! R 11946 8 1 6 180 9 0

private theorem qR16_180 : Nodes.pack (R.drop 180) 11946 8 1 6 0 = vR16_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR16_168 : Nat :=
  fastBlock! R 11946 8 1 6 168 12 vR16_180

private theorem pR16_168 :
    Nodes.pack ((R.drop 168).take 12) 11946 8 1 6 vR16_180 = vR16_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_168 : Nodes.pack (R.drop 168) 11946 8 1 6 0 = vR16_168 :=
  Nodes.suffix (start := 168) (count := 12) qR16_180 pR16_168

private noncomputable def vR16_156 : Nat :=
  fastBlock! R 11946 8 1 6 156 12 vR16_168

private theorem pR16_156 :
    Nodes.pack ((R.drop 156).take 12) 11946 8 1 6 vR16_168 = vR16_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_156 : Nodes.pack (R.drop 156) 11946 8 1 6 0 = vR16_156 :=
  Nodes.suffix (start := 156) (count := 12) qR16_168 pR16_156

private noncomputable def vR16_144 : Nat :=
  fastBlock! R 11946 8 1 6 144 12 vR16_156

private theorem pR16_144 :
    Nodes.pack ((R.drop 144).take 12) 11946 8 1 6 vR16_156 = vR16_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_144 : Nodes.pack (R.drop 144) 11946 8 1 6 0 = vR16_144 :=
  Nodes.suffix (start := 144) (count := 12) qR16_156 pR16_144

private noncomputable def vR16_132 : Nat :=
  fastBlock! R 11946 8 1 6 132 12 vR16_144

private theorem pR16_132 :
    Nodes.pack ((R.drop 132).take 12) 11946 8 1 6 vR16_144 = vR16_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_132 : Nodes.pack (R.drop 132) 11946 8 1 6 0 = vR16_132 :=
  Nodes.suffix (start := 132) (count := 12) qR16_144 pR16_132

private noncomputable def vR16_120 : Nat :=
  fastBlock! R 11946 8 1 6 120 12 vR16_132

private theorem pR16_120 :
    Nodes.pack ((R.drop 120).take 12) 11946 8 1 6 vR16_132 = vR16_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_120 : Nodes.pack (R.drop 120) 11946 8 1 6 0 = vR16_120 :=
  Nodes.suffix (start := 120) (count := 12) qR16_132 pR16_120

private noncomputable def vR16_108 : Nat :=
  fastBlock! R 11946 8 1 6 108 12 vR16_120

private theorem pR16_108 :
    Nodes.pack ((R.drop 108).take 12) 11946 8 1 6 vR16_120 = vR16_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_108 : Nodes.pack (R.drop 108) 11946 8 1 6 0 = vR16_108 :=
  Nodes.suffix (start := 108) (count := 12) qR16_120 pR16_108

private noncomputable def vR16_96 : Nat :=
  fastBlock! R 11946 8 1 6 96 12 vR16_108

private theorem pR16_96 :
    Nodes.pack ((R.drop 96).take 12) 11946 8 1 6 vR16_108 = vR16_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_96 : Nodes.pack (R.drop 96) 11946 8 1 6 0 = vR16_96 :=
  Nodes.suffix (start := 96) (count := 12) qR16_108 pR16_96

private noncomputable def vR16_84 : Nat :=
  fastBlock! R 11946 8 1 6 84 12 vR16_96

private theorem pR16_84 :
    Nodes.pack ((R.drop 84).take 12) 11946 8 1 6 vR16_96 = vR16_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_84 : Nodes.pack (R.drop 84) 11946 8 1 6 0 = vR16_84 :=
  Nodes.suffix (start := 84) (count := 12) qR16_96 pR16_84

private noncomputable def vR16_72 : Nat :=
  fastBlock! R 11946 8 1 6 72 12 vR16_84

private theorem pR16_72 :
    Nodes.pack ((R.drop 72).take 12) 11946 8 1 6 vR16_84 = vR16_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_72 : Nodes.pack (R.drop 72) 11946 8 1 6 0 = vR16_72 :=
  Nodes.suffix (start := 72) (count := 12) qR16_84 pR16_72

private noncomputable def vR16_60 : Nat :=
  fastBlock! R 11946 8 1 6 60 12 vR16_72

private theorem pR16_60 :
    Nodes.pack ((R.drop 60).take 12) 11946 8 1 6 vR16_72 = vR16_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_60 : Nodes.pack (R.drop 60) 11946 8 1 6 0 = vR16_60 :=
  Nodes.suffix (start := 60) (count := 12) qR16_72 pR16_60

private noncomputable def vR16_48 : Nat :=
  fastBlock! R 11946 8 1 6 48 12 vR16_60

private theorem pR16_48 :
    Nodes.pack ((R.drop 48).take 12) 11946 8 1 6 vR16_60 = vR16_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_48 : Nodes.pack (R.drop 48) 11946 8 1 6 0 = vR16_48 :=
  Nodes.suffix (start := 48) (count := 12) qR16_60 pR16_48

private noncomputable def vR16_36 : Nat :=
  fastBlock! R 11946 8 1 6 36 12 vR16_48

private theorem pR16_36 :
    Nodes.pack ((R.drop 36).take 12) 11946 8 1 6 vR16_48 = vR16_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_36 : Nodes.pack (R.drop 36) 11946 8 1 6 0 = vR16_36 :=
  Nodes.suffix (start := 36) (count := 12) qR16_48 pR16_36

private noncomputable def vR16_24 : Nat :=
  fastBlock! R 11946 8 1 6 24 12 vR16_36

private theorem pR16_24 :
    Nodes.pack ((R.drop 24).take 12) 11946 8 1 6 vR16_36 = vR16_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_24 : Nodes.pack (R.drop 24) 11946 8 1 6 0 = vR16_24 :=
  Nodes.suffix (start := 24) (count := 12) qR16_36 pR16_24

private noncomputable def vR16_12 : Nat :=
  fastBlock! R 11946 8 1 6 12 12 vR16_24

private theorem pR16_12 :
    Nodes.pack ((R.drop 12).take 12) 11946 8 1 6 vR16_24 = vR16_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_12 : Nodes.pack (R.drop 12) 11946 8 1 6 0 = vR16_12 :=
  Nodes.suffix (start := 12) (count := 12) qR16_24 pR16_12

private noncomputable def vR16_0 : Nat :=
  fastBlock! R 11946 8 1 6 0 12 vR16_12

private theorem pR16_0 :
    Nodes.pack (R.take 12) 11946 8 1 6 vR16_12 = vR16_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_0 : Nodes.pack R 11946 8 1 6 0 = vR16_0 :=
  Nodes.first (count := 12) qR16_12 pR16_0

theorem verifyA16 : Nodes.widePack L 11946 8 1 6 0 = Nodes.widePack R 11946 8 1 6 0 := by
  exact (Nodes.widePack_eq L 11946 8 1 6 0).trans
    (qL16_0.trans ((show vL16_0 = vR16_0 from rfl).trans
      (qR16_0.symm.trans (Nodes.widePack_eq R 11946 8 1 6 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
