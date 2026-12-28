module

public import Erdos699.EightOrd0162Poly188AData

/-!
# Smaller Taylor checks for first coordinate 2, form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL24_180 : Nat :=
  fastBlock! L 11946 20 2 4 180 9 0

private theorem qL24_180 : Nodes.pack (L.drop 180) 11946 20 2 4 0 = vL24_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL24_168 : Nat :=
  fastBlock! L 11946 20 2 4 168 12 vL24_180

private theorem pL24_168 :
    Nodes.pack ((L.drop 168).take 12) 11946 20 2 4 vL24_180 = vL24_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_168 : Nodes.pack (L.drop 168) 11946 20 2 4 0 = vL24_168 :=
  Nodes.suffix (start := 168) (count := 12) qL24_180 pL24_168

private noncomputable def vL24_156 : Nat :=
  fastBlock! L 11946 20 2 4 156 12 vL24_168

private theorem pL24_156 :
    Nodes.pack ((L.drop 156).take 12) 11946 20 2 4 vL24_168 = vL24_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_156 : Nodes.pack (L.drop 156) 11946 20 2 4 0 = vL24_156 :=
  Nodes.suffix (start := 156) (count := 12) qL24_168 pL24_156

private noncomputable def vL24_144 : Nat :=
  fastBlock! L 11946 20 2 4 144 12 vL24_156

private theorem pL24_144 :
    Nodes.pack ((L.drop 144).take 12) 11946 20 2 4 vL24_156 = vL24_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_144 : Nodes.pack (L.drop 144) 11946 20 2 4 0 = vL24_144 :=
  Nodes.suffix (start := 144) (count := 12) qL24_156 pL24_144

private noncomputable def vL24_132 : Nat :=
  fastBlock! L 11946 20 2 4 132 12 vL24_144

private theorem pL24_132 :
    Nodes.pack ((L.drop 132).take 12) 11946 20 2 4 vL24_144 = vL24_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_132 : Nodes.pack (L.drop 132) 11946 20 2 4 0 = vL24_132 :=
  Nodes.suffix (start := 132) (count := 12) qL24_144 pL24_132

private noncomputable def vL24_120 : Nat :=
  fastBlock! L 11946 20 2 4 120 12 vL24_132

private theorem pL24_120 :
    Nodes.pack ((L.drop 120).take 12) 11946 20 2 4 vL24_132 = vL24_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_120 : Nodes.pack (L.drop 120) 11946 20 2 4 0 = vL24_120 :=
  Nodes.suffix (start := 120) (count := 12) qL24_132 pL24_120

private noncomputable def vL24_108 : Nat :=
  fastBlock! L 11946 20 2 4 108 12 vL24_120

private theorem pL24_108 :
    Nodes.pack ((L.drop 108).take 12) 11946 20 2 4 vL24_120 = vL24_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_108 : Nodes.pack (L.drop 108) 11946 20 2 4 0 = vL24_108 :=
  Nodes.suffix (start := 108) (count := 12) qL24_120 pL24_108

private noncomputable def vL24_96 : Nat :=
  fastBlock! L 11946 20 2 4 96 12 vL24_108

private theorem pL24_96 :
    Nodes.pack ((L.drop 96).take 12) 11946 20 2 4 vL24_108 = vL24_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_96 : Nodes.pack (L.drop 96) 11946 20 2 4 0 = vL24_96 :=
  Nodes.suffix (start := 96) (count := 12) qL24_108 pL24_96

private noncomputable def vL24_84 : Nat :=
  fastBlock! L 11946 20 2 4 84 12 vL24_96

private theorem pL24_84 :
    Nodes.pack ((L.drop 84).take 12) 11946 20 2 4 vL24_96 = vL24_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_84 : Nodes.pack (L.drop 84) 11946 20 2 4 0 = vL24_84 :=
  Nodes.suffix (start := 84) (count := 12) qL24_96 pL24_84

private noncomputable def vL24_72 : Nat :=
  fastBlock! L 11946 20 2 4 72 12 vL24_84

private theorem pL24_72 :
    Nodes.pack ((L.drop 72).take 12) 11946 20 2 4 vL24_84 = vL24_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_72 : Nodes.pack (L.drop 72) 11946 20 2 4 0 = vL24_72 :=
  Nodes.suffix (start := 72) (count := 12) qL24_84 pL24_72

private noncomputable def vL24_60 : Nat :=
  fastBlock! L 11946 20 2 4 60 12 vL24_72

private theorem pL24_60 :
    Nodes.pack ((L.drop 60).take 12) 11946 20 2 4 vL24_72 = vL24_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_60 : Nodes.pack (L.drop 60) 11946 20 2 4 0 = vL24_60 :=
  Nodes.suffix (start := 60) (count := 12) qL24_72 pL24_60

private noncomputable def vL24_48 : Nat :=
  fastBlock! L 11946 20 2 4 48 12 vL24_60

private theorem pL24_48 :
    Nodes.pack ((L.drop 48).take 12) 11946 20 2 4 vL24_60 = vL24_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_48 : Nodes.pack (L.drop 48) 11946 20 2 4 0 = vL24_48 :=
  Nodes.suffix (start := 48) (count := 12) qL24_60 pL24_48

private noncomputable def vL24_36 : Nat :=
  fastBlock! L 11946 20 2 4 36 12 vL24_48

private theorem pL24_36 :
    Nodes.pack ((L.drop 36).take 12) 11946 20 2 4 vL24_48 = vL24_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_36 : Nodes.pack (L.drop 36) 11946 20 2 4 0 = vL24_36 :=
  Nodes.suffix (start := 36) (count := 12) qL24_48 pL24_36

private noncomputable def vL24_24 : Nat :=
  fastBlock! L 11946 20 2 4 24 12 vL24_36

private theorem pL24_24 :
    Nodes.pack ((L.drop 24).take 12) 11946 20 2 4 vL24_36 = vL24_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_24 : Nodes.pack (L.drop 24) 11946 20 2 4 0 = vL24_24 :=
  Nodes.suffix (start := 24) (count := 12) qL24_36 pL24_24

private noncomputable def vL24_12 : Nat :=
  fastBlock! L 11946 20 2 4 12 12 vL24_24

private theorem pL24_12 :
    Nodes.pack ((L.drop 12).take 12) 11946 20 2 4 vL24_24 = vL24_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_12 : Nodes.pack (L.drop 12) 11946 20 2 4 0 = vL24_12 :=
  Nodes.suffix (start := 12) (count := 12) qL24_24 pL24_12

private noncomputable def vL24_0 : Nat :=
  fastBlock! L 11946 20 2 4 0 12 vL24_12

private theorem pL24_0 :
    Nodes.pack (L.take 12) 11946 20 2 4 vL24_12 = vL24_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL24_0 : Nodes.pack L 11946 20 2 4 0 = vL24_0 :=
  Nodes.first (count := 12) qL24_12 pL24_0

private noncomputable def vR24_180 : Nat :=
  fastBlock! R 11946 20 2 4 180 9 0

private theorem qR24_180 : Nodes.pack (R.drop 180) 11946 20 2 4 0 = vR24_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR24_168 : Nat :=
  fastBlock! R 11946 20 2 4 168 12 vR24_180

private theorem pR24_168 :
    Nodes.pack ((R.drop 168).take 12) 11946 20 2 4 vR24_180 = vR24_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_168 : Nodes.pack (R.drop 168) 11946 20 2 4 0 = vR24_168 :=
  Nodes.suffix (start := 168) (count := 12) qR24_180 pR24_168

private noncomputable def vR24_156 : Nat :=
  fastBlock! R 11946 20 2 4 156 12 vR24_168

private theorem pR24_156 :
    Nodes.pack ((R.drop 156).take 12) 11946 20 2 4 vR24_168 = vR24_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_156 : Nodes.pack (R.drop 156) 11946 20 2 4 0 = vR24_156 :=
  Nodes.suffix (start := 156) (count := 12) qR24_168 pR24_156

private noncomputable def vR24_144 : Nat :=
  fastBlock! R 11946 20 2 4 144 12 vR24_156

private theorem pR24_144 :
    Nodes.pack ((R.drop 144).take 12) 11946 20 2 4 vR24_156 = vR24_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_144 : Nodes.pack (R.drop 144) 11946 20 2 4 0 = vR24_144 :=
  Nodes.suffix (start := 144) (count := 12) qR24_156 pR24_144

private noncomputable def vR24_132 : Nat :=
  fastBlock! R 11946 20 2 4 132 12 vR24_144

private theorem pR24_132 :
    Nodes.pack ((R.drop 132).take 12) 11946 20 2 4 vR24_144 = vR24_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_132 : Nodes.pack (R.drop 132) 11946 20 2 4 0 = vR24_132 :=
  Nodes.suffix (start := 132) (count := 12) qR24_144 pR24_132

private noncomputable def vR24_120 : Nat :=
  fastBlock! R 11946 20 2 4 120 12 vR24_132

private theorem pR24_120 :
    Nodes.pack ((R.drop 120).take 12) 11946 20 2 4 vR24_132 = vR24_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_120 : Nodes.pack (R.drop 120) 11946 20 2 4 0 = vR24_120 :=
  Nodes.suffix (start := 120) (count := 12) qR24_132 pR24_120

private noncomputable def vR24_108 : Nat :=
  fastBlock! R 11946 20 2 4 108 12 vR24_120

private theorem pR24_108 :
    Nodes.pack ((R.drop 108).take 12) 11946 20 2 4 vR24_120 = vR24_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_108 : Nodes.pack (R.drop 108) 11946 20 2 4 0 = vR24_108 :=
  Nodes.suffix (start := 108) (count := 12) qR24_120 pR24_108

private noncomputable def vR24_96 : Nat :=
  fastBlock! R 11946 20 2 4 96 12 vR24_108

private theorem pR24_96 :
    Nodes.pack ((R.drop 96).take 12) 11946 20 2 4 vR24_108 = vR24_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_96 : Nodes.pack (R.drop 96) 11946 20 2 4 0 = vR24_96 :=
  Nodes.suffix (start := 96) (count := 12) qR24_108 pR24_96

private noncomputable def vR24_84 : Nat :=
  fastBlock! R 11946 20 2 4 84 12 vR24_96

private theorem pR24_84 :
    Nodes.pack ((R.drop 84).take 12) 11946 20 2 4 vR24_96 = vR24_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_84 : Nodes.pack (R.drop 84) 11946 20 2 4 0 = vR24_84 :=
  Nodes.suffix (start := 84) (count := 12) qR24_96 pR24_84

private noncomputable def vR24_72 : Nat :=
  fastBlock! R 11946 20 2 4 72 12 vR24_84

private theorem pR24_72 :
    Nodes.pack ((R.drop 72).take 12) 11946 20 2 4 vR24_84 = vR24_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_72 : Nodes.pack (R.drop 72) 11946 20 2 4 0 = vR24_72 :=
  Nodes.suffix (start := 72) (count := 12) qR24_84 pR24_72

private noncomputable def vR24_60 : Nat :=
  fastBlock! R 11946 20 2 4 60 12 vR24_72

private theorem pR24_60 :
    Nodes.pack ((R.drop 60).take 12) 11946 20 2 4 vR24_72 = vR24_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_60 : Nodes.pack (R.drop 60) 11946 20 2 4 0 = vR24_60 :=
  Nodes.suffix (start := 60) (count := 12) qR24_72 pR24_60

private noncomputable def vR24_48 : Nat :=
  fastBlock! R 11946 20 2 4 48 12 vR24_60

private theorem pR24_48 :
    Nodes.pack ((R.drop 48).take 12) 11946 20 2 4 vR24_60 = vR24_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_48 : Nodes.pack (R.drop 48) 11946 20 2 4 0 = vR24_48 :=
  Nodes.suffix (start := 48) (count := 12) qR24_60 pR24_48

private noncomputable def vR24_36 : Nat :=
  fastBlock! R 11946 20 2 4 36 12 vR24_48

private theorem pR24_36 :
    Nodes.pack ((R.drop 36).take 12) 11946 20 2 4 vR24_48 = vR24_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_36 : Nodes.pack (R.drop 36) 11946 20 2 4 0 = vR24_36 :=
  Nodes.suffix (start := 36) (count := 12) qR24_48 pR24_36

private noncomputable def vR24_24 : Nat :=
  fastBlock! R 11946 20 2 4 24 12 vR24_36

private theorem pR24_24 :
    Nodes.pack ((R.drop 24).take 12) 11946 20 2 4 vR24_36 = vR24_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_24 : Nodes.pack (R.drop 24) 11946 20 2 4 0 = vR24_24 :=
  Nodes.suffix (start := 24) (count := 12) qR24_36 pR24_24

private noncomputable def vR24_12 : Nat :=
  fastBlock! R 11946 20 2 4 12 12 vR24_24

private theorem pR24_12 :
    Nodes.pack ((R.drop 12).take 12) 11946 20 2 4 vR24_24 = vR24_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_12 : Nodes.pack (R.drop 12) 11946 20 2 4 0 = vR24_12 :=
  Nodes.suffix (start := 12) (count := 12) qR24_24 pR24_12

private noncomputable def vR24_0 : Nat :=
  fastBlock! R 11946 20 2 4 0 12 vR24_12

private theorem pR24_0 :
    Nodes.pack (R.take 12) 11946 20 2 4 vR24_12 = vR24_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR24_0 : Nodes.pack R 11946 20 2 4 0 = vR24_0 :=
  Nodes.first (count := 12) qR24_12 pR24_0

theorem verifyA24 : Nodes.widePack L 11946 20 2 4 0 = Nodes.widePack R 11946 20 2 4 0 := by
  exact (Nodes.widePack_eq L 11946 20 2 4 0).trans
    (qL24_0.trans ((show vL24_0 = vR24_0 from rfl).trans
      (qR24_0.symm.trans (Nodes.widePack_eq R 11946 20 2 4 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
