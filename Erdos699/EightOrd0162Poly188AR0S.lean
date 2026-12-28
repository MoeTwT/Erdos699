module

public import Erdos699.EightOrd0162Poly188AData

/-!
# Smaller Taylor checks for first coordinate 0, form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL02_180 : Nat :=
  fastBlock! L 11946 20 0 2 180 9 0

private theorem qL02_180 : Nodes.pack (L.drop 180) 11946 20 0 2 0 = vL02_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL02_168 : Nat :=
  fastBlock! L 11946 20 0 2 168 12 vL02_180

private theorem pL02_168 :
    Nodes.pack ((L.drop 168).take 12) 11946 20 0 2 vL02_180 = vL02_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_168 : Nodes.pack (L.drop 168) 11946 20 0 2 0 = vL02_168 :=
  Nodes.suffix (start := 168) (count := 12) qL02_180 pL02_168

private noncomputable def vL02_156 : Nat :=
  fastBlock! L 11946 20 0 2 156 12 vL02_168

private theorem pL02_156 :
    Nodes.pack ((L.drop 156).take 12) 11946 20 0 2 vL02_168 = vL02_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_156 : Nodes.pack (L.drop 156) 11946 20 0 2 0 = vL02_156 :=
  Nodes.suffix (start := 156) (count := 12) qL02_168 pL02_156

private noncomputable def vL02_144 : Nat :=
  fastBlock! L 11946 20 0 2 144 12 vL02_156

private theorem pL02_144 :
    Nodes.pack ((L.drop 144).take 12) 11946 20 0 2 vL02_156 = vL02_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_144 : Nodes.pack (L.drop 144) 11946 20 0 2 0 = vL02_144 :=
  Nodes.suffix (start := 144) (count := 12) qL02_156 pL02_144

private noncomputable def vL02_132 : Nat :=
  fastBlock! L 11946 20 0 2 132 12 vL02_144

private theorem pL02_132 :
    Nodes.pack ((L.drop 132).take 12) 11946 20 0 2 vL02_144 = vL02_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_132 : Nodes.pack (L.drop 132) 11946 20 0 2 0 = vL02_132 :=
  Nodes.suffix (start := 132) (count := 12) qL02_144 pL02_132

private noncomputable def vL02_120 : Nat :=
  fastBlock! L 11946 20 0 2 120 12 vL02_132

private theorem pL02_120 :
    Nodes.pack ((L.drop 120).take 12) 11946 20 0 2 vL02_132 = vL02_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_120 : Nodes.pack (L.drop 120) 11946 20 0 2 0 = vL02_120 :=
  Nodes.suffix (start := 120) (count := 12) qL02_132 pL02_120

private noncomputable def vL02_108 : Nat :=
  fastBlock! L 11946 20 0 2 108 12 vL02_120

private theorem pL02_108 :
    Nodes.pack ((L.drop 108).take 12) 11946 20 0 2 vL02_120 = vL02_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_108 : Nodes.pack (L.drop 108) 11946 20 0 2 0 = vL02_108 :=
  Nodes.suffix (start := 108) (count := 12) qL02_120 pL02_108

private noncomputable def vL02_96 : Nat :=
  fastBlock! L 11946 20 0 2 96 12 vL02_108

private theorem pL02_96 :
    Nodes.pack ((L.drop 96).take 12) 11946 20 0 2 vL02_108 = vL02_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_96 : Nodes.pack (L.drop 96) 11946 20 0 2 0 = vL02_96 :=
  Nodes.suffix (start := 96) (count := 12) qL02_108 pL02_96

private noncomputable def vL02_84 : Nat :=
  fastBlock! L 11946 20 0 2 84 12 vL02_96

private theorem pL02_84 :
    Nodes.pack ((L.drop 84).take 12) 11946 20 0 2 vL02_96 = vL02_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_84 : Nodes.pack (L.drop 84) 11946 20 0 2 0 = vL02_84 :=
  Nodes.suffix (start := 84) (count := 12) qL02_96 pL02_84

private noncomputable def vL02_72 : Nat :=
  fastBlock! L 11946 20 0 2 72 12 vL02_84

private theorem pL02_72 :
    Nodes.pack ((L.drop 72).take 12) 11946 20 0 2 vL02_84 = vL02_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_72 : Nodes.pack (L.drop 72) 11946 20 0 2 0 = vL02_72 :=
  Nodes.suffix (start := 72) (count := 12) qL02_84 pL02_72

private noncomputable def vL02_60 : Nat :=
  fastBlock! L 11946 20 0 2 60 12 vL02_72

private theorem pL02_60 :
    Nodes.pack ((L.drop 60).take 12) 11946 20 0 2 vL02_72 = vL02_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_60 : Nodes.pack (L.drop 60) 11946 20 0 2 0 = vL02_60 :=
  Nodes.suffix (start := 60) (count := 12) qL02_72 pL02_60

private noncomputable def vL02_48 : Nat :=
  fastBlock! L 11946 20 0 2 48 12 vL02_60

private theorem pL02_48 :
    Nodes.pack ((L.drop 48).take 12) 11946 20 0 2 vL02_60 = vL02_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_48 : Nodes.pack (L.drop 48) 11946 20 0 2 0 = vL02_48 :=
  Nodes.suffix (start := 48) (count := 12) qL02_60 pL02_48

private noncomputable def vL02_36 : Nat :=
  fastBlock! L 11946 20 0 2 36 12 vL02_48

private theorem pL02_36 :
    Nodes.pack ((L.drop 36).take 12) 11946 20 0 2 vL02_48 = vL02_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_36 : Nodes.pack (L.drop 36) 11946 20 0 2 0 = vL02_36 :=
  Nodes.suffix (start := 36) (count := 12) qL02_48 pL02_36

private noncomputable def vL02_24 : Nat :=
  fastBlock! L 11946 20 0 2 24 12 vL02_36

private theorem pL02_24 :
    Nodes.pack ((L.drop 24).take 12) 11946 20 0 2 vL02_36 = vL02_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_24 : Nodes.pack (L.drop 24) 11946 20 0 2 0 = vL02_24 :=
  Nodes.suffix (start := 24) (count := 12) qL02_36 pL02_24

private noncomputable def vL02_12 : Nat :=
  fastBlock! L 11946 20 0 2 12 12 vL02_24

private theorem pL02_12 :
    Nodes.pack ((L.drop 12).take 12) 11946 20 0 2 vL02_24 = vL02_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_12 : Nodes.pack (L.drop 12) 11946 20 0 2 0 = vL02_12 :=
  Nodes.suffix (start := 12) (count := 12) qL02_24 pL02_12

private noncomputable def vL02_0 : Nat :=
  fastBlock! L 11946 20 0 2 0 12 vL02_12

private theorem pL02_0 :
    Nodes.pack (L.take 12) 11946 20 0 2 vL02_12 = vL02_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL02_0 : Nodes.pack L 11946 20 0 2 0 = vL02_0 :=
  Nodes.first (count := 12) qL02_12 pL02_0

private noncomputable def vR02_180 : Nat :=
  fastBlock! R 11946 20 0 2 180 9 0

private theorem qR02_180 : Nodes.pack (R.drop 180) 11946 20 0 2 0 = vR02_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR02_168 : Nat :=
  fastBlock! R 11946 20 0 2 168 12 vR02_180

private theorem pR02_168 :
    Nodes.pack ((R.drop 168).take 12) 11946 20 0 2 vR02_180 = vR02_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_168 : Nodes.pack (R.drop 168) 11946 20 0 2 0 = vR02_168 :=
  Nodes.suffix (start := 168) (count := 12) qR02_180 pR02_168

private noncomputable def vR02_156 : Nat :=
  fastBlock! R 11946 20 0 2 156 12 vR02_168

private theorem pR02_156 :
    Nodes.pack ((R.drop 156).take 12) 11946 20 0 2 vR02_168 = vR02_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_156 : Nodes.pack (R.drop 156) 11946 20 0 2 0 = vR02_156 :=
  Nodes.suffix (start := 156) (count := 12) qR02_168 pR02_156

private noncomputable def vR02_144 : Nat :=
  fastBlock! R 11946 20 0 2 144 12 vR02_156

private theorem pR02_144 :
    Nodes.pack ((R.drop 144).take 12) 11946 20 0 2 vR02_156 = vR02_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_144 : Nodes.pack (R.drop 144) 11946 20 0 2 0 = vR02_144 :=
  Nodes.suffix (start := 144) (count := 12) qR02_156 pR02_144

private noncomputable def vR02_132 : Nat :=
  fastBlock! R 11946 20 0 2 132 12 vR02_144

private theorem pR02_132 :
    Nodes.pack ((R.drop 132).take 12) 11946 20 0 2 vR02_144 = vR02_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_132 : Nodes.pack (R.drop 132) 11946 20 0 2 0 = vR02_132 :=
  Nodes.suffix (start := 132) (count := 12) qR02_144 pR02_132

private noncomputable def vR02_120 : Nat :=
  fastBlock! R 11946 20 0 2 120 12 vR02_132

private theorem pR02_120 :
    Nodes.pack ((R.drop 120).take 12) 11946 20 0 2 vR02_132 = vR02_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_120 : Nodes.pack (R.drop 120) 11946 20 0 2 0 = vR02_120 :=
  Nodes.suffix (start := 120) (count := 12) qR02_132 pR02_120

private noncomputable def vR02_108 : Nat :=
  fastBlock! R 11946 20 0 2 108 12 vR02_120

private theorem pR02_108 :
    Nodes.pack ((R.drop 108).take 12) 11946 20 0 2 vR02_120 = vR02_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_108 : Nodes.pack (R.drop 108) 11946 20 0 2 0 = vR02_108 :=
  Nodes.suffix (start := 108) (count := 12) qR02_120 pR02_108

private noncomputable def vR02_96 : Nat :=
  fastBlock! R 11946 20 0 2 96 12 vR02_108

private theorem pR02_96 :
    Nodes.pack ((R.drop 96).take 12) 11946 20 0 2 vR02_108 = vR02_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_96 : Nodes.pack (R.drop 96) 11946 20 0 2 0 = vR02_96 :=
  Nodes.suffix (start := 96) (count := 12) qR02_108 pR02_96

private noncomputable def vR02_84 : Nat :=
  fastBlock! R 11946 20 0 2 84 12 vR02_96

private theorem pR02_84 :
    Nodes.pack ((R.drop 84).take 12) 11946 20 0 2 vR02_96 = vR02_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_84 : Nodes.pack (R.drop 84) 11946 20 0 2 0 = vR02_84 :=
  Nodes.suffix (start := 84) (count := 12) qR02_96 pR02_84

private noncomputable def vR02_72 : Nat :=
  fastBlock! R 11946 20 0 2 72 12 vR02_84

private theorem pR02_72 :
    Nodes.pack ((R.drop 72).take 12) 11946 20 0 2 vR02_84 = vR02_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_72 : Nodes.pack (R.drop 72) 11946 20 0 2 0 = vR02_72 :=
  Nodes.suffix (start := 72) (count := 12) qR02_84 pR02_72

private noncomputable def vR02_60 : Nat :=
  fastBlock! R 11946 20 0 2 60 12 vR02_72

private theorem pR02_60 :
    Nodes.pack ((R.drop 60).take 12) 11946 20 0 2 vR02_72 = vR02_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_60 : Nodes.pack (R.drop 60) 11946 20 0 2 0 = vR02_60 :=
  Nodes.suffix (start := 60) (count := 12) qR02_72 pR02_60

private noncomputable def vR02_48 : Nat :=
  fastBlock! R 11946 20 0 2 48 12 vR02_60

private theorem pR02_48 :
    Nodes.pack ((R.drop 48).take 12) 11946 20 0 2 vR02_60 = vR02_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_48 : Nodes.pack (R.drop 48) 11946 20 0 2 0 = vR02_48 :=
  Nodes.suffix (start := 48) (count := 12) qR02_60 pR02_48

private noncomputable def vR02_36 : Nat :=
  fastBlock! R 11946 20 0 2 36 12 vR02_48

private theorem pR02_36 :
    Nodes.pack ((R.drop 36).take 12) 11946 20 0 2 vR02_48 = vR02_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_36 : Nodes.pack (R.drop 36) 11946 20 0 2 0 = vR02_36 :=
  Nodes.suffix (start := 36) (count := 12) qR02_48 pR02_36

private noncomputable def vR02_24 : Nat :=
  fastBlock! R 11946 20 0 2 24 12 vR02_36

private theorem pR02_24 :
    Nodes.pack ((R.drop 24).take 12) 11946 20 0 2 vR02_36 = vR02_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_24 : Nodes.pack (R.drop 24) 11946 20 0 2 0 = vR02_24 :=
  Nodes.suffix (start := 24) (count := 12) qR02_36 pR02_24

private noncomputable def vR02_12 : Nat :=
  fastBlock! R 11946 20 0 2 12 12 vR02_24

private theorem pR02_12 :
    Nodes.pack ((R.drop 12).take 12) 11946 20 0 2 vR02_24 = vR02_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_12 : Nodes.pack (R.drop 12) 11946 20 0 2 0 = vR02_12 :=
  Nodes.suffix (start := 12) (count := 12) qR02_24 pR02_12

private noncomputable def vR02_0 : Nat :=
  fastBlock! R 11946 20 0 2 0 12 vR02_12

private theorem pR02_0 :
    Nodes.pack (R.take 12) 11946 20 0 2 vR02_12 = vR02_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR02_0 : Nodes.pack R 11946 20 0 2 0 = vR02_0 :=
  Nodes.first (count := 12) qR02_12 pR02_0

theorem verifyA02 : Nodes.widePack L 11946 20 0 2 0 = Nodes.widePack R 11946 20 0 2 0 := by
  exact (Nodes.widePack_eq L 11946 20 0 2 0).trans
    (qL02_0.trans ((show vL02_0 = vR02_0 from rfl).trans
      (qR02_0.symm.trans (Nodes.widePack_eq R 11946 20 0 2 0).symm)))

private noncomputable def vL05_180 : Nat :=
  fastBlock! L 11946 17 0 5 180 9 0

private theorem qL05_180 : Nodes.pack (L.drop 180) 11946 17 0 5 0 = vL05_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL05_168 : Nat :=
  fastBlock! L 11946 17 0 5 168 12 vL05_180

private theorem pL05_168 :
    Nodes.pack ((L.drop 168).take 12) 11946 17 0 5 vL05_180 = vL05_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_168 : Nodes.pack (L.drop 168) 11946 17 0 5 0 = vL05_168 :=
  Nodes.suffix (start := 168) (count := 12) qL05_180 pL05_168

private noncomputable def vL05_156 : Nat :=
  fastBlock! L 11946 17 0 5 156 12 vL05_168

private theorem pL05_156 :
    Nodes.pack ((L.drop 156).take 12) 11946 17 0 5 vL05_168 = vL05_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_156 : Nodes.pack (L.drop 156) 11946 17 0 5 0 = vL05_156 :=
  Nodes.suffix (start := 156) (count := 12) qL05_168 pL05_156

private noncomputable def vL05_144 : Nat :=
  fastBlock! L 11946 17 0 5 144 12 vL05_156

private theorem pL05_144 :
    Nodes.pack ((L.drop 144).take 12) 11946 17 0 5 vL05_156 = vL05_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_144 : Nodes.pack (L.drop 144) 11946 17 0 5 0 = vL05_144 :=
  Nodes.suffix (start := 144) (count := 12) qL05_156 pL05_144

private noncomputable def vL05_132 : Nat :=
  fastBlock! L 11946 17 0 5 132 12 vL05_144

private theorem pL05_132 :
    Nodes.pack ((L.drop 132).take 12) 11946 17 0 5 vL05_144 = vL05_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_132 : Nodes.pack (L.drop 132) 11946 17 0 5 0 = vL05_132 :=
  Nodes.suffix (start := 132) (count := 12) qL05_144 pL05_132

private noncomputable def vL05_120 : Nat :=
  fastBlock! L 11946 17 0 5 120 12 vL05_132

private theorem pL05_120 :
    Nodes.pack ((L.drop 120).take 12) 11946 17 0 5 vL05_132 = vL05_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_120 : Nodes.pack (L.drop 120) 11946 17 0 5 0 = vL05_120 :=
  Nodes.suffix (start := 120) (count := 12) qL05_132 pL05_120

private noncomputable def vL05_108 : Nat :=
  fastBlock! L 11946 17 0 5 108 12 vL05_120

private theorem pL05_108 :
    Nodes.pack ((L.drop 108).take 12) 11946 17 0 5 vL05_120 = vL05_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_108 : Nodes.pack (L.drop 108) 11946 17 0 5 0 = vL05_108 :=
  Nodes.suffix (start := 108) (count := 12) qL05_120 pL05_108

private noncomputable def vL05_96 : Nat :=
  fastBlock! L 11946 17 0 5 96 12 vL05_108

private theorem pL05_96 :
    Nodes.pack ((L.drop 96).take 12) 11946 17 0 5 vL05_108 = vL05_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_96 : Nodes.pack (L.drop 96) 11946 17 0 5 0 = vL05_96 :=
  Nodes.suffix (start := 96) (count := 12) qL05_108 pL05_96

private noncomputable def vL05_84 : Nat :=
  fastBlock! L 11946 17 0 5 84 12 vL05_96

private theorem pL05_84 :
    Nodes.pack ((L.drop 84).take 12) 11946 17 0 5 vL05_96 = vL05_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_84 : Nodes.pack (L.drop 84) 11946 17 0 5 0 = vL05_84 :=
  Nodes.suffix (start := 84) (count := 12) qL05_96 pL05_84

private noncomputable def vL05_72 : Nat :=
  fastBlock! L 11946 17 0 5 72 12 vL05_84

private theorem pL05_72 :
    Nodes.pack ((L.drop 72).take 12) 11946 17 0 5 vL05_84 = vL05_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_72 : Nodes.pack (L.drop 72) 11946 17 0 5 0 = vL05_72 :=
  Nodes.suffix (start := 72) (count := 12) qL05_84 pL05_72

private noncomputable def vL05_60 : Nat :=
  fastBlock! L 11946 17 0 5 60 12 vL05_72

private theorem pL05_60 :
    Nodes.pack ((L.drop 60).take 12) 11946 17 0 5 vL05_72 = vL05_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_60 : Nodes.pack (L.drop 60) 11946 17 0 5 0 = vL05_60 :=
  Nodes.suffix (start := 60) (count := 12) qL05_72 pL05_60

private noncomputable def vL05_48 : Nat :=
  fastBlock! L 11946 17 0 5 48 12 vL05_60

private theorem pL05_48 :
    Nodes.pack ((L.drop 48).take 12) 11946 17 0 5 vL05_60 = vL05_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_48 : Nodes.pack (L.drop 48) 11946 17 0 5 0 = vL05_48 :=
  Nodes.suffix (start := 48) (count := 12) qL05_60 pL05_48

private noncomputable def vL05_36 : Nat :=
  fastBlock! L 11946 17 0 5 36 12 vL05_48

private theorem pL05_36 :
    Nodes.pack ((L.drop 36).take 12) 11946 17 0 5 vL05_48 = vL05_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_36 : Nodes.pack (L.drop 36) 11946 17 0 5 0 = vL05_36 :=
  Nodes.suffix (start := 36) (count := 12) qL05_48 pL05_36

private noncomputable def vL05_24 : Nat :=
  fastBlock! L 11946 17 0 5 24 12 vL05_36

private theorem pL05_24 :
    Nodes.pack ((L.drop 24).take 12) 11946 17 0 5 vL05_36 = vL05_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_24 : Nodes.pack (L.drop 24) 11946 17 0 5 0 = vL05_24 :=
  Nodes.suffix (start := 24) (count := 12) qL05_36 pL05_24

private noncomputable def vL05_12 : Nat :=
  fastBlock! L 11946 17 0 5 12 12 vL05_24

private theorem pL05_12 :
    Nodes.pack ((L.drop 12).take 12) 11946 17 0 5 vL05_24 = vL05_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_12 : Nodes.pack (L.drop 12) 11946 17 0 5 0 = vL05_12 :=
  Nodes.suffix (start := 12) (count := 12) qL05_24 pL05_12

private noncomputable def vL05_0 : Nat :=
  fastBlock! L 11946 17 0 5 0 12 vL05_12

private theorem pL05_0 :
    Nodes.pack (L.take 12) 11946 17 0 5 vL05_12 = vL05_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_0 : Nodes.pack L 11946 17 0 5 0 = vL05_0 :=
  Nodes.first (count := 12) qL05_12 pL05_0

private noncomputable def vR05_180 : Nat :=
  fastBlock! R 11946 17 0 5 180 9 0

private theorem qR05_180 : Nodes.pack (R.drop 180) 11946 17 0 5 0 = vR05_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR05_168 : Nat :=
  fastBlock! R 11946 17 0 5 168 12 vR05_180

private theorem pR05_168 :
    Nodes.pack ((R.drop 168).take 12) 11946 17 0 5 vR05_180 = vR05_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_168 : Nodes.pack (R.drop 168) 11946 17 0 5 0 = vR05_168 :=
  Nodes.suffix (start := 168) (count := 12) qR05_180 pR05_168

private noncomputable def vR05_156 : Nat :=
  fastBlock! R 11946 17 0 5 156 12 vR05_168

private theorem pR05_156 :
    Nodes.pack ((R.drop 156).take 12) 11946 17 0 5 vR05_168 = vR05_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_156 : Nodes.pack (R.drop 156) 11946 17 0 5 0 = vR05_156 :=
  Nodes.suffix (start := 156) (count := 12) qR05_168 pR05_156

private noncomputable def vR05_144 : Nat :=
  fastBlock! R 11946 17 0 5 144 12 vR05_156

private theorem pR05_144 :
    Nodes.pack ((R.drop 144).take 12) 11946 17 0 5 vR05_156 = vR05_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_144 : Nodes.pack (R.drop 144) 11946 17 0 5 0 = vR05_144 :=
  Nodes.suffix (start := 144) (count := 12) qR05_156 pR05_144

private noncomputable def vR05_132 : Nat :=
  fastBlock! R 11946 17 0 5 132 12 vR05_144

private theorem pR05_132 :
    Nodes.pack ((R.drop 132).take 12) 11946 17 0 5 vR05_144 = vR05_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_132 : Nodes.pack (R.drop 132) 11946 17 0 5 0 = vR05_132 :=
  Nodes.suffix (start := 132) (count := 12) qR05_144 pR05_132

private noncomputable def vR05_120 : Nat :=
  fastBlock! R 11946 17 0 5 120 12 vR05_132

private theorem pR05_120 :
    Nodes.pack ((R.drop 120).take 12) 11946 17 0 5 vR05_132 = vR05_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_120 : Nodes.pack (R.drop 120) 11946 17 0 5 0 = vR05_120 :=
  Nodes.suffix (start := 120) (count := 12) qR05_132 pR05_120

private noncomputable def vR05_108 : Nat :=
  fastBlock! R 11946 17 0 5 108 12 vR05_120

private theorem pR05_108 :
    Nodes.pack ((R.drop 108).take 12) 11946 17 0 5 vR05_120 = vR05_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_108 : Nodes.pack (R.drop 108) 11946 17 0 5 0 = vR05_108 :=
  Nodes.suffix (start := 108) (count := 12) qR05_120 pR05_108

private noncomputable def vR05_96 : Nat :=
  fastBlock! R 11946 17 0 5 96 12 vR05_108

private theorem pR05_96 :
    Nodes.pack ((R.drop 96).take 12) 11946 17 0 5 vR05_108 = vR05_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_96 : Nodes.pack (R.drop 96) 11946 17 0 5 0 = vR05_96 :=
  Nodes.suffix (start := 96) (count := 12) qR05_108 pR05_96

private noncomputable def vR05_84 : Nat :=
  fastBlock! R 11946 17 0 5 84 12 vR05_96

private theorem pR05_84 :
    Nodes.pack ((R.drop 84).take 12) 11946 17 0 5 vR05_96 = vR05_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_84 : Nodes.pack (R.drop 84) 11946 17 0 5 0 = vR05_84 :=
  Nodes.suffix (start := 84) (count := 12) qR05_96 pR05_84

private noncomputable def vR05_72 : Nat :=
  fastBlock! R 11946 17 0 5 72 12 vR05_84

private theorem pR05_72 :
    Nodes.pack ((R.drop 72).take 12) 11946 17 0 5 vR05_84 = vR05_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_72 : Nodes.pack (R.drop 72) 11946 17 0 5 0 = vR05_72 :=
  Nodes.suffix (start := 72) (count := 12) qR05_84 pR05_72

private noncomputable def vR05_60 : Nat :=
  fastBlock! R 11946 17 0 5 60 12 vR05_72

private theorem pR05_60 :
    Nodes.pack ((R.drop 60).take 12) 11946 17 0 5 vR05_72 = vR05_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_60 : Nodes.pack (R.drop 60) 11946 17 0 5 0 = vR05_60 :=
  Nodes.suffix (start := 60) (count := 12) qR05_72 pR05_60

private noncomputable def vR05_48 : Nat :=
  fastBlock! R 11946 17 0 5 48 12 vR05_60

private theorem pR05_48 :
    Nodes.pack ((R.drop 48).take 12) 11946 17 0 5 vR05_60 = vR05_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_48 : Nodes.pack (R.drop 48) 11946 17 0 5 0 = vR05_48 :=
  Nodes.suffix (start := 48) (count := 12) qR05_60 pR05_48

private noncomputable def vR05_36 : Nat :=
  fastBlock! R 11946 17 0 5 36 12 vR05_48

private theorem pR05_36 :
    Nodes.pack ((R.drop 36).take 12) 11946 17 0 5 vR05_48 = vR05_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_36 : Nodes.pack (R.drop 36) 11946 17 0 5 0 = vR05_36 :=
  Nodes.suffix (start := 36) (count := 12) qR05_48 pR05_36

private noncomputable def vR05_24 : Nat :=
  fastBlock! R 11946 17 0 5 24 12 vR05_36

private theorem pR05_24 :
    Nodes.pack ((R.drop 24).take 12) 11946 17 0 5 vR05_36 = vR05_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_24 : Nodes.pack (R.drop 24) 11946 17 0 5 0 = vR05_24 :=
  Nodes.suffix (start := 24) (count := 12) qR05_36 pR05_24

private noncomputable def vR05_12 : Nat :=
  fastBlock! R 11946 17 0 5 12 12 vR05_24

private theorem pR05_12 :
    Nodes.pack ((R.drop 12).take 12) 11946 17 0 5 vR05_24 = vR05_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_12 : Nodes.pack (R.drop 12) 11946 17 0 5 0 = vR05_12 :=
  Nodes.suffix (start := 12) (count := 12) qR05_24 pR05_12

private noncomputable def vR05_0 : Nat :=
  fastBlock! R 11946 17 0 5 0 12 vR05_12

private theorem pR05_0 :
    Nodes.pack (R.take 12) 11946 17 0 5 vR05_12 = vR05_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_0 : Nodes.pack R 11946 17 0 5 0 = vR05_0 :=
  Nodes.first (count := 12) qR05_12 pR05_0

theorem verifyA05 : Nodes.widePack L 11946 17 0 5 0 = Nodes.widePack R 11946 17 0 5 0 := by
  exact (Nodes.widePack_eq L 11946 17 0 5 0).trans
    (qL05_0.trans ((show vL05_0 = vR05_0 from rfl).trans
      (qR05_0.symm.trans (Nodes.widePack_eq R 11946 17 0 5 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
