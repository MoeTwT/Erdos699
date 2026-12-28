module

public import Erdos699.EightOrd0162Poly188AData

/-!
# Taylor check at (1, 1) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL11_180 : Nat :=
  fastBlock! L 11946 22 1 1 180 9 0

private theorem qL11_180 : Nodes.pack (L.drop 180) 11946 22 1 1 0 = vL11_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL11_168 : Nat :=
  fastBlock! L 11946 22 1 1 168 12 vL11_180

private theorem pL11_168 :
    Nodes.pack ((L.drop 168).take 12) 11946 22 1 1 vL11_180 = vL11_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_168 : Nodes.pack (L.drop 168) 11946 22 1 1 0 = vL11_168 :=
  Nodes.suffix (start := 168) (count := 12) qL11_180 pL11_168

private noncomputable def vL11_156 : Nat :=
  fastBlock! L 11946 22 1 1 156 12 vL11_168

private theorem pL11_156 :
    Nodes.pack ((L.drop 156).take 12) 11946 22 1 1 vL11_168 = vL11_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_156 : Nodes.pack (L.drop 156) 11946 22 1 1 0 = vL11_156 :=
  Nodes.suffix (start := 156) (count := 12) qL11_168 pL11_156

private noncomputable def vL11_144 : Nat :=
  fastBlock! L 11946 22 1 1 144 12 vL11_156

private theorem pL11_144 :
    Nodes.pack ((L.drop 144).take 12) 11946 22 1 1 vL11_156 = vL11_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_144 : Nodes.pack (L.drop 144) 11946 22 1 1 0 = vL11_144 :=
  Nodes.suffix (start := 144) (count := 12) qL11_156 pL11_144

private noncomputable def vL11_132 : Nat :=
  fastBlock! L 11946 22 1 1 132 12 vL11_144

private theorem pL11_132 :
    Nodes.pack ((L.drop 132).take 12) 11946 22 1 1 vL11_144 = vL11_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_132 : Nodes.pack (L.drop 132) 11946 22 1 1 0 = vL11_132 :=
  Nodes.suffix (start := 132) (count := 12) qL11_144 pL11_132

private noncomputable def vL11_120 : Nat :=
  fastBlock! L 11946 22 1 1 120 12 vL11_132

private theorem pL11_120 :
    Nodes.pack ((L.drop 120).take 12) 11946 22 1 1 vL11_132 = vL11_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_120 : Nodes.pack (L.drop 120) 11946 22 1 1 0 = vL11_120 :=
  Nodes.suffix (start := 120) (count := 12) qL11_132 pL11_120

private noncomputable def vL11_108 : Nat :=
  fastBlock! L 11946 22 1 1 108 12 vL11_120

private theorem pL11_108 :
    Nodes.pack ((L.drop 108).take 12) 11946 22 1 1 vL11_120 = vL11_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_108 : Nodes.pack (L.drop 108) 11946 22 1 1 0 = vL11_108 :=
  Nodes.suffix (start := 108) (count := 12) qL11_120 pL11_108

private noncomputable def vL11_96 : Nat :=
  fastBlock! L 11946 22 1 1 96 12 vL11_108

private theorem pL11_96 :
    Nodes.pack ((L.drop 96).take 12) 11946 22 1 1 vL11_108 = vL11_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_96 : Nodes.pack (L.drop 96) 11946 22 1 1 0 = vL11_96 :=
  Nodes.suffix (start := 96) (count := 12) qL11_108 pL11_96

private noncomputable def vL11_84 : Nat :=
  fastBlock! L 11946 22 1 1 84 12 vL11_96

private theorem pL11_84 :
    Nodes.pack ((L.drop 84).take 12) 11946 22 1 1 vL11_96 = vL11_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_84 : Nodes.pack (L.drop 84) 11946 22 1 1 0 = vL11_84 :=
  Nodes.suffix (start := 84) (count := 12) qL11_96 pL11_84

private noncomputable def vL11_72 : Nat :=
  fastBlock! L 11946 22 1 1 72 12 vL11_84

private theorem pL11_72 :
    Nodes.pack ((L.drop 72).take 12) 11946 22 1 1 vL11_84 = vL11_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_72 : Nodes.pack (L.drop 72) 11946 22 1 1 0 = vL11_72 :=
  Nodes.suffix (start := 72) (count := 12) qL11_84 pL11_72

private noncomputable def vL11_60 : Nat :=
  fastBlock! L 11946 22 1 1 60 12 vL11_72

private theorem pL11_60 :
    Nodes.pack ((L.drop 60).take 12) 11946 22 1 1 vL11_72 = vL11_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_60 : Nodes.pack (L.drop 60) 11946 22 1 1 0 = vL11_60 :=
  Nodes.suffix (start := 60) (count := 12) qL11_72 pL11_60

private noncomputable def vL11_48 : Nat :=
  fastBlock! L 11946 22 1 1 48 12 vL11_60

private theorem pL11_48 :
    Nodes.pack ((L.drop 48).take 12) 11946 22 1 1 vL11_60 = vL11_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_48 : Nodes.pack (L.drop 48) 11946 22 1 1 0 = vL11_48 :=
  Nodes.suffix (start := 48) (count := 12) qL11_60 pL11_48

private noncomputable def vL11_36 : Nat :=
  fastBlock! L 11946 22 1 1 36 12 vL11_48

private theorem pL11_36 :
    Nodes.pack ((L.drop 36).take 12) 11946 22 1 1 vL11_48 = vL11_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_36 : Nodes.pack (L.drop 36) 11946 22 1 1 0 = vL11_36 :=
  Nodes.suffix (start := 36) (count := 12) qL11_48 pL11_36

private noncomputable def vL11_24 : Nat :=
  fastBlock! L 11946 22 1 1 24 12 vL11_36

private theorem pL11_24 :
    Nodes.pack ((L.drop 24).take 12) 11946 22 1 1 vL11_36 = vL11_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_24 : Nodes.pack (L.drop 24) 11946 22 1 1 0 = vL11_24 :=
  Nodes.suffix (start := 24) (count := 12) qL11_36 pL11_24

private noncomputable def vL11_12 : Nat :=
  fastBlock! L 11946 22 1 1 12 12 vL11_24

private theorem pL11_12 :
    Nodes.pack ((L.drop 12).take 12) 11946 22 1 1 vL11_24 = vL11_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_12 : Nodes.pack (L.drop 12) 11946 22 1 1 0 = vL11_12 :=
  Nodes.suffix (start := 12) (count := 12) qL11_24 pL11_12

private noncomputable def vL11_0 : Nat :=
  fastBlock! L 11946 22 1 1 0 12 vL11_12

private theorem pL11_0 :
    Nodes.pack (L.take 12) 11946 22 1 1 vL11_12 = vL11_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL11_0 : Nodes.pack L 11946 22 1 1 0 = vL11_0 :=
  Nodes.first (count := 12) qL11_12 pL11_0

private noncomputable def vR11_180 : Nat :=
  fastBlock! R 11946 22 1 1 180 9 0

private theorem qR11_180 : Nodes.pack (R.drop 180) 11946 22 1 1 0 = vR11_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR11_168 : Nat :=
  fastBlock! R 11946 22 1 1 168 12 vR11_180

private theorem pR11_168 :
    Nodes.pack ((R.drop 168).take 12) 11946 22 1 1 vR11_180 = vR11_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_168 : Nodes.pack (R.drop 168) 11946 22 1 1 0 = vR11_168 :=
  Nodes.suffix (start := 168) (count := 12) qR11_180 pR11_168

private noncomputable def vR11_156 : Nat :=
  fastBlock! R 11946 22 1 1 156 12 vR11_168

private theorem pR11_156 :
    Nodes.pack ((R.drop 156).take 12) 11946 22 1 1 vR11_168 = vR11_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_156 : Nodes.pack (R.drop 156) 11946 22 1 1 0 = vR11_156 :=
  Nodes.suffix (start := 156) (count := 12) qR11_168 pR11_156

private noncomputable def vR11_144 : Nat :=
  fastBlock! R 11946 22 1 1 144 12 vR11_156

private theorem pR11_144 :
    Nodes.pack ((R.drop 144).take 12) 11946 22 1 1 vR11_156 = vR11_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_144 : Nodes.pack (R.drop 144) 11946 22 1 1 0 = vR11_144 :=
  Nodes.suffix (start := 144) (count := 12) qR11_156 pR11_144

private noncomputable def vR11_132 : Nat :=
  fastBlock! R 11946 22 1 1 132 12 vR11_144

private theorem pR11_132 :
    Nodes.pack ((R.drop 132).take 12) 11946 22 1 1 vR11_144 = vR11_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_132 : Nodes.pack (R.drop 132) 11946 22 1 1 0 = vR11_132 :=
  Nodes.suffix (start := 132) (count := 12) qR11_144 pR11_132

private noncomputable def vR11_120 : Nat :=
  fastBlock! R 11946 22 1 1 120 12 vR11_132

private theorem pR11_120 :
    Nodes.pack ((R.drop 120).take 12) 11946 22 1 1 vR11_132 = vR11_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_120 : Nodes.pack (R.drop 120) 11946 22 1 1 0 = vR11_120 :=
  Nodes.suffix (start := 120) (count := 12) qR11_132 pR11_120

private noncomputable def vR11_108 : Nat :=
  fastBlock! R 11946 22 1 1 108 12 vR11_120

private theorem pR11_108 :
    Nodes.pack ((R.drop 108).take 12) 11946 22 1 1 vR11_120 = vR11_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_108 : Nodes.pack (R.drop 108) 11946 22 1 1 0 = vR11_108 :=
  Nodes.suffix (start := 108) (count := 12) qR11_120 pR11_108

private noncomputable def vR11_96 : Nat :=
  fastBlock! R 11946 22 1 1 96 12 vR11_108

private theorem pR11_96 :
    Nodes.pack ((R.drop 96).take 12) 11946 22 1 1 vR11_108 = vR11_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_96 : Nodes.pack (R.drop 96) 11946 22 1 1 0 = vR11_96 :=
  Nodes.suffix (start := 96) (count := 12) qR11_108 pR11_96

private noncomputable def vR11_84 : Nat :=
  fastBlock! R 11946 22 1 1 84 12 vR11_96

private theorem pR11_84 :
    Nodes.pack ((R.drop 84).take 12) 11946 22 1 1 vR11_96 = vR11_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_84 : Nodes.pack (R.drop 84) 11946 22 1 1 0 = vR11_84 :=
  Nodes.suffix (start := 84) (count := 12) qR11_96 pR11_84

private noncomputable def vR11_72 : Nat :=
  fastBlock! R 11946 22 1 1 72 12 vR11_84

private theorem pR11_72 :
    Nodes.pack ((R.drop 72).take 12) 11946 22 1 1 vR11_84 = vR11_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_72 : Nodes.pack (R.drop 72) 11946 22 1 1 0 = vR11_72 :=
  Nodes.suffix (start := 72) (count := 12) qR11_84 pR11_72

private noncomputable def vR11_60 : Nat :=
  fastBlock! R 11946 22 1 1 60 12 vR11_72

private theorem pR11_60 :
    Nodes.pack ((R.drop 60).take 12) 11946 22 1 1 vR11_72 = vR11_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_60 : Nodes.pack (R.drop 60) 11946 22 1 1 0 = vR11_60 :=
  Nodes.suffix (start := 60) (count := 12) qR11_72 pR11_60

private noncomputable def vR11_48 : Nat :=
  fastBlock! R 11946 22 1 1 48 12 vR11_60

private theorem pR11_48 :
    Nodes.pack ((R.drop 48).take 12) 11946 22 1 1 vR11_60 = vR11_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_48 : Nodes.pack (R.drop 48) 11946 22 1 1 0 = vR11_48 :=
  Nodes.suffix (start := 48) (count := 12) qR11_60 pR11_48

private noncomputable def vR11_36 : Nat :=
  fastBlock! R 11946 22 1 1 36 12 vR11_48

private theorem pR11_36 :
    Nodes.pack ((R.drop 36).take 12) 11946 22 1 1 vR11_48 = vR11_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_36 : Nodes.pack (R.drop 36) 11946 22 1 1 0 = vR11_36 :=
  Nodes.suffix (start := 36) (count := 12) qR11_48 pR11_36

private noncomputable def vR11_24 : Nat :=
  fastBlock! R 11946 22 1 1 24 12 vR11_36

private theorem pR11_24 :
    Nodes.pack ((R.drop 24).take 12) 11946 22 1 1 vR11_36 = vR11_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_24 : Nodes.pack (R.drop 24) 11946 22 1 1 0 = vR11_24 :=
  Nodes.suffix (start := 24) (count := 12) qR11_36 pR11_24

private noncomputable def vR11_12 : Nat :=
  fastBlock! R 11946 22 1 1 12 12 vR11_24

private theorem pR11_12 :
    Nodes.pack ((R.drop 12).take 12) 11946 22 1 1 vR11_24 = vR11_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_12 : Nodes.pack (R.drop 12) 11946 22 1 1 0 = vR11_12 :=
  Nodes.suffix (start := 12) (count := 12) qR11_24 pR11_12

private noncomputable def vR11_0 : Nat :=
  fastBlock! R 11946 22 1 1 0 12 vR11_12

private theorem pR11_0 :
    Nodes.pack (R.take 12) 11946 22 1 1 vR11_12 = vR11_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR11_0 : Nodes.pack R 11946 22 1 1 0 = vR11_0 :=
  Nodes.first (count := 12) qR11_12 pR11_0

theorem verifyA11 : Nodes.widePack L 11946 22 1 1 0 = Nodes.widePack R 11946 22 1 1 0 := by
  exact (Nodes.widePack_eq L 11946 22 1 1 0).trans
    (qL11_0.trans ((show vL11_0 = vR11_0 from rfl).trans
      (qR11_0.symm.trans (Nodes.widePack_eq R 11946 22 1 1 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
