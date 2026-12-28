module

public import Erdos699.EightOrd0162Poly188BData

/-!
# Taylor check at (1, 1) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP11_180 : Nat :=
  fastBlock! P 11946 22 1 1 180 9 0

private theorem qP11_180 : Nodes.pack (P.drop 180) 11946 22 1 1 0 = vP11_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP11_168 : Nat :=
  fastBlock! P 11946 22 1 1 168 12 vP11_180

private theorem pP11_168 :
    Nodes.pack ((P.drop 168).take 12) 11946 22 1 1 vP11_180 = vP11_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_168 : Nodes.pack (P.drop 168) 11946 22 1 1 0 = vP11_168 :=
  Nodes.suffix (start := 168) (count := 12) qP11_180 pP11_168

private noncomputable def vP11_156 : Nat :=
  fastBlock! P 11946 22 1 1 156 12 vP11_168

private theorem pP11_156 :
    Nodes.pack ((P.drop 156).take 12) 11946 22 1 1 vP11_168 = vP11_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_156 : Nodes.pack (P.drop 156) 11946 22 1 1 0 = vP11_156 :=
  Nodes.suffix (start := 156) (count := 12) qP11_168 pP11_156

private noncomputable def vP11_144 : Nat :=
  fastBlock! P 11946 22 1 1 144 12 vP11_156

private theorem pP11_144 :
    Nodes.pack ((P.drop 144).take 12) 11946 22 1 1 vP11_156 = vP11_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_144 : Nodes.pack (P.drop 144) 11946 22 1 1 0 = vP11_144 :=
  Nodes.suffix (start := 144) (count := 12) qP11_156 pP11_144

private noncomputable def vP11_132 : Nat :=
  fastBlock! P 11946 22 1 1 132 12 vP11_144

private theorem pP11_132 :
    Nodes.pack ((P.drop 132).take 12) 11946 22 1 1 vP11_144 = vP11_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_132 : Nodes.pack (P.drop 132) 11946 22 1 1 0 = vP11_132 :=
  Nodes.suffix (start := 132) (count := 12) qP11_144 pP11_132

private noncomputable def vP11_120 : Nat :=
  fastBlock! P 11946 22 1 1 120 12 vP11_132

private theorem pP11_120 :
    Nodes.pack ((P.drop 120).take 12) 11946 22 1 1 vP11_132 = vP11_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_120 : Nodes.pack (P.drop 120) 11946 22 1 1 0 = vP11_120 :=
  Nodes.suffix (start := 120) (count := 12) qP11_132 pP11_120

private noncomputable def vP11_108 : Nat :=
  fastBlock! P 11946 22 1 1 108 12 vP11_120

private theorem pP11_108 :
    Nodes.pack ((P.drop 108).take 12) 11946 22 1 1 vP11_120 = vP11_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_108 : Nodes.pack (P.drop 108) 11946 22 1 1 0 = vP11_108 :=
  Nodes.suffix (start := 108) (count := 12) qP11_120 pP11_108

private noncomputable def vP11_96 : Nat :=
  fastBlock! P 11946 22 1 1 96 12 vP11_108

private theorem pP11_96 :
    Nodes.pack ((P.drop 96).take 12) 11946 22 1 1 vP11_108 = vP11_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_96 : Nodes.pack (P.drop 96) 11946 22 1 1 0 = vP11_96 :=
  Nodes.suffix (start := 96) (count := 12) qP11_108 pP11_96

private noncomputable def vP11_84 : Nat :=
  fastBlock! P 11946 22 1 1 84 12 vP11_96

private theorem pP11_84 :
    Nodes.pack ((P.drop 84).take 12) 11946 22 1 1 vP11_96 = vP11_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_84 : Nodes.pack (P.drop 84) 11946 22 1 1 0 = vP11_84 :=
  Nodes.suffix (start := 84) (count := 12) qP11_96 pP11_84

private noncomputable def vP11_72 : Nat :=
  fastBlock! P 11946 22 1 1 72 12 vP11_84

private theorem pP11_72 :
    Nodes.pack ((P.drop 72).take 12) 11946 22 1 1 vP11_84 = vP11_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_72 : Nodes.pack (P.drop 72) 11946 22 1 1 0 = vP11_72 :=
  Nodes.suffix (start := 72) (count := 12) qP11_84 pP11_72

private noncomputable def vP11_60 : Nat :=
  fastBlock! P 11946 22 1 1 60 12 vP11_72

private theorem pP11_60 :
    Nodes.pack ((P.drop 60).take 12) 11946 22 1 1 vP11_72 = vP11_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_60 : Nodes.pack (P.drop 60) 11946 22 1 1 0 = vP11_60 :=
  Nodes.suffix (start := 60) (count := 12) qP11_72 pP11_60

private noncomputable def vP11_48 : Nat :=
  fastBlock! P 11946 22 1 1 48 12 vP11_60

private theorem pP11_48 :
    Nodes.pack ((P.drop 48).take 12) 11946 22 1 1 vP11_60 = vP11_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_48 : Nodes.pack (P.drop 48) 11946 22 1 1 0 = vP11_48 :=
  Nodes.suffix (start := 48) (count := 12) qP11_60 pP11_48

private noncomputable def vP11_36 : Nat :=
  fastBlock! P 11946 22 1 1 36 12 vP11_48

private theorem pP11_36 :
    Nodes.pack ((P.drop 36).take 12) 11946 22 1 1 vP11_48 = vP11_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_36 : Nodes.pack (P.drop 36) 11946 22 1 1 0 = vP11_36 :=
  Nodes.suffix (start := 36) (count := 12) qP11_48 pP11_36

private noncomputable def vP11_24 : Nat :=
  fastBlock! P 11946 22 1 1 24 12 vP11_36

private theorem pP11_24 :
    Nodes.pack ((P.drop 24).take 12) 11946 22 1 1 vP11_36 = vP11_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_24 : Nodes.pack (P.drop 24) 11946 22 1 1 0 = vP11_24 :=
  Nodes.suffix (start := 24) (count := 12) qP11_36 pP11_24

private noncomputable def vP11_12 : Nat :=
  fastBlock! P 11946 22 1 1 12 12 vP11_24

private theorem pP11_12 :
    Nodes.pack ((P.drop 12).take 12) 11946 22 1 1 vP11_24 = vP11_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_12 : Nodes.pack (P.drop 12) 11946 22 1 1 0 = vP11_12 :=
  Nodes.suffix (start := 12) (count := 12) qP11_24 pP11_12

private noncomputable def vP11_0 : Nat :=
  fastBlock! P 11946 22 1 1 0 12 vP11_12

private theorem pP11_0 :
    Nodes.pack (P.take 12) 11946 22 1 1 vP11_12 = vP11_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP11_0 : Nodes.pack P 11946 22 1 1 0 = vP11_0 :=
  Nodes.first (count := 12) qP11_12 pP11_0

private noncomputable def vQ11_180 : Nat :=
  fastBlock! Q 11946 22 1 1 180 9 0

private theorem qQ11_180 : Nodes.pack (Q.drop 180) 11946 22 1 1 0 = vQ11_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ11_168 : Nat :=
  fastBlock! Q 11946 22 1 1 168 12 vQ11_180

private theorem pQ11_168 :
    Nodes.pack ((Q.drop 168).take 12) 11946 22 1 1 vQ11_180 = vQ11_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_168 : Nodes.pack (Q.drop 168) 11946 22 1 1 0 = vQ11_168 :=
  Nodes.suffix (start := 168) (count := 12) qQ11_180 pQ11_168

private noncomputable def vQ11_156 : Nat :=
  fastBlock! Q 11946 22 1 1 156 12 vQ11_168

private theorem pQ11_156 :
    Nodes.pack ((Q.drop 156).take 12) 11946 22 1 1 vQ11_168 = vQ11_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_156 : Nodes.pack (Q.drop 156) 11946 22 1 1 0 = vQ11_156 :=
  Nodes.suffix (start := 156) (count := 12) qQ11_168 pQ11_156

private noncomputable def vQ11_144 : Nat :=
  fastBlock! Q 11946 22 1 1 144 12 vQ11_156

private theorem pQ11_144 :
    Nodes.pack ((Q.drop 144).take 12) 11946 22 1 1 vQ11_156 = vQ11_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_144 : Nodes.pack (Q.drop 144) 11946 22 1 1 0 = vQ11_144 :=
  Nodes.suffix (start := 144) (count := 12) qQ11_156 pQ11_144

private noncomputable def vQ11_132 : Nat :=
  fastBlock! Q 11946 22 1 1 132 12 vQ11_144

private theorem pQ11_132 :
    Nodes.pack ((Q.drop 132).take 12) 11946 22 1 1 vQ11_144 = vQ11_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_132 : Nodes.pack (Q.drop 132) 11946 22 1 1 0 = vQ11_132 :=
  Nodes.suffix (start := 132) (count := 12) qQ11_144 pQ11_132

private noncomputable def vQ11_120 : Nat :=
  fastBlock! Q 11946 22 1 1 120 12 vQ11_132

private theorem pQ11_120 :
    Nodes.pack ((Q.drop 120).take 12) 11946 22 1 1 vQ11_132 = vQ11_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_120 : Nodes.pack (Q.drop 120) 11946 22 1 1 0 = vQ11_120 :=
  Nodes.suffix (start := 120) (count := 12) qQ11_132 pQ11_120

private noncomputable def vQ11_108 : Nat :=
  fastBlock! Q 11946 22 1 1 108 12 vQ11_120

private theorem pQ11_108 :
    Nodes.pack ((Q.drop 108).take 12) 11946 22 1 1 vQ11_120 = vQ11_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_108 : Nodes.pack (Q.drop 108) 11946 22 1 1 0 = vQ11_108 :=
  Nodes.suffix (start := 108) (count := 12) qQ11_120 pQ11_108

private noncomputable def vQ11_96 : Nat :=
  fastBlock! Q 11946 22 1 1 96 12 vQ11_108

private theorem pQ11_96 :
    Nodes.pack ((Q.drop 96).take 12) 11946 22 1 1 vQ11_108 = vQ11_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_96 : Nodes.pack (Q.drop 96) 11946 22 1 1 0 = vQ11_96 :=
  Nodes.suffix (start := 96) (count := 12) qQ11_108 pQ11_96

private noncomputable def vQ11_84 : Nat :=
  fastBlock! Q 11946 22 1 1 84 12 vQ11_96

private theorem pQ11_84 :
    Nodes.pack ((Q.drop 84).take 12) 11946 22 1 1 vQ11_96 = vQ11_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_84 : Nodes.pack (Q.drop 84) 11946 22 1 1 0 = vQ11_84 :=
  Nodes.suffix (start := 84) (count := 12) qQ11_96 pQ11_84

private noncomputable def vQ11_72 : Nat :=
  fastBlock! Q 11946 22 1 1 72 12 vQ11_84

private theorem pQ11_72 :
    Nodes.pack ((Q.drop 72).take 12) 11946 22 1 1 vQ11_84 = vQ11_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_72 : Nodes.pack (Q.drop 72) 11946 22 1 1 0 = vQ11_72 :=
  Nodes.suffix (start := 72) (count := 12) qQ11_84 pQ11_72

private noncomputable def vQ11_60 : Nat :=
  fastBlock! Q 11946 22 1 1 60 12 vQ11_72

private theorem pQ11_60 :
    Nodes.pack ((Q.drop 60).take 12) 11946 22 1 1 vQ11_72 = vQ11_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_60 : Nodes.pack (Q.drop 60) 11946 22 1 1 0 = vQ11_60 :=
  Nodes.suffix (start := 60) (count := 12) qQ11_72 pQ11_60

private noncomputable def vQ11_48 : Nat :=
  fastBlock! Q 11946 22 1 1 48 12 vQ11_60

private theorem pQ11_48 :
    Nodes.pack ((Q.drop 48).take 12) 11946 22 1 1 vQ11_60 = vQ11_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_48 : Nodes.pack (Q.drop 48) 11946 22 1 1 0 = vQ11_48 :=
  Nodes.suffix (start := 48) (count := 12) qQ11_60 pQ11_48

private noncomputable def vQ11_36 : Nat :=
  fastBlock! Q 11946 22 1 1 36 12 vQ11_48

private theorem pQ11_36 :
    Nodes.pack ((Q.drop 36).take 12) 11946 22 1 1 vQ11_48 = vQ11_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_36 : Nodes.pack (Q.drop 36) 11946 22 1 1 0 = vQ11_36 :=
  Nodes.suffix (start := 36) (count := 12) qQ11_48 pQ11_36

private noncomputable def vQ11_24 : Nat :=
  fastBlock! Q 11946 22 1 1 24 12 vQ11_36

private theorem pQ11_24 :
    Nodes.pack ((Q.drop 24).take 12) 11946 22 1 1 vQ11_36 = vQ11_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_24 : Nodes.pack (Q.drop 24) 11946 22 1 1 0 = vQ11_24 :=
  Nodes.suffix (start := 24) (count := 12) qQ11_36 pQ11_24

private noncomputable def vQ11_12 : Nat :=
  fastBlock! Q 11946 22 1 1 12 12 vQ11_24

private theorem pQ11_12 :
    Nodes.pack ((Q.drop 12).take 12) 11946 22 1 1 vQ11_24 = vQ11_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_12 : Nodes.pack (Q.drop 12) 11946 22 1 1 0 = vQ11_12 :=
  Nodes.suffix (start := 12) (count := 12) qQ11_24 pQ11_12

private noncomputable def vQ11_0 : Nat :=
  fastBlock! Q 11946 22 1 1 0 12 vQ11_12

private theorem pQ11_0 :
    Nodes.pack (Q.take 12) 11946 22 1 1 vQ11_12 = vQ11_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ11_0 : Nodes.pack Q 11946 22 1 1 0 = vQ11_0 :=
  Nodes.first (count := 12) qQ11_12 pQ11_0

theorem verifyB11 : Nodes.widePack P 11946 22 1 1 0 = Nodes.widePack Q 11946 22 1 1 0 := by
  exact (Nodes.widePack_eq P 11946 22 1 1 0).trans
    (qP11_0.trans ((show vP11_0 = vQ11_0 from rfl).trans
      (qQ11_0.symm.trans (Nodes.widePack_eq Q 11946 22 1 1 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
