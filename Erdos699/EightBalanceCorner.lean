module

public import Erdos699.EightMoreSingle
public import Erdos699.EightPeakBoundary
import all Erdos699.Eight025FullCaps

/-!
# A joint obstruction at the first two rows

Only placement 1025 can leave the second row with a single mark
below the 0.15 threshold. In that placement the 2,3 corner forces
the origin above the 0.28 threshold.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Balance
open Finset Slots Nine Solo ShortSpan Residual Quartic025

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ}

variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
include hij hj hbad hr


theorem first_pair : ¬ singleBelow n j 1 150000 ∨ ¬ singleBelow n j 0 280000 := by
  have hw := slot_pack hij hj hbad
  have ht := slot_lt n
  have hd := slot_dvd n
  have hs : (Quad.pack (slot n)).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  have hn := PeakBoundary.triple_large hij hj hbad hr
  have hy : (levels n).LE (levels n) := ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  have hv := vector_le n j (slot n)
  have h87 := (lower87 hij hj hbad ht hd hw (by
    rcases hr with r|r|r <;> rw [r] <;> decide +kernel)).trans (Quad.dot_mono _ hv)
  have h118 := (lower118 hij hj hbad ht hd hw (by
    rcases hr with r|r|r <;> rw [r] <;> decide +kernel)).trans (Quad.dot_mono _ hv)
  have exclude := fun {p t : ℕ} => no_single_cap (p:=p) (t:=t) (e:=150000) hij hj hbad hr
  rcases hr with r|r|r <;> rw [r] at h87 h118 hw
  · have h : low 9 1000000 n 5 ≤ 828499 := (PeakBoundary.range2015 hin hn hy h87 h118).2.1.2.2.1
    exact Or.inl (exclude (p:=5) (by decide) (congrArg Quad.c hw) (by clear * - h; omega))
  · have h : low 9 1000000 n 3 ≤ 820199 := (PeakBoundary.range5102 hin hn hy h87 h118).2.1.2.1
    exact Or.inl (exclude (p:=3) (by decide) (congrArg Quad.b hw) (by clear * - h; omega))

  · by_cases ha : (levels n).a < 707326
    · exact Or.inl (exclude (p:=2) (by decide) (congrArg Quad.a hw) (by
        change low 9 1000000 n 2 < 707326 at ha
        clear * - ha
        omega))
    have hb := PeakBoundary.bound23 hn
    have hb' : (levels n).b < 709373 := by clear * - ha hb; omega
    exact Or.inr (no_single_cap (p:=3) hij hj hbad (Or.inr (Or.inr r)) (by decide) (congrArg Quad.b hw) (by
      change low 9 1000000 n 3 < 709373 at hb'
      clear * - hb'
      omega))

end Erdos699.Peaks.Eight.Quint.Balance
