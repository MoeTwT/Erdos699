module

public import Erdos699.EightSpanCrossProfile
public import Erdos699.EightOrdTwoAC
public import Erdos699.EightOrdTwoBounds
public import Erdos699.EightOrdTwoSubsets
import all Erdos699.EightResidualBounds

/-! # Subset bounds for the two families of rows -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine Slots

set_option maxHeartbeats 2400000

private theorem duo_profile {x : Quad}
    (h : (700000 ≤ x.a ∧ 555000 ≤ x.b ∧ 610000 ≤ x.c ∧ 637000 ≤ x.d ∧ 2720000 ≤ x.sum) ∨
       (700000 ≤ x.a ∧ 630000 ≤ x.b ∧ 650000 ≤ x.c ∧ 610001 ≤ x.d ∧ 2720000 ≤ x.sum))
    (g : 1330000 ≤ x.a+x.b ∧ 1450000 ≤ x.a+x.c ∧ 1180000 ≤ x.b+x.c ∧
      1350000 ≤ x.a+x.d ∧ 1265000 ≤ x.c+x.d ∧ 2100000 ≤ x.a+x.c+x.d)
    (u : 1475000 ≤ x.a+x.c) :
    (637000 ≤ x.d ∧ 610000 ≤ x.c ∧ 555000 ≤ x.b → Profile sums0612 x) ∧
    (630000 ≤ x.b ∧ 650000 ≤ x.c → Profile sums0216 x) := by
  unfold Quad.sum at h
  constructor
  · rintro hmin ⟨a,b,c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      norm_num [readBound, sums0612, Mark.part, List.getD] <;> omega
  · rintro hmin ⟨a,b,c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      norm_num [readBound, sums0216, Mark.part, List.getD] <;> omega

theorem cross_profile_of_failure {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Duo (residues n 3) ∨ placement (residues n 3)) :
    Profile (crossTable (residues n 3)) (levels n) := by
  rcases hr with hr|hr
  · obtain ⟨pos,ht,hd,hw⟩ := Residual.positions hij hj hbad (rfl : residues n 3 = residues n 3)
    have hs : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
      ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
        Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
    have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
    rw [hw] at hin
    rcases hr with r|r
    · rw [r] at hw hin ⊢
      have l := Ord0612.levels_lower hij hj hbad ht hd hw hin
      exact (duo_profile (.inl l) (Ord0612.levels_subsets hij hj hbad ht hd hw hin)
        (Ord0612.levels_ac hij hj hbad ht hd hw hin)).1 ⟨l.2.2.2.1,l.2.2.1,l.2.1⟩
    · rw [r] at hw hin ⊢
      have l := Ord0216.levels_lower hij hj hbad ht hd hw hin
      exact (duo_profile (.inr l) (Ord0216.levels_subsets hij hj hbad ht hd hw hin)
        (Ord0216.levels_ac hij hj hbad ht hd hw hin)).2 ⟨l.2.1,l.2.2.1⟩
  · have h := (profile_of_failure hij hj hbad hr).2
    rcases hr with r|r|r <;> rw [r] at h ⊢ <;> exact h

end Erdos699.Peaks.Eight.ShortSpan.Three
