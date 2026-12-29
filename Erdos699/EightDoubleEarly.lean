module

public import Erdos699.EightDoubleSound

/-! # Checking the simple-point obstruction before the last two sections -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxHeartbeats 1600000

def simple2 (A B : Row) : Bool :=
  decide (A.singles+B.singles ≤ 3) || A.singles == 0 || B.singles == 0

def simple3 (A B C : Row) : Bool :=
  let n := A.singles+B.singles+C.singles
  decide (n ≤ 3) || (A.singles == n) || (B.singles == n) || (C.singles == n)

theorem simple_early {A B C D : Row} (hp : simplePattern A B C D = true) :
    simple2 A B = true ∧ simple3 A B C = true := by
  simp only [simplePattern, simple2, simple3, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    at hp ⊢
  omega

def scanThird8 (seventh : ℕ → List Row) (p : FinalTest) (A B C : Row) : Bool :=
  !(simple3 A B C) || scanThird seventh 8 p A B C

def scanOne8 (sixth seventh : ℕ → List Row) (p : FinalTest) (A : Row) : Bool :=
  (freeRows 4 8).all fun B => !(simple2 A B) || !(freeFit2 8 A B) ||
    (sixth (3*B.first-2*A.first)).all (scanThird8 seventh p A B)

theorem scanOne8_sound {sixth seventh : ℕ → List Row} {p : FinalTest} {A : Row}
    (h : scanOne8 sixth seventh p A = true) : scanOne sixth seventh 8 p A = true := by
  apply List.all_eq_true.mpr
  intro B hb
  have hB := List.all_eq_true.mp h B hb
  by_cases h2 : freeFit2 8 A B = true
  · simp only [h2, Bool.not_true, Bool.or_false, Bool.false_or] at hB ⊢
    apply List.all_eq_true.mpr
    intro C hc
    by_cases h3 : freeFit3 8 A B C = true
    · simp only [scanThird, h3, Bool.not_true, Bool.false_or]
      apply List.all_eq_true.mpr
      intro D hd
      by_cases hp : simplePattern A B C D = true
      · obtain ⟨hs2, hs3⟩ := simple_early hp
        simp only [hs2, Bool.not_true, Bool.false_or] at hB
        have hC := List.all_eq_true.mp hB C hc
        simp only [scanThird8, hs3, scanThird, h3, Bool.not_true, Bool.false_or] at hC
        exact List.all_eq_true.mp hC D hd
      simp [scanLast, hp]
    simp [scanThird, h3]
  simp [h2]

end Erdos699.Peaks.Eight.Quint.Wide
