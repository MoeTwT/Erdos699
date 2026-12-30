module

public import Erdos699.EightJetGapBase

/-! # Simultaneous exclusions on the sixth row and another row -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000000000

def pairMask (r : ℕ) (g : Holes) (t : ℕ) : Finset ℕ :=
  if t = 6 then range (t+1) \ g.1 else
  if t = r then range (t+1) \ g.2 else range (t+1)

def compatible (r : ℕ) (g : Holes) (a b : Finset ℕ) : Prop :=
  a ⊆ pairMask r g 6 ∧ b ⊆ pairMask r g r

instance (r : ℕ) (g : Holes) (a b : Finset ℕ) : Decidable (compatible r g a b) := by
  unfold compatible
  infer_instance

def forbidden (r n j : ℕ) (g : Bool → Holes) : Prop :=
  ∀ u, ¬compatible r (g u) (strongMarks n j 6) (strongMarks n j r)

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)

include hij hj hbad in
theorem forbidden_of_six (r : ℕ) {g : Bool → Holes} (hg : ∀ u, (g u).2 = ∅)
    (hb : blocked n j g) : forbidden r n j g := by
  intro u h
  apply hb u
  refine ⟨h.1, ?_⟩
  simpa [mask, hg] using strong_sub_grid hij hj hbad (by decide : 7 < 8)

include hij hj hbad hr in
theorem reject_pair (r : ℕ) (g : Bool → Holes) (S : Sites) (w : Bool → Plan) (B z : ℕ)
    {q : Quad}
    (hprice : Quad.dot q (levels n) < z)
    (hp : ∀ u, (⟨(w u).r 5, (w u).r 1, (w u).r 0, (w u).r 2⟩ : Quad) = q)
    (ht : ∀ u, z ≤ (w u).demand B ((w u).fee (pairMask r (g u))))
    (hf : ∀ u, (w u).fitsSites (pairMask r (g u)) (oriented S u))
    (hg : ∀ u ∈ S, u.2.1 ≤ u.1 ∧ u.1 ≤ 7)
    (hc : ∀ l, 8 ≤ l → l ≤ n →
      (S.map fun u => u.2.2 * score n l (u.1,u.2.1)).sum ≤ B) :
    forbidden r n j g := by
  intro u he
  have hs : ((oriented S u).map fun r => r.2.2 * score n j (r.1,r.2.1)).sum ≤ B := by
    cases u
    · exact hc j hij.le (by omega)
    rw [oriented, ite_eq_left rfl, mirrored_sum hij hj S hg]
    exact hc (n-j) (by omega) (by omega)
  have hu (t : ℕ) (_ : t < 8) : pairMask r (g u) t ⊆ range (t+1) := by
    unfold pairMask
    split_ifs <;> first | exact sdiff_subset | exact Subset.rfl
  have hm (t : ℕ) (ht' : t < 8) : strongMarks n j t ⊆ pairMask r (g u) t := by
    by_cases h6 : t = 6
    · subst t
      exact he.1
    by_cases hrow : t = r
    · subst t
      exact he.2
    simpa [pairMask, h6, hrow] using strong_sub_grid hij hj hbad ht'
  have hl := cover_sites hij hj hbad hr (w u) (pairMask r (g u)) (oriented S u) hu hm (hf u) hs
  rw [hp u] at hl
  exact (Nat.not_le_of_lt hprice) ((ht u).trans hl)

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
