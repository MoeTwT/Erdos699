module

public import Erdos699.EightJetCoverSites
public import Erdos699.EightJetMirror
public import Erdos699.EightClippedPrice

/-! # Using reflected punctures on rows six and seven -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000000000

abbrev Holes := Finset ℕ × Finset ℕ

def mask (g : Holes) (t : ℕ) : Finset ℕ :=
  if t = 6 then range (t+1) \ g.1 else
  if t = 7 then range (t+1) \ g.2 else range (t+1)

def allowed (g : Holes) (a b : Finset ℕ) : Prop :=
  a ⊆ mask g 6 ∧ b ⊆ mask g 7

instance (g : Holes) (a b : Finset ℕ) : Decidable (allowed g a b) := by
  unfold allowed
  infer_instance

def blocked (n j : ℕ) (g : Bool → Holes) : Prop :=
  ∀ u, ¬allowed (g u) (strongMarks n j 6) (strongMarks n j 7)

def oriented (S : Sites) (u : Bool) : Sites := if u then mirrored S else S

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem reject (g : Bool → Holes) (S : Sites) (w : Bool → Plan) (B z : ℕ)
    {q : Quad}
    (hprice : Quad.dot q (levels n) < z)
    (hp : ∀ u, (⟨(w u).r 5, (w u).r 1, (w u).r 0, (w u).r 2⟩ : Quad) = q)
    (ht : ∀ u, z ≤ (w u).demand B ((w u).fee (mask (g u))))
    (hf : ∀ u, (w u).fitsSites (mask (g u)) (oriented S u))
    (hg : ∀ u ∈ S, u.2.1 ≤ u.1 ∧ u.1 ≤ 7)
    (hc : ∀ l, 8 ≤ l → l ≤ n →
      (S.map fun u => u.2.2 * score n l (u.1,u.2.1)).sum ≤ B) :
    blocked n j g := by
  intro u he
  have hs : ((oriented S u).map fun r => r.2.2 * score n j (r.1,r.2.1)).sum ≤ B := by
    cases u
    · exact hc j hij.le (by omega)
    rw [oriented, ite_eq_left rfl, mirrored_sum hij hj S hg]
    exact hc (n-j) (by omega) (by omega)
  have hu (t : ℕ) (_ : t < 8) : mask (g u) t ⊆ range (t+1) := by
    unfold mask
    split_ifs <;> first | exact sdiff_subset | exact Subset.rfl
  have hm (t : ℕ) (ht' : t < 8) : strongMarks n j t ⊆ mask (g u) t := by
    by_cases h6 : t = 6
    · subst t
      exact he.1
    by_cases h7 : t = 7
    · subst t
      exact he.2
    simpa [mask, h6, h7] using strong_sub_grid hij hj hbad ht'
  have hl := cover_sites hij hj hbad hr (w u) (mask (g u)) (oriented S u) hu hm (hf u) hs
  rw [hp u] at hl
  exact (Nat.not_le_of_lt hprice) ((ht u).trans hl)

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
