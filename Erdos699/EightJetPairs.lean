module

public import Erdos699.EightJetCoverSites
public import Erdos699.EightJetMirror

/-! # A price certificate ruling out two simultaneous weak positions -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
open Finset Nine Solo ShortSpan TwentyThree Geo Slots JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000000000

def outsidePair (a b : GridPt) (t : ℕ) : Finset ℕ :=
  (range (t+1)).filter (fun s => (t,s) ≠ a ∧ (t,s) ≠ b)

def turnSites (S : Sites) (u : Bool) : Sites := if u then mirrored S else S

/-- A single jet certificate is enough for both orientations of a pair. -/
theorem force_pair {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
    (a b : Bool → GridPt) (S : Sites) (w : Bool → Plan) (B z : ℕ)
    {q : Quad}
    (hprice : Quad.dot q (levels n) < z)
    (hp : ∀ u, (⟨(w u).r 5, (w u).r 1, (w u).r 0, (w u).r 2⟩ : Quad) = q)
    (ht : ∀ u, z ≤ (w u).demand B ((w u).fee (outsidePair (a u) (b u))))
    (hf : ∀ u, (w u).fitsSites (outsidePair (a u) (b u)) (turnSites S u))
    (hg : ∀ u ∈ S, u.2.1 ≤ u.1 ∧ u.1 ≤ 7)
    (hc : ∀ l, 8 ≤ l → l ≤ n →
      (S.map fun u => u.2.2 * score n l (u.1,u.2.1)).sum ≤ B) :
    ∀ u, (a u).2 ∈ strongMarks n j (a u).1 ∨ (b u).2 ∈ strongMarks n j (b u).1 := by
  intro u
  by_contra h
  have hs : ((turnSites S u).map fun r => r.2.2 * score n j (r.1,r.2.1)).sum ≤ B := by
    cases u
    · exact hc j hij.le (by omega)
    rw [turnSites, ite_eq_left rfl, mirrored_sum hij hj S hg]
    exact hc (n-j) (by omega) (by omega)
  have hu (t : ℕ) (_ : t < 8) : outsidePair (a u) (b u) t ⊆ range (t+1) :=
    filter_subset _ _
  have hm (t : ℕ) (ht' : t < 8) : strongMarks n j t ⊆ outsidePair (a u) (b u) t := by
    intro y hy
    refine mem_filter.mpr ⟨strong_sub_grid hij hj hbad ht' hy, ?_, ?_⟩
    · intro he
      apply h
      left
      rw [← he]
      exact hy
    · intro he
      apply h
      right
      rw [← he]
      exact hy
  have hl := cover_sites hij hj hbad hr (w u) (outsidePair (a u) (b u)) (turnSites S u) hu hm (hf u) hs
  rw [hp u] at hl
  exact (Nat.not_le_of_lt hprice) ((ht u).trans hl)

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
