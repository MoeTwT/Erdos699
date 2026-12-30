module

public import Erdos699.EightJetThreeRows
public import Erdos699.EightJetHoles3

/-! # Transferring score bounds with missing marks on rows two, five, six and seven -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000

abbrev FourHoles := Finset ℕ × TripleHoles

def omitFour (g : FourHoles) (t : ℕ) : Finset ℕ :=
  if t = 5 then range (t+1) \ g.1 else omitThree 2 g.2 t

def fitsFour (g : FourHoles) (a d b c : Finset ℕ) : Prop :=
  a ⊆ omitFour g 2 ∧ d ⊆ omitFour g 5 ∧ b ⊆ omitFour g 6 ∧ c ⊆ omitFour g 7

instance (g : FourHoles) (a d b c : Finset ℕ) : Decidable (fitsFour g a d b c) := by
  unfold fitsFour
  infer_instance

def blockedFour (n j : ℕ) (g : Bool → FourHoles) : Prop :=
  ∀ u, ¬fitsFour (g u) (strongMarks n j 2) (strongMarks n j 5)
    (strongMarks n j 6) (strongMarks n j 7)

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)

include hij hj hbad hr in
theorem rejectFour (g : Bool → FourHoles) (S : Sites) (w : Bool → Plan) (B z : ℕ)
    {q : Quad}
    (hprice : Quad.dot q (levels n) < z)
    (hp : ∀ u, (⟨(w u).r 5, (w u).r 1, (w u).r 0, (w u).r 2⟩ : Quad) = q)
    (ht : ∀ u, z ≤ (w u).demand B ((w u).fee (omitFour (g u))))
    (hf : ∀ u, (w u).fitsSites (omitFour (g u)) (oriented S u))
    (hg : ∀ u ∈ S, u.2.1 ≤ u.1 ∧ u.1 ≤ 7)
    (hc : ∀ l, 8 ≤ l → l ≤ n →
      (S.map fun u => u.2.2 * score n l (u.1,u.2.1)).sum ≤ B) :
    blockedFour n j g := by
  intro u he
  have hs : ((oriented S u).map fun r => r.2.2 * score n j (r.1,r.2.1)).sum ≤ B := by
    cases u
    · exact hc j hij.le (by omega)
    rw [oriented, ite_eq_left rfl, mirrored_sum hij hj S hg]
    exact hc (n-j) (by omega) (by omega)
  have hu (t : ℕ) (_ : t < 8) : omitFour (g u) t ⊆ range (t+1) := by
    unfold omitFour omitThree mask
    split_ifs <;> first | exact sdiff_subset | exact Subset.rfl
  have hm (t : ℕ) (ht' : t < 8) : strongMarks n j t ⊆ omitFour (g u) t := by
    by_cases h2 : t = 2
    · subst t
      exact he.1
    by_cases h5 : t = 5
    · subst t
      exact he.2.1
    by_cases h6 : t = 6
    · subst t
      exact he.2.2.1
    by_cases h7 : t = 7
    · subst t
      exact he.2.2.2
    simpa [omitFour, omitThree, mask, h2, h5, h6, h7] using strong_sub_grid hij hj hbad ht'
  have hl := cover_sites hij hj hbad hr (w u) (omitFour (g u)) (oriented S u) hu hm (hf u) hs
  rw [hp u] at hl
  exact (Nat.not_le_of_lt hprice) ((ht u).trans hl)

def gNarrowOld (u : Bool) : TripleHoles := (∅,g616572 u)

include hij hj hbad hr in
theorem closedNarrowOld : blockedThree 2 n j gNarrowOld := by
  intro u hu
  exact closed616572 hij hj hbad hr u ⟨hu.2.1,hu.2.2⟩

def gNarrow2075 (u : Bool) : TripleHoles := if u then ({2},∅,{2}) else ({0},∅,{5})
def gNarrow216065 (u : Bool) : TripleHoles := if u then ({1},{1,6},∅) else ({1},{0,5},∅)
def gNarrow216061 (u : Bool) : TripleHoles := if u then ({1},{5,6},∅) else ({1},{0,1},∅)
def gNarrow206172 (u : Bool) : TripleHoles := if u then ({2},{5},{5}) else ({0},{1},{2})
def gNarrow206572 (u : Bool) : TripleHoles := if u then ({2},{1},{5}) else ({0},{5},{2})
def gNarrow21606672 (u : Bool) : TripleHoles := if u then ({1},{0,6},{5}) else ({1},{0,6},{2})
def gNarrow61657071 (u : Bool) : TripleHoles := if u then (∅,{1,5},{6,7}) else (∅,{1,5},{0,1})
def gNarrow20606672 (u : Bool) : TripleHoles := if u then ({2},{0,6},{5}) else ({0},{0,6},{2})
def gNarrow20617176 (u : Bool) : TripleHoles := if u then ({2},{5},{1,6}) else ({0},{1},{1,6})
def gNarrow20656676 (u : Bool) : TripleHoles := if u then ({2},{0,1},{1}) else ({0},{5,6},{6})
def gNarrow20606576 (u : Bool) : TripleHoles := if u then ({2},{1,6},{1}) else ({0},{0,5},{6})
def gNarrow2061707177 (u : Bool) : TripleHoles := if u then ({2},{5},{0,6,7}) else ({0},{1},{0,1,7})
def gNarrow216066707176 (u : Bool) : TripleHoles := if u then ({1},{0,6},{1,6,7}) else ({1},{0,6},{0,1,6})
def gNarrow206566707177 (u : Bool) : TripleHoles := if u then ({2},{0,1},{0,6,7}) else ({0},{5,6},{0,1,7})
def gNarrow206166707677 (u : Bool) : TripleHoles := if u then ({2},{0,5},{0,1,7}) else ({0},{1,6},{0,6,7})
def gNarrow206066717677 (u : Bool) : TripleHoles := if u then ({2},{0,6},{0,1,6}) else ({0},{0,6},{1,6,7})
def gNarrow206066707677 (u : Bool) : TripleHoles := if u then ({2},{0,6},{0,1,7}) else ({0},{0,6},{0,6,7})
def gNarrow206066707177 (u : Bool) : TripleHoles := if u then ({2},{0,6},{0,6,7}) else ({0},{0,6},{0,1,7})
def gNarrow206066707176 (u : Bool) : TripleHoles := if u then ({2},{0,6},{1,6,7}) else ({0},{0,6},{0,1,6})
def gNarrow206065707177 (u : Bool) : TripleHoles := if u then ({2},{1,6},{0,6,7}) else ({0},{0,5},{0,1,7})
def gNarrow206061707677 (u : Bool) : TripleHoles := if u then ({2},{5,6},{0,1,7}) else ({0},{0,1},{0,6,7})
def gNarrow21526066707177 (u : Bool) : FourHoles := if u then ({3},{1},{0,6},{0,6,7}) else ({2},{1},{0,6},{0,1,7})
def gNarrow21516066707177 (u : Bool) : FourHoles := if u then ({4},{1},{0,6},{0,6,7}) else ({1},{1},{0,6},{0,1,7})
def gNarrowSample (u : Bool) : FourHoles := if u then ({0,1,2,5},{1},{0,6},{0,6,7}) else ({0,3,4,5},{1},{0,6},{0,1,7})

def narrowCore : List (Bool → TripleHoles) :=
  [gNarrow2075,
   gNarrow216065,
   gNarrow216061,
   gNarrow206172,
   gNarrow206572,
   gNarrow21606672,
   gNarrow61657071,
   gNarrow20606672,
   gNarrowOld,
   gNarrow20617176,
   gNarrow20656676,
   gNarrow20606576,
   gNarrow2061707177,
   gNarrow216066707176,
   gNarrow206566707177,
   gNarrow206166707677,
   gNarrow206066717677,
   gNarrow206066707677,
   gNarrow206066707177,
   gNarrow206066707176,
   gNarrow206065707177,
   gNarrow206061707677]

def narrowLast : List (Bool → FourHoles) :=
  [gNarrow21526066707177,
   gNarrow21516066707177,
   gNarrowSample]

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
