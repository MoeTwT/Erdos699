module

public import Erdos699.EightJetCoverSites
public import Erdos699.EightJetMirror
public import Erdos699.EightClippedPrice

/-! # Excluding a prescribed singleton row in both orientations -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.SingleRow
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000000000

def column (i a : ℕ) (flip : Bool) : ℕ := if flip then i-a else a

def layout (i a : ℕ) (flip : Bool) (t : ℕ) : Finset ℕ :=
  if t = i then {column i a flip} else range (t+1)

def support (S : Sites) (flip : Bool) : Sites := if flip then mirrored S else S

def excluded (n j i a : ℕ) : Prop :=
  ∀ flip, strongMarks n j i ≠ {column i a flip}

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem reject (i a : ℕ) (ha : a ≤ i) (S : Sites) (w : Bool → Plan) (B z : ℕ)
    {q : Quad}
    (hprice : Quad.dot q (levels n) < z)
    (hp : ∀ u, (⟨(w u).r 5, (w u).r 1, (w u).r 0, (w u).r 2⟩ : Quad) = q)
    (ht : ∀ u, z ≤ (w u).demand B ((w u).fee (layout i a u)))
    (hf : ∀ u, (w u).fitsSites (layout i a u) (support S u))
    (hg : ∀ u ∈ S, u.2.1 ≤ u.1 ∧ u.1 ≤ 7)
    (hc : ∀ l, 8 ≤ l → l ≤ n →
      (S.map fun u => u.2.2 * score n l (u.1,u.2.1)).sum ≤ B) :
    excluded n j i a := by
  intro u he
  have hs : ((support S u).map fun r => r.2.2 * score n j (r.1,r.2.1)).sum ≤ B := by
    cases u
    · exact hc j hij.le (by omega)
    rw [support, ite_eq_left rfl, mirrored_sum hij hj S hg]
    exact hc (n-j) (by omega) (by omega)
  have hu (t : ℕ) (_ : t < 8) : layout i a u t ⊆ range (t+1) := by
    by_cases h : t = i
    · subst t
      rw [layout, ite_eq_left rfl, singleton_subset_iff, mem_range]
      unfold column
      split <;> omega
    simpa only [layout, ite_eq_right h] using (Subset.rfl : range (t+1) ⊆ range (t+1))
  have hm (t : ℕ) (ht' : t < 8) : strongMarks n j t ⊆ layout i a u t := by
    by_cases h : t = i
    · subst t
      rw [layout, ite_eq_left rfl, he]
    simpa only [layout, ite_eq_right h] using strong_sub_grid hij hj hbad ht'
  have hl := cover_sites hij hj hbad hr (w u) (layout i a u) (support S u) hu hm (hf u) hs
  rw [hp u] at hl
  exact (Nat.not_le_of_lt hprice) ((ht u).trans hl)

theorem two {i : ℕ} (hi : i < 8) (hc : ∀ a ≤ i, strongMarks n j i ≠ {a}) :
    2 ≤ (strongMarks n j i).card := by
  by_contra! h
  obtain ⟨a,ha⟩ := card_eq_one.mp (le_antisymm (Nat.le_of_lt_succ h)
    (strong_one hij hj hbad (Or.inr (Or.inl hr)) hi))
  have hs := strong_sub_grid hij hj hbad hi
  rw [ha, singleton_subset_iff, mem_range] at hs
  exact hc a (Nat.le_of_lt_succ hs) ha

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.SingleRow
