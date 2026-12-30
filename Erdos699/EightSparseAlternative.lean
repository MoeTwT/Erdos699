module

public import Erdos699.EightOuterAlternative
public import Erdos699.EightSparseCount
public import Erdos699.EightSparseDirections
public import Erdos699.EightSparseRow

/-! # A row test from the size of a single prime power

Count the primes in a cell before projecting to slopes. In a sparse cell
one large reduced denominator must then account for a significant part
of the product. The second block of the corresponding prime power in
the row index can be checked without the column index.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Outer
open Finset Slots Residual Solo Conic025
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1000000000

def eligible (n p : ℕ) : Prop :=
  p ∈ (n.choose 8).primeFactors ∧ 8 < p ∧
    n^1633 < (top n 8 p)^1000000 ∧
    2^40 < (n % (top n 8 p)^2) / top n 8 p ∧
    (n % (top n 8 p)^2) / top n 8 p < top n 8 p ∧
    2^40 * top n 8 p < n

def witnessAt (n j t s : ℕ) : Prop :=
  ∃ p ∈ cellSet n j t s, 2^40 < (Focus.slope n j p).1 ∧ eligible n p

theorem of_sparse {n j t s : ℕ} (h : ∃ p ∈ cellSet n j t s,
    2^40 < (Focus.slope n j p).1 ∧ n^1633 < (top n 8 p)^1000000) :
    witnessAt n j t s := by
  obtain ⟨p,hp,hd,hq⟩ := h
  obtain ⟨hf,h8⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1
  exact ⟨p,hp,hd,hf,h8,hq,sparse_row hp hd⟩

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad

theorem count_both {t s a b : ℕ} (hne : (t,s) ≠ (a,b)) :
    strongCount n j + (cellSet n j t s).card + (cellSet n j a b).card + 2 ≤
      (n.choose 8).primeFactors.card := by
  have hc := two_cell_bound hij hj hbad hne
  have hf := choose_add_four hij hj hbad
    (le_refl ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card)
  omega

include hr

theorem witness_or_surplus :
    (∃ t s : ℕ, t < 8 ∧ s ≤ t ∧ (0 < LiftDigit.Joint76.need t s ∨ region t s) ∧
      s ∈ strongMarks n j t ∧ witnessAt n j t s) ∨
    strongCount n j + 9 ≤ (n.choose 8).primeFactors.card := by
  obtain ⟨x,y,hx,hy,hc,hm,hx3⟩ := Trio.triple_strong hij hj hbad hr
  by_cases h3 : (cellSet n j x y).card ≤ 3
  · exact Or.inl ⟨x,y,hx,hy,trio_in_union hx hy hc,hm,
      of_sparse (trio_sparse hij hj hbad hx3 h3)⟩
  obtain ⟨t,s,a,b,ht,hs,ha,hb,hne,hact,hreg,hm₁,hm₂,hh₁,hh₂⟩ := two_distinct hij hj hbad hr
  by_cases he : (x,y) = (t,s)
  · have hz : (x,y) ≠ (a,b) := fun h => hne (he.symm.trans h)
    by_cases h2 : (cellSet n j a b).card ≤ 2
    · exact Or.inl ⟨a,b,ha,hb,Or.inr hreg,hm₂,
        of_sparse (pair_sparse hij hj hbad (implies_focus (by omega : 0 < n) hh₂) h2)⟩
    exact Or.inr (by have := count_both hij hj hbad hz; omega)
  by_cases h2 : (cellSet n j t s).card ≤ 2
  · exact Or.inl ⟨t,s,ht,hs,Or.inl hact,hm₁,of_sparse (pair_sparse hij hj hbad hh₁ h2)⟩
  exact Or.inr (by have := count_both hij hj hbad he; omega)

theorem single_power (hf : (n.choose 8).primeFactors.card < 36) : ∃ p, eligible n p := by
  rcases witness_or_surplus hij hj hbad hr with ⟨_,_,_,_,_,_,p,_,_,hp⟩|hc
  · exact ⟨p,hp⟩
  have := twenty_seven_strong_5102 hij hj hbad hr
  omega

theorem two_powers_of_low_surplus
    (hf : (n.choose 8).primeFactors.card < strongCount n j + 6) :
    ∃ p r, p ≠ r ∧ eligible n p ∧ eligible n r := by
  obtain ⟨t,s,a,b,_,_,_,_,hne,_,_,_,_,hh,hh'⟩ := two_distinct hij hj hbad hr
  have hh₂ := implies_focus (by omega : 0 < n) hh'
  have hc := count_both hij hj hbad hne
  have pos (x y : ℕ) (h : Focus.heavy n j x y) : 0 < (cellSet n j x y).card := by
    by_contra h0
    obtain ⟨p,hp,_⟩ := pair_sparse hij hj hbad h (by omega)
    exact h0 (card_pos.mpr ⟨p,hp⟩)
  have ht := pos t s hh
  have ha := pos a b hh₂
  obtain ⟨p,hp,_,hp'⟩ := of_sparse (pair_sparse hij hj hbad hh (by omega))
  obtain ⟨r,hr',_,hr''⟩ := of_sparse (pair_sparse hij hj hbad hh₂ (by omega))
  refine ⟨p,r,?_,hp',hr''⟩
  rintro rfl
  obtain ⟨_,_,ht₁,hs₁⟩ := cell_prime hp
  obtain ⟨_,_,ha₁,hb₁⟩ := cell_prime hr'
  exact hne (Prod.ext (ht₁.symm.trans ha₁) (hs₁.symm.trans hb₁))

theorem two_powers (hf : (n.choose 8).primeFactors.card < 33) :
    ∃ p r, p ≠ r ∧ eligible n p ∧ eligible n r := by
  have := twenty_seven_strong_5102 hij hj hbad hr
  exact two_powers_of_low_surplus hij hj hbad hr (by omega)

omit hbad in
theorem row_exclusion
    (h₁ : (n.choose 8).primeFactors.card < 36 ∧ (¬∃ p, eligible n p) ∨
          (n.choose 8).primeFactors.card < 33 ∧ (¬∃ p r, p ≠ r ∧ eligible n p ∧ eligible n r)) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra h
  rcases h₁ with ⟨hc,hw⟩|⟨hc,hw⟩
  · exact hw (single_power hij hj h hr hc)
  exact hw (two_powers hij hj h hr hc)

end Erdos699.Peaks.Eight.Quint.Pencil.Outer
