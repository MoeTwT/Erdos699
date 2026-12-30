module

public import Erdos699.EightOuterSelect
public import Erdos699.EightOuterCount
public import Erdos699.EightTrioSlopes

/-! # A large high-block denominator or at least thirty-six primes

The two disjoint regions supply two distinct labels. The label
forced by the three-direction test can coincide with at most one
of them. Thus the surplus over the count of labels is at least five
whenever all the indicated reduced denominators are bounded.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Outer
open Finset Slots Residual Solo
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

def largeDen (n j : ℕ) : Prop :=
  ∃ t s : ℕ, t < 8 ∧ s ≤ t ∧ (0 < LiftDigit.Joint76.need t s ∨ region t s) ∧
    s ∈ strongMarks n j t ∧ ∃ v ∈ Focus.slopes n j t s, 2^40 < v.1

theorem trio_in_union {t s : ℕ} (ht : t < 8) (hs : s ≤ t) (hc : 0 < Trio.cost t s) :
    0 < LiftDigit.Joint76.need t s ∨ region t s := by
  have ht' := mem_range.mpr ht
  have hs' := mem_range.mpr (Nat.lt_succ_of_le hs)
  have h := (Trio.positive_cells t ht' s hs').mp hc
  rw [LiftDigit.Joint76.active t ht' s hs']
  unfold region
  omega

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem thirty_two (hd : ¬largeDen n j) :
    32 ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card := by
  obtain ⟨x,y,hx,hy,hc,hmark,_,hcase⟩ := Trio.strong_alternative hij hj hbad hr
  have hfour := hcase.resolve_left fun he =>
    hd ⟨x,y,hx,hy,trio_in_union hx hy hc,hmark,he⟩
  obtain ⟨t,s,a,b,ht,hs,ha,hb,hne,hact,hreg,hm,hm',hh,hh'⟩ := two_distinct hij hj hbad hr
  by_cases h : (x,y) = (t,s)
  · have hz : (x,y) ≠ (a,b) := fun h' => hne (h.symm.trans h')
    have hu := Focus.alternative hij hj hbad (implies_focus (by omega : 0 < n) hh')
    exact prime_surplus hij hj hbad hr hz hfour (hu.resolve_left fun he =>
      hd ⟨a,b,ha,hb,Or.inr hreg,hm',he⟩)
  have hu := Focus.alternative hij hj hbad hh
  exact prime_surplus hij hj hbad hr h hfour (hu.resolve_left fun he =>
    hd ⟨t,s,ht,hs,Or.inl hact,hm,he⟩)

theorem large_or_thirty_six : largeDen n j ∨ 36 ≤ (n.choose 8).primeFactors.card := by
  by_cases h : largeDen n j
  · exact Or.inl h
  exact Or.inr (choose_add_four hij hj hbad (thirty_two hij hj hbad hr h))

theorem stripped_alternative {K : ℕ} (hK : K ≤ 92899998) :
    largeDen n j ∨ 36 ≤ (n.choose 8 / Nat.gcd (n.choose 8) (210^K)).primeFactors.card := by
  by_cases h : largeDen n j
  · exact Or.inl h
  right
  have hs : Disjoint ((n.choose 8).primeFactors.filter fun p => 8 ≤ p) (Erdos699.Peaks.indices 8) := by
    refine disjoint_left.mpr fun p hq hp => ?_
    exact (mem_filter.mp hq).2.not_gt (mem_range.mp (mem_filter.mp hp).1)
  rw [stripped_support (Nat.choose_pos (by omega))
      (powers_survive hij hj hbad (Or.inr (Or.inl hr)) hK),
    card_union_of_disjoint hs,show (Erdos699.Peaks.indices 8).card = 4 by decide +kernel]
  exact Nat.add_le_add_right (thirty_two hij hj hbad hr h) 4

omit hbad in
theorem exclusion (hd : ¬largeDen n j) (hf : (n.choose 8).primeFactors.card < 36) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) :=
  Classical.byContradiction fun h =>
    hf.not_ge ((large_or_thirty_six hij hj h hr).resolve_left hd)

end Erdos699.Peaks.Eight.Quint.Pencil.Outer
