module

public import Erdos699.EightGrowth
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Count rows using the full power gap between rows in one class

Iterating a single inequality along the ordered rows avoids rounding
up the number of rows separately in each doubling of the logarithm.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Finset Nine

set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1000000

private theorem steps_cover (t k : ℕ) (h : 93*t ≤ 58*k) :
    2^t * 119302^k ≤ 183823^k := by
  apply (Nat.pow_le_pow_iff_left (by decide : 93 ≠ 0)).mp
  calc
    _ = 2^(93*t) * (119302^93)^k := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm t, ← pow_mul, Nat.mul_comm k, pow_mul 119302]
    _ ≤ 2^(58*k) * (119302^93)^k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)
    _ = (2^58 * 119302^93)^k := by rw [mul_pow, pow_mul]
    _ ≤ (183823^93)^k := Nat.pow_le_pow_left (by decide +kernel) k
    _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]

private theorem count_chain {s : Finset ℕ} {A t k : ℕ} (hA : 0 < A)
    (hcover : 2^t * 119302^k ≤ 183823^k)
    (hbox : ∀ n ∈ s, A ≤ n ∧ n < A^(2^t))
    (hg : ∀ n ∈ s, ∀ m ∈ s, n < m → n^183823 ≤ m^119302) :
    s.card ≤ k := by
  by_contra! hs
  let f := s.orderEmbOfFin rfl
  let z : Fin s.card := ⟨0,by omega⟩
  have hf (i : Fin s.card) : f i ∈ s := s.orderEmbOfFin_mem rfl i
  have chain (i : ℕ) (hi : i < s.card) :
      (f z)^(183823^i) ≤ (f ⟨i,hi⟩)^(119302^i) := by
    induction i with
    | zero => simp [z]
    | succ i ih =>
      have hlt : f ⟨i,by omega⟩ < f ⟨i+1,hi⟩ := f.strictMono (by exact Nat.lt_succ_self i)
      have ht := hg _ (hf _) _ (hf _) hlt
      rw [pow_succ 183823 i, pow_mul, pow_succ 119302 i, Nat.mul_comm (119302^i), pow_mul]
      refine (Nat.pow_le_pow_left (ih (by omega)) 183823).trans ?_
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      exact Nat.pow_le_pow_left ht _
  have hu := Nat.pow_lt_pow_left (hbox _ (hf ⟨k,hs⟩)).2
    (pow_ne_zero k (by decide : 119302 ≠ 0))
  rw [← pow_mul] at hu
  exact hu.not_ge ((Nat.pow_le_pow_right hA hcover).trans
    ((Nat.pow_le_pow_left (hbox _ (hf z)).1 _).trans (chain k hs)))

theorem count_power_classes {s : Finset ℕ} (t k : ℕ) (placements : List Quad)
    (hcover : 2^t * 119302^k ≤ 183823^k)
    (hc : ∀ n ∈ s, residues n 3 ∈ placements)
    (hbad : ∀ n ∈ s, n < 2^(100000000 * 2^t) ∧ ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ k * placements.length := by
  have hmem (n : ℕ) (hn : n ∈ s) : residues n 3 ∈ placements.toFinset :=
    List.mem_toFinset.mpr (hc n hn)
  refine le_trans (card_le_mul_card_image_of_maps_to hmem k ?_)
    (Nat.mul_le_mul_left _ placements.toFinset_card_le)
  intro b _
  refine count_chain (A:=2^100000000) (pow_pos (by decide) _) hcover ?_ ?_
  · intro n hn
    obtain ⟨hu,j,hij,hj,h⟩ := hbad n (mem_filter.mp hn).1
    rw [pow_mul] at hu
    exact ⟨large hij hj h,hu⟩
  · intro n hn m hm hlt
    obtain ⟨_,j,hij,hj,h⟩ := hbad n (mem_filter.mp hn).1
    obtain ⟨_,l,hil,hl,h'⟩ := hbad m (mem_filter.mp hm).1
    have he := (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
    exact (same_growth_sharp hij hj h hil hl h' hlt he).trans
      (Nat.pow_le_pow_left (Nat.sub_le m n) _)

theorem count_scaled_classes {s : Finset ℕ} (t : ℕ) (placements : List Quad)
    (hc : ∀ n ∈ s, residues n 3 ∈ placements)
    (hbad : ∀ n ∈ s, n < 2^(100000000 * 2^t) ∧ ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ ((93*t + 57)/58) * placements.length :=
  count_power_classes t _ placements (steps_cover _ _ (by omega)) hc hbad

end Erdos699.Peaks.Eight
