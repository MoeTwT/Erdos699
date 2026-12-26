module

public import Erdos699.SevenJet012
public import Erdos699.SevenJet102
public import Erdos699.SevenGap
import all Erdos699.SevenWeightBound

/-!
# Weighted lower bounds at a fine level denominator

Use the degree-260 and degree-236 products already checked in column
seven. Here the denominator is variable, so that joint Padé estimates
can be combined before rounding.
-/

@[expose] public section
namespace Erdos699.Seven
open Peaks Peaks.Slots Finset
set_option exponentiation.threshold 1000000

theorem weight_bound_scaled {n F D M B C T N d : ℕ} {m pos : ℕ → ℕ}
    (hn : 2^N ≤ n) (hn14 : 14 ≤ n) (hm : ∑ s ∈ range 7, m s = M) (hM : M ≤ 600)
    (hF : 0 < F) (hb : F ≤ 2^B * n^D)
    (hB : 600+B+4000 ≤ C) (hC : C*d ≤ N*T)
    (hv : ∀ p t : ℕ, p.Prime → 7 ≤ p → t < 7 → top n 7 p ∣ n-t →
      m t * depth n 7 p ≤ F.factorization p + (7^128 : ℕ).factorization p)
    (ht : ∀ p, pos p < 7) (hd : ∀ p, top n 7 p ∣ n-pos p) :
    M*d ≤ T + D*d + ∑ p ∈ indices 7, m (pos p) * Nat.clog n (top n 7 p ^ d) := by
  have hn1 : 1 < n := by omega
  let S := ∑ p ∈ indices 7, m (pos p)*Nat.clog n (top n 7 p ^ d)
  let U := ∏ p ∈ indices 7, top n 7 p ^ m (pos p)
  have h1 : n^M ≤ 2^M * weightedBlock n m := by
    rw [← hm, weightedBlock, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    apply prod_le_prod
    intro s hs
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by have := mem_range.mp hs; omega) _
  have hl : n^M ≤ 2^C * n^D * U := by
    calc
      _ ≤ 2^M * (F * weightedToll n M pos m) :=
        h1.trans (Nat.mul_le_mul_left _ (weighted_size hn14 hm hF hv ht hd))
      _ ≤ 2^600 * ((2^B * n^D) * (2^4000 * U)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hM) (Nat.mul_le_mul
          hb (weighted_toll hM))
      _ = (2^600 * 2^B * 2^4000) * n^D * U := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by
        rw [← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) hB))
  have hu : U^d ≤ n^S := by
    unfold S U
    rw [← prod_pow, ← prod_pow_eq_pow_sum]
    apply prod_le_prod
    intro p _
    rw [← pow_mul, Nat.mul_comm (m (pos p)), pow_mul, Nat.mul_comm (m (pos p)), pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog hn1 _) _
  have hc : (2^C)^d ≤ n^T :=
    (show (2^C)^d ≤ (2^N)^T by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) hC).trans (Nat.pow_le_pow_left hn T)
  apply (Nat.pow_le_pow_iff_right hn1).mp
  rw [pow_mul, pow_add, pow_add, pow_mul]
  apply (Nat.pow_le_pow_left hl d).trans
  rw [mul_pow, mul_pow]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) hu

namespace Forest

abbrev level (d n p : ℕ) := Nat.clog n (top n 7 p ^ d)

private theorem route {n a b c : ℕ} (hu : a < 7) (hv : b < 7) (hw : c < 7)
    (hs : AtSlots n a b c) :
    ∃ pos : ℕ → ℕ, (∀ p, pos p < 7) ∧ (∀ p, top n 7 p ∣ n-pos p) ∧
      pos 2 = a ∧ pos 3 = b ∧ pos 5 = c := by
  choose f hf hg using fun p => locate (by decide : 1 ≤ 7) n p
  refine ⟨fun p => if p = 2 then a else if p = 3 then b else if p = 5 then c else f p,
    ?_, ?_, rfl, rfl, rfl⟩
  · intro p
    dsimp only
    split_ifs <;> first | assumption | exact hf _
  intro p
  dsimp only
  split_ifs with h2 h3 h5
  · subst p; exact hs.1
  · subst p; exact hs.2.1
  · subst p; exact hs.2.2
  exact hg _

private theorem terms (d n : ℕ) (pos m : ℕ → ℕ) :
    (∑ p ∈ indices 7, m (pos p) * Nat.clog n (top n 7 p ^ d)) =
      m (pos 2)*level d n 2 + m (pos 3)*level d n 3 + m (pos 5)*level d n 5 := by
  rw [show indices 7 = {2,3,5} by decide +kernel]
  simp [add_assoc,level]

theorem weight012 {n j a b c d N T : ℕ}
    (hn : 2^N ≤ n) (hT : 6800*d ≤ N*T)
    (hij : 7 < j) (hj : j ≤ n/2)
    (hb : ¬∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j))
    (hu : a < 7) (hv : b < 7) (hw : c < 7) (hs : AtSlots n a b c) :
    169*d ≤ T + m012 a*level d n 2 + m012 b*level d n 3 + m012 c*level d n 5 := by
  obtain ⟨pos,ht,hd,h2,h3,h5⟩ := route hu hv hw hs
  obtain ⟨F,hF,hB,hv'⟩ := poly012 hij hj hb
  have h := weight_bound_scaled (M := 429) (m := m012) hn (by omega)
    (by decide +kernel) (by decide) hF hB (by decide) hT hv' ht hd
  rw [terms, h2, h3, h5] at h
  omega

theorem weight102 {n j a b c d N T : ℕ}
    (hn : 2^N ≤ n) (hT : 5100*d ≤ N*T)
    (hij : 7 < j) (hj : j ≤ n/2)
    (hb : ¬∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j))
    (hu : a < 7) (hv : b < 7) (hw : c < 7) (hs : AtSlots n a b c) :
    152*d ≤ T + m102 a*level d n 2 + m102 b*level d n 3 + m102 c*level d n 5 := by
  obtain ⟨pos,ht,hd,h2,h3,h5⟩ := route hu hv hw hs
  obtain ⟨F,hF,hB,hv'⟩ := poly102 hij hj hb
  have h := weight_bound_scaled (M := 388) (m := m102) hn (by omega)
    (by decide +kernel) (by decide) hF hB (by decide) hT hv' ht hd
  rw [terms, h2, h3, h5] at h
  omega

end Forest
end Erdos699.Seven
