module

public import Erdos699.EightPascalBlock
public import Erdos699.EightFreeRowProducts5102

/-! # Complementary factorizations in the normalized Pascal block

For every row k < 8, retain any divisor A of n-k with no prime below 8.
The gcd of A with a normalized entry and its gcd with j-a multiply
to A, with no overlapping primes. Multiplying over the row recovers
A to the exact power k. In placement 5102 we may take all of n-6.
-/

@[expose] public section
namespace Erdos699.PascalBlock
open Finset Peaks.Eight RowProduct
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {n j k a A : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))

include hij hj hbad

theorem complement_eight (hk : k < 8) (ha : a ≤ k) (hd : A ∣ n-k)
    (hs : ∀ p : ℕ, p.Prime → p ∣ A → 8 ≤ p) :
    Nat.gcd A (entry n 8 j k a) * Nat.gcd A (j-a) = A := by
  apply complement hij.le hj hk ha hd
  intro p hp hA
  have h8 := hs p hp hA
  have hgt : 8 < p := lt_of_le_of_ne h8 (by rintro rfl; exact absurd hp (by decide))
  refine ⟨hk.trans hgt,fun h => ?_⟩
  rcases hp.dvd_mul.mp (h.trans (seed_dvd n 8 j)) with hf|hg
  · exact hgt.not_ge (hp.dvd_factorial.mp hf)
  exact hbad ⟨p,hp,h8,hg⟩

theorem product_eight (hk : k < 8) (hd : A ∣ n-k)
    (hs : ∀ p : ℕ, p.Prime → p ∣ A → 8 ≤ p) :
    (∏ a ∈ range (k+1), Nat.gcd A (entry n 8 j k a)) = A^k := by
  have hpos : 0 < A := Nat.pos_of_dvd_of_pos hd (by omega)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    _ = (∏ a ∈ range (k+1), Nat.gcd A (entry n 8 j k a)) * mass A j k :=
      congrArg (_ * ·) (large_mass hij hj hbad hk hd hs).symm
    _ = ∏ _a ∈ range (k+1), A := by
      rw [mass, ← prod_mul_distrib]
      exact prod_congr rfl (fun a ha =>
        complement_eight hij hj hbad hk (Nat.le_of_lt_succ (mem_range.mp ha)) hd hs)
    _ = _ := by rw [prod_const, card_range, pow_succ]

omit hij hj hbad in
private theorem six_large (hn : 8 < n) (hr : residues n 3 = ⟨5,1,0,2⟩) :
    ∀ p : ℕ, p.Prime → p ∣ n-6 → 8 ≤ p := by
  intro p hp hpn
  by_contra! h
  have hsmall : ∀ b ∈ range 8, b.Prime → b = 2 ∨ b = 3 ∨ b = 5 ∨ b = 7 := by decide +kernel
  rcases hsmall p (mem_range.mpr h) hp with rfl|rfl|rfl|rfl
  · have h2 : n%8 = 5 := congrArg (fun q => q.a) hr
    omega
  · have h3 : n%27 = 1 := congrArg (fun q => q.b) hr
    omega
  · have h5 : n%125 = 0 := congrArg (fun q => q.c) hr
    omega
  have h7 : n%343 = 2 := congrArg (fun q => q.d) hr
  omega

theorem sixth_row (hr : residues n 3 = ⟨5,1,0,2⟩) :
    (∀ a ≤ 6, Nat.gcd (n-6) (entry n 8 j 6 a) * Nat.gcd (n-6) (j-a) = n-6) ∧
    (∏ a ∈ range 7, Nat.gcd (n-6) (entry n 8 j 6 a)) = (n-6)^6 := by
  have hs := six_large (by omega : 8 < n) hr
  exact ⟨fun _ ha => complement_eight hij hj hbad (by decide) ha (dvd_refl _) hs,
    product_eight hij hj hbad (by decide) (dvd_refl _) hs⟩

end Erdos699.PascalBlock
