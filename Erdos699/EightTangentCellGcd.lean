module

public import Erdos699.EightTangentMissing
import all Erdos699.EightExactRowProduct

/-! # Two upper divisors for the missing product at one cell

Every missing power divides the grid gcd. Keeping the full powers
only at primes with no complete hit also gives a multiple of the
missing product, including when a partial hit is available.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil
open Finset Slots Residual
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000

theorem cell_product_dvd (n j t s : ℕ) (V : Field) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime)
    (hl : ∀ p ∈ S, Residual.slot n p = t ∧ j % top n 8 p = s) :
    (∏ p ∈ S, p ^ (depth n 8 p - taken V n j p t s (depth n 8 p))) ∣
      Nat.gcd (n-t) (j-s) := by
  apply RowProduct.combine
  · intro p h q h' hne
    exact ((Nat.coprime_primes (hp p h) (hp q h')).mpr hne).pow _ _
  intro p h
  obtain ⟨ht,hs⟩ := hl p h
  apply (pow_dvd_pow p (Nat.sub_le (depth n 8 p) _)).trans
  rw [← ht,← hs]
  exact Nat.dvd_gcd (slot_dvd n p) (Nat.dvd_sub_mod j)

theorem cell_product_dvd_unhit (n j t s : ℕ) (V : Field) (S : Finset ℕ) :
    (∏ p ∈ S, p ^ (depth n 8 p - taken V n j p t s (depth n 8 p))) ∣
      ∏ p ∈ S.filter (fun p => ¬hits V n j p t s (depth n 8 p) (depth n 8 p)),
        p ^ depth n 8 p := by
  rw [prod_filter]
  apply prod_dvd_prod_of_dvd
  intro p _
  by_cases h : hits V n j p t s (depth n 8 p) (depth n 8 p)
  · rw [taken,Nat.findGreatest_eq h,Nat.sub_self,pow_zero]
    exact one_dvd _
  rw [ite_eq_left h]
  exact pow_dvd_pow p (Nat.sub_le _ _)

end Erdos699.Peaks.Eight.Quint.Pencil
