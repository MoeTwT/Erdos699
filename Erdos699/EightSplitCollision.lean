module

public import Erdos699.EightPairMass
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A larger sieve for columns on a fixed row

For each large prime dividing the eighth entry we use its full power.
Two columns with the same label are congruent modulo this power. Counting
ordered pairs avoids square roots in the Vandermonde product.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.SplitSieve
open Finset Slots PairMass

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- The triangular label and the full power congruence. -/
def Allowed (n x : ℕ) : Prop :=
  x ≤ n ∧ ∀ p ∈ primes n, x % p ≤ n % p ∧ top n 8 p ∣ x - x % p

/-- Ordered, off-diagonal pairs with the same label. -/
def collisions (S : Finset ℕ) (p : ℕ) :=
  ∑ x ∈ S, ((S.erase x).filter fun y => y % p = x % p).card

variable {S : Finset ℕ} {n : ℕ}

/-- The diagonal contributes exactly one pair per column. -/
theorem collision_lower (hS : ∀ x ∈ S, Allowed n x) {p : ℕ} (hp : p ∈ primes n) :
    S.card ^ 2 ≤ (n % p + 1) * (collisions S p + S.card) := by
  let T := range (n % p + 1)
  let F (a : ℕ) := (S.filter fun y => y % p = a).card
  have hT : ∀ x ∈ S, x % p ∈ T :=
    fun x hx => mem_range.mpr (Nat.lt_succ_of_le ((hS x hx).2 p hp).1)
  have hl : ∑ a ∈ T, F a = S.card := by
    rw [show (∑ a ∈ T, F a) = _ from sum_card_fiberwise_eq_card_filter S T (· % p),
      filter_true_of_mem hT]
  have hu : ∑ a ∈ T, F a ^ 2 = collisions S p + S.card := by
    calc
      _ = ∑ x ∈ S, F (x % p) := by
        rw [← sum_fiberwise_of_maps_to' (g := fun x => x % p) hT F]
        simp only [F, sq, sum_const, smul_eq_mul]
      _ = ∑ x ∈ S, (((S.erase x).filter fun y => y % p = x % p).card + 1) := by
        refine sum_congr rfl fun x hx => ?_
        rw [filter_erase]
        exact (card_erase_add_one (show x ∈ S.filter (fun y => y % p = x % p) from
          mem_filter.mpr ⟨hx,rfl⟩)).symm
      _ = _ := by simp [sum_add_distrib, collisions]
  have h := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℕ)) F
  simpa only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, hl, hu, T, card_range] using h

private theorem difference (hS : ∀ x ∈ S, Allowed n x) {x y : ℕ} (hx : x ∈ S)
    (hy : y ∈ S.erase x) :
    (∏ p ∈ primes n, if y % p = x % p then top n 8 p else 1) ≤ n := by
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  have hx' := (hS x hx).1
  have hy' := (hS y hy).1
  rw [← prod_filter]
  refine (Nat.le_of_dvd (by unfold Nat.dist; omega : 0 < Nat.dist x y) ?_).trans
    (by unfold Nat.dist; omega)
  suffices ∀ U : Finset ℕ, U ⊆ (primes n).filter (fun p => y % p = x % p) →
      (∏ p ∈ U, top n 8 p) ∣ Nat.dist x y from this _ (Subset.refl _)
  intro U
  induction U using Finset.induction_on with
  | empty => simp
  | @insert p U hp ih =>
    intro hs
    obtain ⟨hp',he⟩ := mem_filter.mp (hs (mem_insert_self p U))
    have hs' := (subset_insert p U).trans hs
    have hc : (top n 8 p).Coprime (∏ q ∈ U, top n 8 q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hq' := (mem_filter.mp (hs' hq)).1
      exact ((Nat.coprime_primes (PairMass.mem hp').1 (PairMass.mem hq').1).mpr
        (by rintro rfl; contradiction)).pow _ _
    rw [prod_insert hp]
    apply hc.mul_dvd_of_dvd_of_dvd _ (ih hs')
    have h1 : x % p ≡ x [MOD top n 8 p] :=
      (Nat.modEq_iff_dvd' (Nat.mod_le _ _)).mpr ((hS x hx).2 p hp').2
    have h2 : y % p ≡ y [MOD top n 8 p] :=
      (Nat.modEq_iff_dvd' (Nat.mod_le _ _)).mpr ((hS y hy).2 p hp').2
    rw [he] at h2
    have h := h1.symm.trans h2
    exact dvd_add h.symm.dvd' h.dvd'

private theorem fixed_column (hS : ∀ x ∈ S, Allowed n x) {x : ℕ} (hx : x ∈ S) :
    (∏ p ∈ primes n, top n 8 p ^ ((S.erase x).filter fun y => y % p = x % p).card)
      ≤ n ^ (S.card - 1) := by
  have eq (p : ℕ) : top n 8 p ^ ((S.erase x).filter fun y => y % p = x % p).card =
      ∏ y ∈ S.erase x, if y % p = x % p then top n 8 p else 1 := by
    rw [← prod_filter, prod_const]
  simp_rw [eq]
  rw [prod_comm, ← card_erase_of_mem hx, ← prod_const]
  exact prod_le_prod fun _ hy => difference hS hx hy

/-- The directed Vandermonde product controls all prime powers at once. -/
theorem collision_upper (hS : ∀ x ∈ S, Allowed n x) :
    (∏ p ∈ primes n, top n 8 p ^ collisions S p) ≤ n ^ (S.card * (S.card - 1)) := by
  unfold collisions
  simp_rw [← prod_pow_eq_pow_sum]
  rw [prod_comm, Nat.mul_comm, pow_mul, ← prod_const]
  exact prod_le_prod fun _ hx => fixed_column hS hx

end Erdos699.Peaks.Eight.SplitSieve
