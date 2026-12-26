module

public import Erdos699.NineJoint

/-!
# Capacity of coincident prime peaks

Only distinct primes in the same slot need to be multiplied into a
single term. The lower exponents associated to any such group have
sum strictly below the denominator, even if some of the peaks are one.
-/

@[expose] public section
namespace Erdos699.Peaks.Nine
open Finset Slots

theorem slot_dvd {n i x : ℕ} {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p)
    (hd : ∀ p ∈ s, top n i p ∣ x) : (∏ p ∈ s, top n i p) ∣ x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s he ih =>
    rw [prod_insert he]
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hp q (mem_insert_of_mem hq)
    have hco : (top n i p).Coprime (∏ q ∈ s, top n i q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact ((Nat.coprime_primes (hp p (mem_insert_self ..)) (hs q hq)).mpr
        (by rintro rfl; contradiction)).pow _ _
    exact hco.mul_dvd_of_dvd_of_dvd (hd _ (mem_insert_self ..))
      (ih hs (fun q hq => hd q (mem_insert_of_mem hq)))

theorem collision_low {n i d t : ℕ} {s : Finset ℕ} (ht : t < n) (hpos : 0 < d)
    (hp : ∀ p ∈ s, Nat.Prime p) (hd : ∀ p ∈ s, top n i p ∣ n-t) :
    (∑ p ∈ s, low i d n p) < d := by
  have hn : 0 < n := by omega
  have hprod : (∏ p ∈ s, top n i p) ≤ n :=
    (Nat.le_of_dvd (by omega : 0 < n-t) (slot_dvd hp hd)).trans (Nat.sub_le _ _)
  by_contra! hge
  have hex : ∃ p ∈ s, 0 < levelAt i d n p := by
    by_contra! hz
    have he : ∑ p ∈ s, low i d n p = 0 :=
      sum_eq_zero (fun p h => by unfold low; have := hz p h; omega)
    omega
  obtain ⟨p,hp',hl⟩ := hex
  have hstrict : n ^ low i d n p < top n i p ^ d :=
    Nat.pow_lt_of_lt_clog (show low i d n p < levelAt i d n p by unfold low; omega)
  apply lt_irrefl (n^d)
  calc
    _ ≤ n^(∑ q ∈ s, low i d n q) := Nat.pow_le_pow_right hn hge
    _ = ∏ q ∈ s, n^low i d n q := (prod_pow_eq_pow_sum ..).symm
    _ < ∏ q ∈ s, top n i q ^ d := prod_lt_prod₀ (fun _ _ => pow_pos hn _)
      (fun q hq => low_pow i d n (hp _ hq).pos) ⟨p,hp',hstrict⟩
    _ = (∏ q ∈ s, top n i q)^d := prod_pow ..
    _ ≤ n^d := Nat.pow_le_pow_left hprod _

theorem collision_level {n i d t : ℕ} {s : Finset ℕ} (ht : t < n) (hpos : 0 < d)
    (hp : ∀ p ∈ s, Nat.Prime p) (hd : ∀ p ∈ s, top n i p ∣ n-t) :
    (∑ p ∈ s, levelAt i d n p) < d + s.card := by
  calc
    _ ≤ ∑ p ∈ s, (low i d n p + 1) := sum_le_sum (fun p _ => by unfold low; omega)
    _ = (∑ p ∈ s, low i d n p) + s.card := by rw [sum_add_distrib]; simp
    _ < _ := Nat.add_lt_add_right (collision_low ht hpos hp hd) _

end Erdos699.Peaks.Nine
