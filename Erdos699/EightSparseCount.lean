module

public import Erdos699.EightOuterCount
import all Erdos699.EightOuterCount

/-! # Extra primes in two cells with no restrictions on their slopes

Primes in one cell may share a direction. Removing two distinct cells
still removes at most two labels from the image of the large primes.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Outer
open Finset Slots Residual Solo
set_option Elab.async false
set_option maxHeartbeats 1800000

theorem two_cell_bound {n j t s a b : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hneq : (t,s) ≠ (a,b)) :
    strongCount n j + (cellSet n j t s).card + (cellSet n j a b).card ≤
      ((n.choose 8).primeFactors.filter (fun p => 8 ≤ p)).card + 2 := by
  let S := (n.choose 8).primeFactors.filter (fun p => 8 ≤ p)
  let f := fun p => (slot n p, j % top n 8 p)
  have hsub (u v : ℕ) : cellSet n j u v ⊆ S := by
    intro p hp
    obtain ⟨hpf,h8⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1
    exact mem_filter.mpr ⟨hpf,h8.le⟩
  have hmap (u v : ℕ) : ∀ p ∈ cellSet n j u v, f p = (u,v) := by
    intro p hp
    obtain ⟨_,_,ht,hs⟩ := cell_prime hp
    exact Prod.ext ht hs
  have hs : strongCount n j ≤ (S.image f).card :=
    (points_card n j).ge.trans (card_le_card (strong_labels hij hj hbad))
  exact (Nat.add_le_add_right (Nat.add_le_add_right hs _) _).trans
    (two_fibers S _ _ f hneq (hsub t s) (hsub a b) (hmap t s) (hmap a b))

theorem prime_surplus_card {n j t s a b : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hneq : (t,s) ≠ (a,b))
    (hx : 3 < (cellSet n j t s).card) (hy : 2 < (cellSet n j a b).card) :
    32 ≤ ((n.choose 8).primeFactors.filter (fun p => 8 ≤ p)).card := by
  have hcount := two_cell_bound hij hj hbad hneq
  have hmarks := twenty_seven_strong_5102 hij hj hbad hr
  omega

end Erdos699.Peaks.Eight.Quint.Pencil.Outer
