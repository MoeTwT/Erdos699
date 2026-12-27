module

public import Erdos699.EightFocused
public import Erdos699.EightEarlyPositions

/-!
# Two possible residues at a large prime power

All four small primes have large peaks at a failure. The placement
theorem forces at least one of these peaks to divide n-2 or n-4.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots
set_option exponentiation.threshold 1000000000

theorem near_peak {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    ∃ p ∈ indices 8, n^threshold p < (top n 8 p)^1000000 ∧
      (top n 8 p ∣ n-2 ∨ top n 8 p ∣ n-4) := by
  let pos := fun p => n % top n 8 p
  have ht (p : ℕ) : pos p < 8 := by
    obtain ⟨s,hs,h⟩ := locate (by decide : 1 ≤ 8) n p
    have he : pos p = s % top n 8 p :=
      ((Nat.modEq_iff_dvd' (by omega : s ≤ n)).mpr h).symm
    exact he.trans_lt ((Nat.mod_le _ _).trans_lt hs)
  have hd (p : ℕ) : top n 8 p ∣ n - pos p := Nat.dvd_sub_mod n
  have pick {t : ℕ} (h : t ∈ [pos 2,pos 3,pos 5,pos 7]) :
      ∃ p ∈ indices 8, top n 8 p ∣ n-t := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨2, by decide, hd 2⟩
    · exact ⟨3, by decide, hd 3⟩
    · exact ⟨5, by decide, hd 5⟩
    · exact ⟨7, by decide, hd 7⟩
  have big (p : ℕ) (hp : p ∈ indices 8) : n^threshold p < (top n 8 p)^1000000 :=
    (force_part hij hj hbad hp).trans_le (Nat.pow_le_pow_left
      (part_le (j:=j) (by omega : 8 < n) (Finset.mem_filter.mp hp).2) _)
  rcases two_or_four hij hj hbad ht hd with h|h
  · obtain ⟨p,hp,hdiv⟩ := pick h
    exact ⟨p,hp,big p hp,Or.inl hdiv⟩
  · obtain ⟨p,hp,hdiv⟩ := pick h
    exact ⟨p,hp,big p hp,Or.inr hdiv⟩

theorem near_residue {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    ∃ p ∈ indices 8, ∀ k : ℕ, 3*k ≤ 100*threshold p →
      p^k ∣ n-2 ∨ p^k ∣ n-4 := by
  obtain ⟨p,hp,_,h⟩ := near_peak hij hj hbad
  refine ⟨p,hp,?_⟩
  intro k hk
  have h8 : p ≤ 2^3 := (Finset.mem_range.mp (Finset.mem_filter.mp hp).1).le
  have hh : p^k < p^depth n 8 p := calc
    p^k ≤ (2^3)^k := Nat.pow_le_pow_left h8 k
    _ = 2^(3*k) := (pow_mul _ _ _).symm
    _ ≤ 2^(100*threshold p) := Nat.pow_le_pow_right (by decide) hk
    _ < top n 8 p := top_lower hij hj hbad hp
  have hpr := (Finset.mem_filter.mp hp).2
  have he : k ≤ depth n 8 p := le_of_not_gt fun hlt =>
    hh.not_ge (Nat.pow_le_pow_right hpr.pos hlt.le)
  have hdiv : p^k ∣ top n 8 p := pow_dvd_pow p he
  exact h.imp (hdiv.trans ·) (hdiv.trans ·)

end Erdos699.Peaks.Eight

namespace Erdos699
open Peaks Peaks.Eight

theorem eight_of_avoiding_two_four {n j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hk : k ≤ 1500000)
    (avoid : ∀ p ∈ indices 8, ¬p^k ∣ n-2 ∧ ¬p^k ∣ n-4) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra hbad
  obtain ⟨p,hp,h⟩ := near_residue hij hj hbad
  have hu : 4500000 ≤ 100*Eight.threshold p := by
    rcases four_cases hp with rfl|rfl|rfl|rfl <;> decide
  exact (h k (by omega)).elim (avoid p hp).1 (avoid p hp).2

end Erdos699
