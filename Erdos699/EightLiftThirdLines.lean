module

public import Erdos699.EightLiftLine

/-! # Four cells sharing the two interior directions at digit three

In coordinates (s,t-s) the cells (0,0), (1,2), (2,1), (3,3)
are the intersections of two pairs of parallel lines. Each cell
uses one factor from each pair. All four factors are nonzero
under the hypothesis of failure in column eight.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.LiftDigit
set_option Elab.async false
set_option maxHeartbeats 2500000

def thirdCell (t s : ℕ) : Prop :=
  (t = 0 ∧ s = 0) ∨ (t = 3 ∧ s = 1) ∨ (t = 3 ∧ s = 2) ∨ (t = 6 ∧ s = 3)

def thirdPair (n j t s : ℕ) :=
  Nat.dist (3*(j-s)) (n-t) * Nat.dist (3*(j-s)) (2*(n-t))

def thirdLines (n j : ℕ) :=
  (Nat.dist (3*j) n * Nat.dist (3*j) (n+3)) *
    (Nat.dist (3*j) (2*n) * Nat.dist (3*j+3) (2*n))

variable {n j t s : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
include hij hj

theorem third_pair_dvd (h : thirdCell t s) : thirdPair n j t s ∣ thirdLines n j := by
  unfold thirdPair thirdLines
  apply Nat.mul_dvd_mul
  · have he : Nat.dist (3*(j-s)) (n-t) = Nat.dist (3*j) n ∨
        Nat.dist (3*(j-s)) (n-t) = Nat.dist (3*j) (n+3) := by
      unfold thirdCell at h
      simp only [Nat.dist_eq_max_sub_min]
      omega
    rcases he with he|he
    · rw [he]; exact dvd_mul_right _ _
    rw [he]; exact dvd_mul_left _ _
  have he : Nat.dist (3*(j-s)) (2*(n-t)) = Nat.dist (3*j) (2*n) ∨
      Nat.dist (3*(j-s)) (2*(n-t)) = Nat.dist (3*j+3) (2*n) := by
    unfold thirdCell at h
    simp only [Nat.dist_eq_max_sub_min]
    omega
  rcases he with he|he
  · rw [he]; exact dvd_mul_right _ _
  rw [he]; exact dvd_mul_left _ _

theorem third_lines_lt : thirdLines n j < 4*n^4 := by
  have h1 : Nat.dist (3*j) n < n := by rw [Nat.dist_eq_max_sub_min]; omega
  have h2 : Nat.dist (3*j) (n+3) < n := by rw [Nat.dist_eq_max_sub_min]; omega
  have h3 : Nat.dist (3*j) (2*n) < 2*n := by rw [Nat.dist_eq_max_sub_min]; omega
  have h4 : Nat.dist (3*j+3) (2*n) < 2*n := by rw [Nat.dist_eq_max_sub_min]; omega
  rw [show 4*n^4 = n*n*(2*n*(2*n)) by ring]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2)
    (Nat.mul_lt_mul_of_lt_of_lt h3 h4)

include hbad in
theorem third_lines_pos : 0 < thirdLines n j := by
  have h1 : 1000000 < ((1:ℤ)*n+(-3)*j).natAbs := by
    by_contra! h
    have := (PairMass.no_linear hij hj hbad (A:=1) (B:=-3) (by decide) (by decide) h).1
    omega
  have h2 : 1000000 < ((2:ℤ)*n+(-3)*j).natAbs := by
    by_contra! h
    have := (PairMass.no_linear hij hj hbad (A:=2) (B:=-3) (by decide) (by decide) h).1
    omega
  unfold thirdLines
  apply Nat.mul_pos <;> apply Nat.mul_pos <;> rw [Nat.dist_eq_max_sub_min] <;> omega

end Erdos699.Peaks.Eight.LiftDigit
