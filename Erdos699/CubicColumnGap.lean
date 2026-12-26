module

public import Erdos699.CubicColumnDvd
public import Erdos699.CubicColumnSize
public import Erdos699.CubicColumnRoots
public import Erdos699.CubicFrontier

/-!
# Separating two bad columns for the same row at index three

Adjacent columns would already make (n-1)(n-2) divide 3j(j-1).
For larger gaps, use the two different factorizations of the gap polynomial.
-/

@[expose] public section
namespace Erdos699I3

private theorem not_adjacent {n j k : ℤ} (hj : 3 < j) (hk : 2*k ≤ n) (hjk : j < k)
    (hd : n-1 ∣ 3*(j*(j-1))) (uj : n-2 ∣ j*(j-1)*(j-2))
    (uk : n-2 ∣ k*(k-1)*(k-2)) : 1 < k-j := by
  by_contra! h
  have he : k = j+1 := by omega
  have hu : n-2 ∣ 3*(j*(j-1)) := by
    rw [show 3*(j*(j-1)) = k*(k-1)*(k-2) - j*(j-1)*(j-2) by rw [he]; ring]
    exact dvd_sub uk uj
  have cop : IsCoprime (n-1) (n-2) := ⟨1,-1,by ring⟩
  have hj0 : 0 < j := by omega
  have hj1 : 0 < j-1 := by omega
  have hl := Int.le_of_dvd (show 0 < 3*(j*(j-1)) by positivity) (cop.mul_dvd hd hu)
  have hh : (2*j)*(2*j) ≤ (n-1)*(n-2) :=
    mul_le_mul (by omega) (by omega) (by omega) (by omega)
  nlinarith

/-- Two distinct bad columns in one row must differ by more than n^(8/15). -/
theorem i3_column_gap {n j k : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hgj : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hk : 3 < k) (hkn : 2*k ≤ n)
    (hgk : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose k) → p = 2)
    (hjk : j < k) :
    n^8 < (k-j)^15 := by
  obtain ⟨hp,hm⟩ := column_roots hj hjn hgj hk hkn hgk hjk
  obtain ⟨h4,_,dj,uj⟩ := i3_constraints hj hjn hgj
  obtain ⟨_,_,dk,uk⟩ := i3_constraints hk hkn hgk
  have hn := (i3_frontier hj hjn hgj).2
  zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ j by omega, show 2 ≤ j by omega,
    show 1 ≤ k by omega, show 2 ≤ k by omega, hjk.le, show 1 ≤ k-j by omega] at hj hkn hjk dj dk uj uk hn h4 hp hm ⊢
  have vj := (dvd_mul_left ((n : ℤ)-2) _).trans uj
  have vk := (dvd_mul_left ((n : ℤ)-2) _).trans uk
  have hr := not_adjacent hj hkn hjk dj vj vk
  exact column_size hn h4 hr (by omega) hp hm (column_dvd dj dk uj uk)

/-- In any short interval there is at most one possible exception in the row. -/
theorem i3_column_interval {n a w : ℕ} (hw : w^15 ≤ n^8) (S : Finset ℕ)
    (hS : ∀ j ∈ S, a ≤ j ∧ j ≤ a+w ∧ 3 < j ∧ 2*j ≤ n ∧
      ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    S.card ≤ 1 := by
  have step (j : ℕ) (hj : j ∈ S) (k : ℕ) (hk : k ∈ S) (h : j < k) : False := by
    obtain ⟨lo,_,j3,jn,gj⟩ := hS j hj
    obtain ⟨_,hi,k3,kn,gk⟩ := hS k hk
    have hg := i3_column_gap j3 jn gj k3 kn gk h
    exact not_le_of_gt hg ((Nat.pow_le_pow_left (by omega : k-j ≤ w) 15).trans hw)
  exact Finset.card_le_one.mpr fun j hj k hk =>
    le_antisymm (le_of_not_gt (step k hk j hj)) (le_of_not_gt (step j hj k hk))

/-- At least one of the two columns has the prime required in the original problem. -/
theorem i3_close_columns {n j k : ℕ} (hj : 3 < j) (hjk : j < k) (hkn : 2*k ≤ n)
    (hd : (k-j)^15 ≤ n^8) :
    (∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) ∨
    (∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose k)) := by
  by_contra! h
  have fails {t : ℕ} (ht : ∀ p : ℕ, p.Prime → 3 ≤ p →
      ¬p ∣ Nat.gcd (n.choose 3) (n.choose t)) :
      ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose t) → p = 2 := by
    intro p hp hdv
    have := hp.two_le
    by_contra hne
    exact ht p hp (by omega) hdv
  exact (not_le_of_gt (i3_column_gap hj (by omega) (fails h.1) (by omega) hkn (fails h.2) hjk)) hd

end Erdos699I3
