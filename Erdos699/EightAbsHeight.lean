module

public import Erdos699.EightAbsBase

/-!
# Height at the larger row for a quadratic family
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Abs
open Polynomial

set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1000000000

private theorem height_raw {n m r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hum : m < n^(100*(r+1))) {A B D : ℤ[X]}
    (hA : A.natDegree ≤ 234*r) (hB : B.natDegree ≤ 134*r) (hD : D.natDegree ≤ 34*r)
    (ha : ∀ i, (A.coeff i).natAbs ≤ 2^(300000*r))
    (hb : ∀ i, (B.coeff i).natAbs ≤ 2^(300000*r))
    (hd : ∀ i, (D.coeff i).natAbs ≤ 2^(300000*r)) (i : ℕ) :
    (jet (form A B D m) n i).natAbs ≤ 2^(301000*r) * n^(234*r+200) := by
  have one {P : ℤ[X]} {d k : ℕ} (hP : P.natDegree ≤ d)
      (hp : ∀ j, (P.coeff j).natAbs ≤ 2^(300000*r)) (hd : d ≤ 234*r)
      (hk : 100*(r+1)*k+d ≤ 234*r+200) :
      m^k * (jet P n i).natAbs ≤ 2^(300480*r) * n^(234*r+200) := by
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left hum.le k)
      (jet_bound i hP hp le_rfl hn)).trans ?_
    rw [mul_left_comm, ← pow_mul, ← pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right hn hk)
  have h1 := one (k:=0) hA ha le_rfl (by omega)
  have h2 := one (k:=1) hB hb (by omega) (by omega)
  have h3 := one (k:=2) hD hd (by omega) (by omega)
  rw [pow_zero,one_mul] at h1
  rw [pow_one] at h2
  rw [jet_form]
  refine (Int.natAbs_add_le _ _).trans (le_trans
    (Nat.add_le_add (Int.natAbs_add_le _ _) le_rfl) ?_)
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine (Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 2+300480*r ≤ 301000*r)))
  rw [pow_add (2:ℕ) 2 (300480*r), mul_assoc]
  omega

private theorem height_scale {n x r : ℕ} (hn : x^100000000 ≤ n) (hn1 : 1 < n)
    (hr : 1000 ≤ r) :
    (x^(301000*r) * n^(234*r+200))^1000000 < n^(2350000*(100*r-r/4)) := by
  have hs : (x^(301000*r))^1000000 ≤ n^(3010*r) := by
    refine le_trans ?_ (Nat.pow_le_pow_left hn (3010*r))
    rw [← pow_mul, ← pow_mul, show 301000*r*1000000 = 100000000*(3010*r) by ring]
  rw [mul_pow]
  refine (Nat.mul_le_mul_right _ hs).trans_lt ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_lt_pow_right hn1 (by omega)

theorem height {n m r : ℕ} (hn : 2^100000000 ≤ n) (hn1 : 1 < n) (hr : 1000 ≤ r)
    (hum : m < n^(100*(r+1))) {A B D : ℤ[X]}
    (hA : A.natDegree ≤ 234*r) (hB : B.natDegree ≤ 134*r) (hD : D.natDegree ≤ 34*r)
    (ha : ∀ i, (A.coeff i).natAbs ≤ 2^(300000*r))
    (hb : ∀ i, (B.coeff i).natAbs ≤ 2^(300000*r))
    (hd : ∀ i, (D.coeff i).natAbs ≤ 2^(300000*r)) (i : ℕ) :
    (jet (form A B D m) n i).natAbs^1000000 < n^(2350000*(100*r-r/4)) :=
  (Nat.pow_le_pow_left (height_raw (Nat.zero_lt_of_lt hn1) (by clear hn; omega) hum
    hA hB hD ha hb hd i) _).trans_lt (height_scale hn hn1 hr)

end Erdos699.Peaks.Eight.Abs
