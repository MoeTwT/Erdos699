module

public import Erdos699.EightAbsBase
public import Erdos699.EightAbsWronskian
import all Erdos699.EightAbsWronskian

/-!
# Height and nonvanishing with a twenty-power cutoff
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan
open Abs Polynomial

set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1000000000

private theorem height_raw {n m r : ℕ} (hn : 0 < n) (hr : 22 ≤ r)
    (hum : m < n^(r-1)) {A B D : ℤ[X]}
    (hA : A.natDegree ≤ (2*r+28*r/83-1)) (hB : B.natDegree ≤ (r+28*r/83)) (hD : D.natDegree ≤ (28*r/83+1))
    (ha : ∀ i, (A.coeff i).natAbs ≤ 2^(4000*r))
    (hb : ∀ i, (B.coeff i).natAbs ≤ 2^(4000*r))
    (hd : ∀ i, (D.coeff i).natAbs ≤ 2^(4000*r)) (i : ℕ) :
    (jet (form A B D m) n i).natAbs ≤ 2^(4010*r) * n^(2*r+28*r/83-1) := by
  have one {P : ℤ[X]} {d k : ℕ} (hP : P.natDegree ≤ d)
      (hp : ∀ j, (P.coeff j).natAbs ≤ 2^(4000*r)) (hd : d ≤ (2*r+28*r/83-1))
      (hk : (r-1)*k+d ≤ 2*r+28*r/83-1) :
      m^k * (jet P n i).natAbs ≤ 2^(4005*r) * n^(2*r+28*r/83-1) := by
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
    (by omega : 2+4005*r ≤ 4010*r)))
  rw [pow_add (2:ℕ) 2 (4005*r), mul_assoc]
  omega

private theorem height_scale {n x r : ℕ} (hx : 0 < x) (hn : x^100000000 ≤ n) (hn1 : 1 < n)
    (hr : 22 ≤ r) :
    (x^(4010*r) * n^(2*r+28*r/83-1))^1000000 < n^(2501000*(r-(r/510+2))) := by
  have hs : (x^(4010*r))^1000000 ≤ n^(41*r) := by
    refine le_trans ?_ (Nat.pow_le_pow_left hn (41*r))
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right hx (by omega)
  rw [mul_pow]
  refine (Nat.mul_le_mul_right _ hs).trans_lt ?_
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_lt_pow_right hn1
  by_cases ha : 26 ≤ r
  · omega
  have hf : r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 := by omega
  rcases hf with rfl|rfl|rfl|rfl <;> decide

theorem height {n m r : ℕ} (hn : 2^100000000 ≤ n) (hn1 : 1 < n) (hr : 22 ≤ r)
    (hum : m < n^(r-1)) {A B D : ℤ[X]}
    (hA : A.natDegree ≤ (2*r+28*r/83-1)) (hB : B.natDegree ≤ (r+28*r/83)) (hD : D.natDegree ≤ (28*r/83+1))
    (ha : ∀ i, (A.coeff i).natAbs ≤ 2^(4000*r))
    (hb : ∀ i, (B.coeff i).natAbs ≤ 2^(4000*r))
    (hd : ∀ i, (D.coeff i).natAbs ≤ 2^(4000*r)) (i : ℕ) :
    (jet (form A B D m) n i).natAbs^1000000 < n^(2501000*(r-(r/510+2))) :=
  (Nat.pow_le_pow_left (height_raw (Nat.zero_lt_of_lt hn1) (by omega) hum
    hA hB hD ha hb hd i) _).trans_lt (height_scale (by decide : 0 < 2) hn hn1 hr)

private theorem short_of_scale {r n m e : ℕ} (he : 100000000 ≤ e) (hr : 22 ≤ r) (hn : 2^e ≤ n)
    (hm : n^(r-2) ≤ m) {A B D : ℤ[X]}
    (hA : A.natDegree ≤ (2*r+28*r/83-1)) (hB : B.natDegree ≤ (r+28*r/83)) (hC : D.natDegree ≤ (28*r/83+1))
    (ha : ∀ i, (A.coeff i).natAbs ≤ 2^(4000*r))
    (hb : ∀ i, (B.coeff i).natAbs ≤ 2^(4000*r))
    (hc : ∀ i, (D.coeff i).natAbs ≤ 2^(4000*r))
    (hne : A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0)
    (hdiv : (X - C (n:ℤ))^((r/510+3)) ∣ A + C (m:ℤ) * B + C (m:ℤ)^2 * D) : False := by
  have hn0 : 0 < n := (Nat.pow_pos (by decide : 0 < 2)).trans_le hn
  have hH : 4000*r < 2^(4000*r) := Nat.lt_two_pow_self
  have hm' : 2^(4000*r) < m := by
    refine lt_of_lt_of_le ?_ ((Nat.pow_le_pow_left hn (r-2)).trans hm)
    rw [← pow_mul]
    exact pow_lt_pow_right₀ (by decide : 1 < (2:ℕ))
      (lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right _ he))
  have hs : ((2^(4000*r))^7)^7 < n^((r/510+3)-1-1) := by
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left hn ((r/510+3)-1-1))
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    exact pow_lt_pow_right₀ (by decide : 1 < (2:ℕ))
      (lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right _ he))
  exact AbsWronskian.quadratic_impossible hn0 (by omega) hm' hs ⟨by omega, ha⟩ ⟨by omega, hb⟩
    ⟨by omega, hc⟩ hne hdiv

open AbsWronskian in
theorem impossible {r n m : ℕ} (hr : 22 ≤ r) (hn : 2^100000000 ≤ n)
    (hm : n^(r-2) ≤ m) {A B D : ℤ[X]}
    (hA : A.natDegree ≤ (2*r+28*r/83-1)) (hB : B.natDegree ≤ (r+28*r/83)) (hC : D.natDegree ≤ (28*r/83+1))
    (ha : ∀ i, (A.coeff i).natAbs ≤ 2^(4000*r))
    (hb : ∀ i, (B.coeff i).natAbs ≤ 2^(4000*r))
    (hc : ∀ i, (D.coeff i).natAbs ≤ 2^(4000*r))
    (hne : A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0)
    (hdiv : (X - C (n:ℤ))^((r/510+3)) ∣ A + C (m:ℤ) * B + C (m:ℤ)^2 * D) : False := by
  exact short_of_scale le_rfl hr hn hm hA hB hC ha hb hc hne hdiv

end Erdos699.Peaks.Eight.ShortSpan
