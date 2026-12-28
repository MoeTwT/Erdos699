module

public import Erdos699.EightShortExact

/-!
# Positivity and height for the explicit quadratic forms

The coefficients below the leading term have total absolute contribution
less than the leading power. For the height bound, raising the three
monomial bounds to the thousandth power keeps the row ratio integral.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan
open Abs Finset Polynomial

set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

private theorem pos_of_large {P : ℤ[X]} {d n : ℕ} (hp : GoodPoly P d)
    (hn : 2^100 < n) : 0 < P.eval (n:ℤ) := by
  have h (k : ℕ) :
      (∑ i ∈ range k, P.coeff i * (n:ℤ)^i).natAbs < n^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      refine (Int.natAbs_add_le _ _).trans_lt ?_
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      refine (Nat.add_lt_add_of_lt_of_le ih (Nat.mul_le_mul_right _ (hp.2.2 k))).trans_le ?_
      rw [← one_add_mul, pow_succ' n k]
      exact Nat.mul_le_mul_right (n^k) (show 1+2^100 ≤ n by omega)
  have hl : (n:ℤ)^d ≤ P.coeff d * (n:ℤ)^d := by
    have h1 : (1:ℤ) ≤ P.coeff d := hp.2.1
    exact le_mul_of_one_le_left (by exact_mod_cast Nat.zero_le (n^d)) h1
  rw [eval_eq_sum_range' (show P.natDegree < d+1 from Nat.lt_succ_of_le hp.1), sum_range_succ]
  have h' := h d
  rw [← Int.natCast_pow] at hl ⊢
  omega

private theorem pos_of_power {P : ℤ[X]} {d n e : ℕ} (hp : GoodPoly P d) (he : 100 < e)
    (hn : 2^e ≤ n) : 0 < P.eval (n:ℤ) :=
  pos_of_large hp ((Nat.pow_lt_pow_right (by decide : 1 < 2) he).trans_le hn)

theorem GoodPoly.pos {P : ℤ[X]} {d n : ℕ} (hp : GoodPoly P d) (hn : 2^100000000 ≤ n) :
    0 < P.eval (n:ℤ) :=
  pos_of_power hp (by decide : 100 < 100000000) hn

private theorem eval_one {P : ℤ[X]} {d n : ℕ} (hp : GoodPoly P d) (hd : d ≤ 25) (hn : 0 < n) :
    (P.eval (n:ℤ)).natAbs ≤ 2^150 * n^d := by
  have ht := jet_bound 0 hp.1 hp.2.2 le_rfl hn
  rw [jet, taylor_coeff_zero] at ht
  exact ht.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem eval_raw {n m a b d : ℕ} (hn : 0 < n) (ha : a ≤ 25) (hb : b ≤ 25) (hd : d ≤ 25)
    {A B D : ℤ[X]} (hA : GoodPoly A a) (hB : GoodPoly B b) (hD : GoodPoly D d) :
    ((form A B D m).eval (n:ℤ)).natAbs ≤ 2^152 * max (n^a) (max (n^b*m) (n^d*m^2)) := by
  let Y := max (n^a) (max (n^b*m) (n^d*m^2))
  have h1 : (A.eval (n:ℤ)).natAbs ≤ 2^150 * Y :=
    (eval_one hA ha hn).trans (Nat.mul_le_mul_left _ (le_max_left _ _))
  have h2 : m * (B.eval (n:ℤ)).natAbs ≤ 2^150 * Y := by
    refine (Nat.mul_le_mul_left m (eval_one hB hb hn)).trans ?_
    rw [mul_comm m, mul_assoc]
    exact Nat.mul_le_mul_left _ ((le_max_left _ _).trans (le_max_right _ _))
  have h3 : m^2 * (D.eval (n:ℤ)).natAbs ≤ 2^150 * Y := by
    refine (Nat.mul_le_mul_left _ (eval_one hD hd hn)).trans ?_
    rw [mul_comm (m^2), mul_assoc]
    exact Nat.mul_le_mul_left _ ((le_max_right _ _).trans (le_max_right _ _))
  simp only [form, eval_add, eval_mul, eval_C, eval_pow]
  refine (Int.natAbs_add_le _ _).trans (le_trans
    (Nat.add_le_add (Int.natAbs_add_le _ _) le_rfl) ?_)
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine (Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans ?_
  change _ ≤ 2^152 * Y
  omega

private theorem row_max {n m R : ℕ} (hn : 0 < n) (hum : m^1000 ≤ n^R) (a b d : ℕ) :
    (max (n^a) (max (n^b*m) (n^d*m^2)))^1000 ≤
      n^(max (1000*a) (max (1000*b+R) (1000*d+2*R))) := by
  have h (x y : ℕ) : (max x y)^1000 = max (x^1000) (y^1000) :=
    (show Monotone (fun z : ℕ => z^1000) from fun _ _ h => Nat.pow_le_pow_left h _).map_max
  rw [h, h, mul_pow, mul_pow, ← pow_mul n a, ← pow_mul n b, ← pow_mul n d,
    Nat.mul_comm a 1000, Nat.mul_comm b 1000, Nat.mul_comm d 1000]
  refine max_le (Nat.pow_le_pow_right hn (le_max_left _ _)) (max_le ?_ ?_)
  · refine (Nat.mul_le_mul_left _ hum).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right hn ((le_max_left _ _).trans (le_max_right _ _))
  · rw [← pow_mul m, Nat.mul_comm 2 1000, pow_mul m]
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hum 2)).trans ?_
    rw [← pow_mul, Nat.mul_comm R 2, ← pow_add]
    exact Nat.pow_le_pow_right hn ((le_max_right _ _).trans (le_max_right _ _))

private theorem scale {n y e v δ H : ℕ} (hH : H ≤ 152) (he : 100000000 ≤ e) (hn : 2^e ≤ n)
    (hy : y^1000 ≤ n^v) (hδ : 2000 ≤ δ) :
    (2^H*y)^(1000000*1000) < n^(1000000*v+δ) := by
  have hn0 : 0 < n := (Nat.pow_pos (by decide : 0 < 2)).trans_le hn
  have hh : ((2:ℕ)^H)^(1000000*1000) < n^δ := by
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left hn δ)
    rw [← pow_mul, ← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hH)
      (lt_of_lt_of_le (by decide) (Nat.mul_le_mul he hδ))
  rw [mul_pow, mul_comm, Nat.mul_comm 1000000 1000, pow_mul y, pow_add,
    Nat.mul_comm 1000000 v, pow_mul n]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hy _)).trans_lt
    (Nat.mul_lt_mul_of_pos_left hh (Nat.pow_pos (Nat.pow_pos hn0)))

private theorem eval_height_aux {n m R a b d δ e : ℕ} (he : 100000000 ≤ e)
    (hn : 2^e ≤ n) (hum : m^1000 ≤ n^R)
    (ha : a ≤ 25) (hb : b ≤ 25) (hd : d ≤ 25) (hδ : 2000 ≤ δ)
    {A B D : ℤ[X]} (hA : GoodPoly A a) (hB : GoodPoly B b) (hD : GoodPoly D d) :
    ((form A B D m).eval (n:ℤ)).natAbs ^ (1000000*1000) <
      n ^ (1000000*max (1000*a) (max (1000*b+R) (1000*d+2*R)) + δ) := by
  have hn0 : 0 < n := (Nat.pow_pos (by decide : 0 < 2)).trans_le hn
  exact (Nat.pow_le_pow_left (eval_raw (m:=m) hn0 ha hb hd hA hB hD) _).trans_lt
    (scale le_rfl he hn (row_max hn0 hum a b d) hδ)

theorem eval_height {n m R a b d δ : ℕ} (hn : 2^100000000 ≤ n) (hum : m^1000 ≤ n^R)
    (ha : a ≤ 25) (hb : b ≤ 25) (hd : d ≤ 25) (hδ : 2000 ≤ δ)
    {A B D : ℤ[X]} (hA : GoodPoly A a) (hB : GoodPoly B b) (hD : GoodPoly D d) :
    ((form A B D m).eval (n:ℤ)).natAbs ^ (1000000*1000) <
      n ^ (1000000*max (1000*a) (max (1000*b+R) (1000*d+2*R)) + δ) :=
  eval_height_aux le_rfl hn hum ha hb hd hδ hA hB hD

end Erdos699.Peaks.Eight.ShortSpan
