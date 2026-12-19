module

public import Erdos699.SlotPeak

/-!
# Retaining a small prime power in the rising block

Only the absence of a large common prime is used on the large-prime
side. At smaller primes, Kummer bounds the entire exponent by the largest
power in the first i slots. Any additional divisor b of both that product
and the rising block times K! can therefore be retained in the comparison.
-/

@[expose] public section
namespace Erdos699.Peaks.Slots
open Finset E699Whole

private theorem product_bound {n K A : ℕ} {x : ℕ → ℕ} (hA : 2*A = K*(K+1))
    (hx : ∀ k ≤ K, x k ≤ n) : (∏ k ∈ range (K+1), (x k).choose k) ≤ n^A := by
  have he : ∑ k ∈ range (K+1), k = A := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [Finset.sum_range_id_mul_two, Nat.add_sub_cancel, Nat.mul_comm A, hA, Nat.mul_comm K]
  rw [← he, ← prod_pow_eq_pow_sum]
  exact prod_le_prod fun k hk => (Nat.choose_le_pow _ _).trans
    (Nat.pow_le_pow_left (hx k (by have := mem_range.mp hk; omega)) _)

private theorem mass_factor {n i p : ℕ} (hp : p.Prime) :
    (mass n i).factorization p = if p < i then depth n i p else 0 := by
  unfold mass top
  rw [prime_product_factorization (indices i) (fun _ h => (mem_filter.mp h).2) (depth n i) p]
  simp only [indices, mem_filter, mem_range, hp, and_true]

private theorem bulk {n i j K m A b : ℕ} (hij : i < j) (hj : j ≤ n/2)
    (hK : K < i) (hm : m+i ≤ 3*K+1) (hA : 2*A = K*(K+1))
    (hb : b ∣ mass n i) (hz : b ∣ rising n i K * K.factorial)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    (n.choose i)^m * b ≤ n^(3*A) * (mass n i)^m * K.factorial := by
  let X := ∏ k ∈ range (K+1), j.choose k
  let Y := ∏ k ∈ range (K+1), (n-j).choose k
  let Z := rising n i K
  have hX : 0 < X := block_pos_k (x := fun _ => j) (by intro k _; omega)
  have hY : 0 < Y := block_pos_k (x := fun _ => n-j) (by intro k _; omega)
  have hZ : 0 < Z := block_pos_k (x := fun k => n-i+k) (by intro k _; omega)
  have hM := mass_pos n i
  have hB := Nat.pos_of_dvd_of_pos hb hM
  have hC := Nat.choose_pos (by omega : i ≤ n)
  have hd : (n.choose i)^m * b ∣ X*Y*Z * (mass n i)^m * K.factorial := by
    apply (Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)).mp
    intro p hp
    rw [Nat.factorization_mul (by positivity : (n.choose i)^m ≠ 0) hB.ne',
      Nat.factorization_mul (by positivity : X*Y*Z * (mass n i)^m ≠ 0) (Nat.factorial_ne_zero _),
      Nat.factorization_mul (by positivity : X*Y*Z ≠ 0) (by positivity : (mass n i)^m ≠ 0),
      Nat.factorization_mul (by positivity : X*Y ≠ 0) hZ.ne',
      Nat.factorization_mul hX.ne' hY.ne', Nat.factorization_pow, Nat.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [mass_factor hp]
    by_cases hpi : p < i
    · rw [ite_eq_left hpi]
      have h1 := Nat.mul_le_mul_left m (short_valuation (by omega : i < n) hp)
      have h2 : b.factorization p ≤ (Z*K.factorial).factorization p :=
        Nat.factorization_le_factorization_of_dvd_right hz hB.ne' (by positivity)
      rw [Nat.factorization_mul hZ.ne' (Nat.factorial_ne_zero _)] at h2
      simp only [Finsupp.add_apply] at h2
      omega
    · have h1 : b.factorization p ≤ (mass n i).factorization p :=
        Nat.factorization_le_factorization_of_dvd_right hb hB.ne' hM.ne'
      rw [mass_factor hp, ite_eq_right hpi] at h1
      have h2 := gain_count hp hij (by omega : 2*j ≤ n) hK hm (fun _ => 0) (fun _ => 0)
        (fun _ => Nat.zero_le _) (fun _ _ _ => Nat.zero_le _) (fun _ => Nat.zero_le _) hbad
      simp only [ite_eq_right hpi, add_zero] at h2
      change m * (n.choose i).factorization p ≤
        X.factorization p + Y.factorization p + Z.factorization p at h2
      omega
  have hX' : X ≤ n^A := product_bound (x := fun _ => j) hA (by intro _ _; omega)
  have hY' : Y ≤ n^A := product_bound (x := fun _ => n-j) hA (by intro _ _; omega)
  have hZ' : Z ≤ n^A := product_bound (x := fun k => n-i+k) hA (by intro _ _; omega)
  have hxyz : X*Y*Z ≤ n^(3*A) := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul hX' hY') hZ').trans
    rw [← pow_add, ← pow_add, show A+A+A = 3*A by omega]
  exact (Nat.le_of_dvd (by positivity) hd).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hxyz))

set_option exponentiation.threshold 10000 in
theorem comparison {n i j K m A D b : ℕ} (hij : i < j) (hj : j ≤ n/2)
    (hK : K < i) (hm : m+i ≤ 3*K+1) (hA : 2*A = K*(K+1))
    (hD : D+3*A = i*m) (hcost : (2^i * i.factorial)^m * K.factorial ≤ 2^1000)
    (hb : b ∣ mass n i) (hz : b ∣ rising n i K * K.factorial)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    n^D * b ≤ 2^1000 * (mass n i)^m := by
  have hl : n^i ≤ (2^i * i.factorial) * n.choose i := by
    calc
      _ ≤ (2*(n+1-i))^i := Nat.pow_le_pow_left (by omega) _
      _ ≤ 2^i * n.descFactorial i := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
      _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]
  have hn : 0 < n := by omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hn (3*A))
  calc
    _ = (n^i)^m * b := by rw [Nat.mul_right_comm, ← pow_add, hD, pow_mul]
    _ ≤ ((2^i * i.factorial)*n.choose i)^m * b :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl _)
    _ = (2^i * i.factorial)^m * ((n.choose i)^m * b) := by rw [mul_pow, mul_assoc]
    _ ≤ (2^i * i.factorial)^m * (n^(3*A) * (mass n i)^m * K.factorial) :=
      Nat.mul_le_mul_left _ (bulk hij hj hK hm hA hb hz hbad)
    _ = ((2^i * i.factorial)^m * K.factorial) * (mass n i)^m * n^(3*A) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcost)

end Erdos699.Peaks.Slots
