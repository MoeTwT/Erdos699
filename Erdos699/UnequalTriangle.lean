module

public import Erdos699.Triangle
public import Erdos699.SlotPeak

/-!
# An asymmetric form of the triangular product

The first side has length u and the other two sides have length v.
Retaining j in the first side gives a power restriction at the edge
of the row. The divisibility argument follows Triangle.lean.
-/

@[expose] public section
namespace Erdos699.Edge
open Finset Peaks Slots

private theorem layer_le {f : ℕ → ℕ} {k n : ℕ} (h : ∀ a ≤ k, f a ≤ n) :
    layer f k ≤ n ^ (k * (k + 1) / 2) := by
  have hs : (∑ a ∈ range (k + 1), (k - a)) = k * (k + 1) / 2 := by
    have ht := Finset.sum_range_reflect (fun a : ℕ => a) (k + 1)
    rw [Finset.sum_range_id] at ht
    simpa only [Nat.add_sub_cancel, mul_comm (k + 1) k] using ht
  rw [← hs, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun a ha =>
    Nat.pow_le_pow_left (h a (Nat.le_of_lt_succ (mem_range.mp ha))) _)

private theorem layer_pos {f : ℕ → ℕ} {k : ℕ} (h : ∀ a ≤ k, 0 < f a) :
    0 < layer f k :=
  Finset.prod_pos (fun a ha => pow_pos (h a (Nat.le_of_lt_succ (mem_range.mp ha))) _)

private theorem layer_dvd {f : ℕ → ℕ} {a k q : ℕ} (h : q ∣ f a) :
    q ^ (k - a) ∣ layer f k := by
  by_cases hk : a ≤ k
  · exact (pow_dvd_pow_of_dvd h _).trans
      (Finset.dvd_prod_of_mem (fun x => f x ^ (k - x)) (mem_range.mpr (by omega : a < k + 1)))
  · simp [Nat.sub_eq_zero_of_le (by omega : k ≤ a)]


private def mixed (n i j u v : ℕ) :=
  layer (fun a => j - a) u * layer (fun a => n - j - a) v *
    layer (fun a => n - (i - 1 - a)) v

private theorem mixed_pos {n i j u v : ℕ} (hij : i < j) (hj : j ≤ n / 2)
    (hu : u ≤ i) (hv : v ≤ i) : 0 < mixed n i j u v :=
  Nat.mul_pos (Nat.mul_pos (layer_pos (by intros; omega)) (layer_pos (by intros; omega)))
    (layer_pos (by intros; omega))

private theorem mixed_le (n i j u v : ℕ) :
    mixed n i j u v ≤ j^(u*(u+1)/2)*n^(v*(v+1)/2+v*(v+1)/2) := by
  rw [pow_add, ← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (layer_le (by intros; omega))
    (layer_le (by intros; omega))) (layer_le (by intros; omega))

private theorem mixed_power {n i j u v p e : ℕ} (hp : p.Prime)
    (hij : i < j) (hj : j ≤ n / 2)
    (he : e = (n.choose i).factorization p - (n.choose j).factorization p) :
    (p ^ e) ^ (u+v+v+1-i) ∣ mixed n i j u v := by
  by_cases he0 : e = 0
  · simp [he0]
  obtain ⟨s, t, hr, hsj, ht, hq⟩ :=
    separated_digits hp (by omega : i ≤ n) (by omega : j ≤ n) he (by omega)
  let w := i - 1 - (s + t)
  have hu : p ^ e ∣ n - (i - 1 - w) := by
    rwa [show i - 1 - w = s + t by dsimp [w]; omega]
  have hm : u+v+v+1-i ≤ (u - s) + (v - t) + (v - w) := by dsimp [w]; omega
  refine (pow_dvd_pow (p ^ e) hm).trans ?_
  rw [pow_add, pow_add]
  exact mul_dvd_mul (mul_dvd_mul
    (layer_dvd (f := fun a => j - a) hsj)
    (layer_dvd (f := fun a => n - j - a) ht))
    (layer_dvd (f := fun a => n - (i - 1 - a)) (a := w) hu)

/- An unconditional divisibility for the entire reduced denominator, including
primes smaller than i. No counterexample hypothesis is needed. -/
private theorem mixed_divisibility {n i j u v : ℕ} (hij : i < j) (hj : j ≤ n / 2) (hu : u ≤ i) (hv : v ≤ i) :
    (n.choose i / Nat.gcd (n.choose i) (n.choose j)) ^ (u+v+v+1-i) ∣
      mixed n i j u v := by
  have hi0 := Nat.choose_ne_zero (show i ≤ n by omega)
  have hj0 := Nat.choose_ne_zero (show j ≤ n by omega)
  have ht := (mixed_pos hij hj hu hv).ne'
  have hg := Nat.gcd_dvd_left (n.choose i) (n.choose j)
  have hd := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hg)
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hi0))
  apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ hd.ne') ht).mp
  intro p hp
  apply (hp.pow_dvd_iff_le_factorization ht).mp
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_comm, pow_mul,
    Nat.factorization_div hg, Nat.factorization_gcd hi0 hj0, Finsupp.tsub_apply,
    Finsupp.inf_apply]
  exact mixed_power hp hij hj (by omega)


theorem mixed_growth {n i j u v : ℕ} (hij : i < j) (hj : j ≤ n / 2)
    (hu : u ≤ i) (hv : v ≤ i) :
    (n.choose i)^(u+v+v+1-i) ≤ j^(u*(u+1)/2)*n^(v*(v+1)/2+v*(v+1)/2) *
      Nat.gcd (n.choose i) (n.choose j)^(u+v+v+1-i) := by
  have h := (Nat.le_of_dvd (mixed_pos hij hj hu hv)
    (mixed_divisibility hij hj hu hv)).trans (mixed_le n i j u v)
  have ht := Nat.mul_le_mul_right (Nat.gcd (n.choose i) (n.choose j)^(u+v+v+1-i)) h
  rwa [← mul_pow, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at ht

theorem gcd_le_mass {n i j : ℕ} (hij : i < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    Nat.gcd (n.choose i) (n.choose j) ≤ mass n i := by
  let g := Nat.gcd (n.choose i) (n.choose j)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.choose_pos (by omega : i ≤ n))
  apply Nat.le_of_dvd (mass_pos n i)
  apply (Nat.factorization_prime_le_iff_dvd hg.ne' (mass_pos n i).ne').mp
  intro p hp
  by_cases hd : p ∣ g
  · have hpi : p < i := lt_of_not_ge (fun h => hbad ⟨p,hp,h,hd⟩)
    have h1 : g.factorization p ≤ depth n i p :=
      (Nat.factorization_le_factorization_of_dvd_right (Nat.gcd_dvd_left _ _) hg.ne'
        (Nat.choose_ne_zero (by omega : i ≤ n))).trans (short_valuation (by omega) hp)
    have h2 : top n i p ∣ mass n i := top_dvd_mass (mem_filter.mpr ⟨mem_range.mpr hpi,hp⟩)
    exact h1.trans ((hp.pow_dvd_iff_le_factorization (mass_pos n i).ne').mp h2)
  · exact (Nat.factorization_eq_zero_of_not_dvd hd).le.trans (Nat.zero_le _)

theorem gcd_le_total {n i j : ℕ} (hij : i < j) (hj : j ≤ n/2) (hi : i ≤ 34)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    Nat.gcd (n.choose i) (n.choose j) ≤ total n i :=
  (gcd_le_mass hij hj hbad).trans
    (prod_le_prod fun _ hp => top_le hi (mem_filter.mp hp).2.pos)

theorem compare {n j F A B a b : ℕ} (hn : 1 < n)
    (h : n^F ≤ j^A*n^B) (hd : a*A+B*b < F*b) : n^a < j^b := by
  by_contra! he
  have hu := Nat.pow_le_pow_left h b
  rw [mul_pow, ← pow_mul n F, ← pow_mul j A, Nat.mul_comm A, pow_mul j b, ← pow_mul n B] at hu
  have ht := hu.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he A))
  rw [← pow_mul, ← pow_add] at ht
  exact (Nat.pow_lt_pow_right hn hd).not_ge ht

theorem force {n i j u v M U K C W a b : ℕ}
    (hij : i < j) (hj : j ≤ n/2) (hn : 2^K ≤ n)
    (hu : u ≤ i) (hv : v ≤ i) (hc : i^(i*(u+v+v+1-i)) ≤ 2^W) (hw : W*M ≤ K*C)
    (hg : Nat.gcd (n.choose i) (n.choose j)^M ≤ n^U)
    (hd : a*(u*(u+1)/2*M) +
      ((v*(v+1)/2+v*(v+1)/2)*M + U*(u+v+v+1-i) + C)*b <
      (i*(u+v+v+1-i)*M)*b) : n^a < j^b := by
  let m := u+v+v+1-i
  let A := u*(u+1)/2
  let B := v*(v+1)/2+v*(v+1)/2
  let g := Nat.gcd (n.choose i) (n.choose j)
  have h0 := choose_mul_pow_le (n := n) (j := i) (i := i) (by omega)
  rw [Nat.choose_self, one_mul] at h0
  have h1 : n^(i*m) ≤ (j^A*n^B*g^m) * i^(i*m) := by
    have h := Nat.pow_le_pow_left h0 m
    rw [mul_pow, ← pow_mul, ← pow_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ (mixed_growth hij hj hu hv))
  have h2 : (i^(i*m))^M ≤ n^C := by
    apply (Nat.pow_le_pow_left hc M).trans
    apply le_trans _ (Nat.pow_le_pow_left hn C)
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hw
  have h3 : (g^m)^M ≤ n^(U*m) := by
    rw [← pow_mul, Nat.mul_comm m M, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left hg _
  have h4 : n^(i*m*M) ≤ j^(A*M)*n^(B*M+U*m+C) := by
    rw [pow_mul]
    apply (Nat.pow_le_pow_left h1 M).trans
    rw [mul_pow, mul_pow, mul_pow, pow_add n (B*M+U*m) C, pow_add n (B*M) (U*m),
      ← mul_assoc, ← mul_assoc, pow_mul j A, pow_mul n B]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h2
  exact compare (by omega) h4 hd

end Erdos699.Edge
