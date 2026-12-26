module

public import Erdos699.CubicNeighbors
public import Erdos699.CubicHessianFloor

/-!
# Large prime powers near a row and transfer to shorter products

The row shapes and the shift question are motivated by N. F. Martini,
rolottr/erdos-699-binomial-gcd, RowFamilies and UniformGap (v0.6.1).
We derive the estimates from the local neighbour and discriminant bounds.
-/

@[expose] public section
namespace Erdos699

theorem desc_mono_dvd {k i : ℕ} (n : ℕ) (h : k ≤ i) :
    n.descFactorial k ∣ n.descFactorial i := by
  induction i, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ i _ ih =>
    rw [Nat.descFactorial_succ]
    exact dvd_mul_of_dvd_right ih _

/-- Transfer a divisor of any initial product, retaining its length.
All prime divisors of m exceed i, so we can remove the factorial. -/
theorem transfer_initial_choose {n i j k m : ℕ} (hki : k ≤ i) (hij : i ≤ j)
    (hm : m ∣ n.descFactorial k) (hpr : ∀ q : ℕ, q.Prime → q ∣ m → i < q)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    m ∣ j.choose k := by
  have hn (l : ℕ) (hl : l ≤ i) (hk : k ≤ l) : m ∣ n.choose l := by
    have hc : Nat.Coprime m l.factorial := Nat.coprime_of_dvd fun q hq hd hf =>
      (hpr q hq hd).not_ge ((hq.dvd_factorial.mp hf).trans hl)
    apply hc.dvd_of_dvd_mul_left
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact hm.trans (desc_mono_dvd n hk)
  have hc : Nat.Coprime m (Nat.gcd (n.choose k) (n.choose j)) := by
    apply Nat.coprime_of_dvd
    intro q hq hd hg
    exact hbad ⟨q,hq,(hpr q hq hd).le,
      Nat.dvd_gcd (hd.trans (hn i le_rfl hki)) (hg.trans (Nat.gcd_dvd_right _ _))⟩
  exact hc.dvd_of_dvd_mul_left ((hn k hki le_rfl).trans (choose_dvd_gcd_mul (hki.trans hij)))

/-- The condition at offset t holds on both sides of the binomial row. -/
theorem transfer_shift_both {n i j t m : ℕ} (ht : t < i) (hij : i ≤ j) (hj : j ≤ n/2)
    (hm : m ∣ n-t) (hpr : ∀ q : ℕ, q.Prime → q ∣ m → i < q)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    m ∣ j.choose (t+1) ∧ m ∣ (n-j).choose (t+1) := by
  have hd : m ∣ n.descFactorial (t+1) := by
    rw [Nat.descFactorial_succ]
    exact dvd_mul_of_dvd_left hm _
  refine ⟨transfer_initial_choose ht hij hd hpr hbad,
    transfer_initial_choose (j:=n-j) ht (by omega) hd hpr ?_⟩
  rwa [Nat.choose_symm (by omega : j ≤ n)]

private theorem cubic_only_two {n j : ℕ}
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2 := by
  intro p hp hd
  have := hp.two_le
  by_contra hne
  exact hbad ⟨p,hp,by omega,hd⟩

/-- No parity condition on c is needed. -/
theorem cubic_first_row {n j c p e : ℕ} (hp : p.Prime)
    (hn : n = c * p^e + 1) (hx : c^2 ≤ p^e) (hj : 3 < j) (hjn : j ≤ n/2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra hbad
  have hd : p^e ∣ n-1 := by rw [hn, Nat.add_sub_cancel]; exact dvd_mul_left _ _
  have h := Erdos699I3.i3_first_power hj (by omega) (cubic_only_two hbad)
    (one_dvd n) odd_one hp hd
  have h1 := Nat.pow_le_pow_left (show 2*n ≤ 3*(c*p^e) by omega) 4
  have h2 := Nat.mul_le_mul_right ((p^e)^4) (Nat.pow_le_pow_left hx 2)
  linarith only [h, h1, h2, Nat.zero_le ((p^e)^6)]

/-- A linear threshold for a prime power in the second neighbour. -/
theorem cubic_second_row {n j c p e : ℕ} (hp : p.Prime)
    (hn : n = 2*c*p^e + 2) (hx : 4*c < p^e) (hj : 3 < j) (hjn : j ≤ n/2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra hbad
  have hd : p^e ∣ (n-2)/2 := by
    rw [hn, Nat.add_sub_cancel, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact dvd_mul_left _ _
  have h := (Erdos699I3.i3_second_power hj (by omega) (cubic_only_two hbad)
    (one_dvd n) odd_one hp hd).1
  have hc : c ≠ 0 := by intro he; rw [he, mul_zero, zero_mul] at hn; omega
  have h4 : 4 ≤ p^e := by omega
  linarith only [hn, h, h4, Nat.mul_le_mul_right (p^e) (show 4*c+1 ≤ p^e by omega)]

/-- This row needs only an odd factor u, with no primality hypothesis. -/
theorem cubic_odd_factor_row {n j c u : ℕ} (hu : Odd u) (hn : n = c*u)
    (hx : 27*c ≤ 24144*u^3) (hj : 3 < j) (hjn : j ≤ n/2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra hbad
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hb⟩ :=
    Erdos699I3.i3_hessian_floor hj (by omega) (cubic_only_two hbad)
  have h := hb u (by rw [hn]; exact dvd_mul_left _ _) hu
  linarith only [hn,h,Nat.mul_le_mul_right u hx]

end Erdos699
