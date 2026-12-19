module

public import Erdos699.CubicEvenHeight

/-!
# A nine-elevenths bound at slopes with even denominator

For a bad cubic pair and integers `0 ≤ 2a ≤ q` with `q` even and `a` odd,
the distance `|qj-an|` satisfies `n^9 < 2^53 q |qj-an|^11` as soon as
`2^151 q^60 ≤ n`. The last theorem applies the estimate to a digit block
at any power of an active prime.
-/

@[expose] public section
namespace Erdos699I3

namespace EvenSlope

lemma arithmetic {n j m a b x z : ℤ}
    (hx : x = 2 * m * j - a * (n - 1) - m) (hb : b = m - a) (hz : z = n - 2)
    (h1 : n - 1 ∣ 3 * (j * (j - 1))) (h2 : n - 2 ∣ j * (j - 1) * (j - 2)) :
    1 + z ∣ 3 * (x ^ 2 - m ^ 2) ∧ z ∣ cubic m b x := by
  constructor
  · obtain ⟨u, hu⟩ := h1
    refine ⟨4 * m ^ 2 * u + 3 * a * (a * (n - 1) - 4 * m * j + 2 * m), ?_⟩
    rw [hx, hz]
    linear_combination 4 * m ^ 2 * hu
  · have h : x - b ≡ 2 * m * (j - 1) [ZMOD z] :=
      Int.modEq_iff_dvd.mpr ⟨a, by rw [hx, hb, hz]; ring⟩
    have hh := h.mul ((h.pow 2).sub_right (4 * m ^ 2))
    apply Int.modEq_zero_iff_dvd.mp
    apply hh.trans
    apply Int.modEq_zero_iff_dvd.mpr
    rw [hz]
    convert h2.mul_left ((2 * m) ^ 3) using 1
    ring

private lemma distance {n m X d : ℤ} (hm : 0 < m)
    (hX : m ≤ X) (hx : X ≤ d + m) (hn : 2 ^ 211 * m ^ 60 ≤ n)
    (h : n ≤ 2 ^ 210 * m ^ 60 ∨ n ^ 9 ≤ 2 ^ 42 * m * X ^ 11) :
    n ^ 9 < 2 ^ 54 * m * d ^ 11 := by
  have hw : 0 < m ^ 60 := by positivity
  have hn1 : 1 ≤ n := by omega
  have h' : n ^ 9 ≤ 2 ^ 42 * m * X ^ 11 := h.resolve_left (by omega)
  have hx0 : 0 < X := hm.trans_le hX
  have hmd : m < d := by
    by_contra! hle
    have ha := pow_le_pow_left₀ hx0.le (show X ≤ 2 * m by omega) 11
    have hb := pow_le_pow_right₀ (show 1 ≤ m by omega) (by decide : (12 : ℕ) ≤ 60)
    have hc : n ≤ n ^ 9 := by simpa using pow_le_pow_right₀ hn1 (by decide : (1 : ℕ) ≤ 9)
    linarith only [hn, hw, h', mul_le_mul_of_nonneg_left ha hm.le, hb, hc]
  have hd0 : 0 < d := hm.trans hmd
  have ha := pow_le_pow_left₀ hx0.le (show X ≤ 2 * d by omega) 11
  linarith only [h', mul_le_mul_of_nonneg_left ha hm.le, show 0 < m * d ^ 11 by positivity]

/-- A nonzero value of the slope polynomial implies the height bound. -/
theorem value_bound {n j m a : ℤ} (hj : 3 < j) (hjn : 2 * j < n)
    (h1 : n - 1 ∣ 3 * (j * (j - 1)))
    (h2 : n - 2 ∣ j * (j - 1) * (j - 2)) (hm : 0 < m)
    (ha : 0 ≤ a) (ham : a ≤ m) (hn : 2 ^ 211 * m ^ 60 ≤ n)
    (hne : eval terms m (m-a) (2*m*j-a*(n-1)-m) (n-2) ≠ 0) :
    n ^ 9 < 2 ^ 54 * m * |2 * m * j - a * n| ^ 11 := by
  let b := m - a
  let z := n - 2
  let x := 2 * m * j - a * (n - 1) - m
  let X := max m |x|
  obtain ⟨hd, hf⟩ := arithmetic (m := m) (a := a) rfl rfl rfl h1 h2
  have hb : |b| ≤ m := by unfold b; rw [abs_le]; omega
  have hmx : m ≤ X := le_max_left _ _
  have hxx : |x| ≤ X := le_max_right _ _
  have hX : X ≤ m * n := by
    have hmn : m ≤ m * n := le_mul_of_one_le_right hm.le (by omega)
    apply max_le hmn
    unfold x
    rw [abs_le]
    have hs := mul_le_mul_of_nonneg_right ham (show 0 ≤ n - 1 by omega)
    have hv := mul_le_mul_of_nonneg_left hjn.le hm.le
    have hu := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * j by omega) hm.le
    have hw := mul_nonneg ha (show 0 ≤ n - 1 by omega)
    constructor <;> linarith only [hs, hv, hu, hw, hm]
  have hx : X ≤ |2 * m * j - a * n| + m := by
    apply max_le (by have := abs_nonneg (2 * m * j - a * n); omega)
    rw [show x = (2 * m * j - a * n) - b by unfold x b; ring]
    exact (abs_sub _ _).trans (add_le_add_right hb _)
  have hu := poly_height (by omega : 4 ≤ n) (show z = n - 2 from rfl)
    hb hmx hxx hX (poly_dvd hd hf) hne
  exact distance hm hmx hx hn hu

private lemma estimate {n j m a : ℤ} (hj : 3 < j) (hjn : 2 * j < n)
    (h128 : 128 ∣ n) (h1 : n - 1 ∣ 3 * (j * (j - 1)))
    (h2 : n - 2 ∣ j * (j - 1) * (j - 2)) (hm : 0 < m)
    (ha : 0 ≤ a) (ham : a ≤ m) (ho : Odd a) (hn : 2 ^ 211 * m ^ 60 ≤ n) :
    n ^ 9 < 2 ^ 54 * m * |2 * m * j - a * n| ^ 11 := by
  let b := m - a
  let z := n - 2
  let x := 2 * m * j - a * (n - 1) - m
  have hxe : 2 ∣ x + b := by
    obtain ⟨u, hu⟩ := h128
    refine ⟨m * j - 64 * a * u, ?_⟩
    unfold x b
    linear_combination -a * hu
  have hne := poly_ne (m := m) (b := b) (x := x) (z := z) (by unfold z; omega)
    (by rwa [show m - b = a by unfold b; ring]) hxe
  exact value_bound hj hjn h1 h2 hm ha ham hn hne

lemma cast_dist (x y : ℕ) : (Nat.dist x y : ℤ) = |(x : ℤ) - y| := by
  rcases le_total x y with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (Int.ofNat_le.mpr h))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr h))]

end EvenSlope

/-- The distance from any slope with odd numerator and even denominator.
The denominator can grow with the row, and the fraction need not be reduced. -/
theorem i3_even_slope {n j q a : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hq : Even q) (ha : Odd a) (haq : 2 * a ≤ q) (hn : 2 ^ 151 * q ^ 60 ≤ n) :
    n ^ 9 < 2 ^ 53 * q * (Nat.dist (q * j) (a * n)) ^ 11 := by
  obtain ⟨_, hlt, h1, h2⟩ := i3_constraints hj hjn hg
  have ht2 : n - 2 ∣ j * (j - 1) * (j - 2) := (Nat.dvd_mul_left _ (n - 1)).trans h2
  have h128 : 128 ∣ n := (show 128 ∣ 2 ^ 18 by decide).trans (i3_two_power hj hjn hg)
  obtain ⟨m, hq⟩ := hq
  have hqm : q = 2 * m := by omega
  have hma : a ≤ m := by omega
  have hm : 0 < m := by have := Nat.odd_iff.mp ha; omega
  have hn' : 2 ^ 211 * m ^ 60 ≤ n := by rw [hqm] at hn; linarith only [hn]
  have ha' : Odd (a : ℤ) := by exact_mod_cast ha
  rw [hqm]
  zify [show 2 ≤ n by omega, show 1 ≤ n by omega, show 2 ≤ j by omega, show 1 ≤ j by omega]
    at hj hlt h128 h1 ht2 hm hma hn' ⊢
  rw [EvenSlope.cast_dist, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  have h := EvenSlope.estimate hj hlt h128 h1 ht2 hm (by positivity) hma ha' hn'
  convert h using 1
  ring

/-- An active prime cannot have a small remainder on a block with even
row quotient and odd column quotient, uniformly in that prime and exponent. -/
theorem i3_even_digit {n j p k : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hp : p.Prime) (hne : p ≠ 2) (hactive : p ∣ n.choose 3)
    (hq : Even (n / p ^ k)) (ha : Odd (j / p ^ k)) (hn : 2 ^ 151 * (n / p ^ k) ^ 60 ≤ n) :
    n ^ 9 < 2 ^ 53 * (n / p ^ k) * ((n / p ^ k) * (n % p ^ k)) ^ 11 := by
  let P := p ^ k
  let q := n / P
  let a := j / P
  have hP : 0 < P := pow_pos hp.pos _
  have haq : 2 * a ≤ q := by
    apply (Nat.le_div_iff_mul_le hP).mpr
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self j P)).trans hjn
  have hnd : ¬ p ∣ n.choose j := fun h => hne (hg p hp (Nat.dvd_gcd hactive h))
  have hr : j % P ≤ n % P :=
    digit_lemma hp (Nat.mod_le n P) (Nat.mod_lt n hP) (Nat.dvd_sub_mod n) (by omega) hnd
  have hdist : Nat.dist (q * j) (a * n) ≤ q * (n % P) := by
    have hj' : q * j = q * (P * a) + q * (j % P) := by
      rw [← mul_add, show P * a + j % P = j from Nat.div_add_mod j P]
    have hn' : a * n = q * (P * a) + a * (n % P) := by
      rw [show q * (P * a) = a * (P * q) by ring, ← mul_add,
        show P * q + n % P = n from Nat.div_add_mod n P]
    rw [hj', hn', Nat.dist_eq_max_sub_min]
    have hs := Nat.mul_le_mul_left q hr
    have ht := Nat.mul_le_mul_right (n % P) (show a ≤ q by omega)
    omega
  exact (i3_even_slope hj hjn hg hq ha haq hn).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdist 11))

end Erdos699I3
