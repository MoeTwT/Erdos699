module

public import Erdos699.CubicRational
public import Erdos699.CubicCover
public import Erdos699.CubicLarge

/-!
# A nonvanishing integral form at every rational direction

The irreducible cubic associated with a bad pair is discussed in the Plasma
note cubic_irreducibility. We use the gcd-normalized coordinates of CubicCover
and a different proof. A root would give one of two strong divisibilities
by completing a square at the reduced column. Its real size contradicts
the already proved rational slope estimate at denominator 6 or 12.
-/

@[expose] public section
namespace Erdos699I3
namespace Form

structure Model (n j : ℕ) where
  G : ℕ
  N : ℕ
  J : ℕ
  X : ℕ
  q : ℕ
  gcd : G = n.gcd j
  row : n = G * N
  col : j = G * J
  support : N ∣ 3 * 2 ^ n.factorization 2
  odd : Odd J
  oddX : Odd X
  even : 4 ∣ n
  top : G ^ 2 * X < n
  small : q * G < 3 * X
  left : 3 * (J : ℤ) * (N - (J : ℤ)) = ((G : ℤ) * N - 1) * X
  right : 2 * (X : ℤ) * (N - 2 * (J : ℤ)) = ((G : ℤ) * N - 2) * q

theorem exists_data {n j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ m : Model n j, ∃ C : ℕ, 2 ∣ m.N ∧ Cover.Data m.G m.N m.X C m.q := by
  obtain ⟨G,N,J,K,X,C,q,hG,hn,hj',hN,hjk,hs,he,ho,hx,hu,hq,d⟩ :=
    i3_cover_coordinates hj hjn hg
  have h4 := (i3_constraints hj hjn hg).1
  have hjodd : Odd J := by
    apply Nat.odd_iff.mpr
    by_contra! h
    have hd : G * 2 ∣ G := by
      rw [hG]
      apply Nat.dvd_gcd
      · rw [← hG, hn]; exact Nat.mul_dvd_mul_left G he
      · rw [← hG, hj']; exact Nat.mul_dvd_mul_left G (by omega)
    have := Nat.le_of_dvd d.gpos hd
    have := d.gpos
    omega
  refine ⟨⟨G, N, J, X, q, hG, hn, hj', hs, hjodd, ho, h4, hu, d.error, ?_, ?_⟩, C, he, d⟩
  · zify [show 1 ≤ n by omega] at hx
    have hn' : (G : ℤ) * N = n := by exact_mod_cast hn.symm
    have hk : (N : ℤ) - J = K := by omega
    rw [hn', hk, mul_assoc]
    exact hx
  · have hq' : 2 * X * (K - J) = (n - 2) * q := by
      rw [mul_assoc, hq, ← mul_assoc, show 2 * ((n - 2) / 2) = n - 2 by omega]
    zify [hjk.le, show 2 ≤ n by omega] at hq'
    rw [show (G : ℤ) * N = n by exact_mod_cast hn.symm,
      show (N : ℤ) - 2 * J = K - (J : ℤ) by omega]
    exact hq'

theorem exists_model {n j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    Nonempty (Model n j) := by
  obtain ⟨m,_⟩ := exists_data hj hjn hg
  exact ⟨m⟩

variable {n j : ℕ}

def Model.form (m : Model n j) (r w : ℤ) : ℤ :=
  3*r^3 - 3*m.X*r*w^2 + m.q*w^3

private theorem content {N G a X q : ℤ}
    (hl : 3*a*(N-a) = (G*N-1)*X) (hr : 2*X*(N-2*a) = (G*N-2)*q)
    (h4 : 4 ∣ G*N) (ha : Odd a) (hX : Odd X) :
    N ∣ 3*a^2-X ∧ N^2 ∣ 3*a^3 - 3*X*a + q := by
  have ht : 3*a^2-X = N*(3*a-G*X) := by linarith only [hl]
  have hh : (G*N-2) * (3*a^3 - 3*X*a + q) = N^2 * (3*a-G*X)*(G*a-2) := by
    linear_combination -hr + (G*N*a - 2*a - 2*N) * ht
  refine ⟨⟨_,ht⟩, ?_⟩
  obtain ⟨b, hb⟩ := h4
  have h2 : 2 ∣ (3*a-G*X)*(G*a-2) := by
    by_cases hg : 2 ∣ G
    · exact (show 2 ∣ G*a-2 from dvd_sub (hg.mul_right _) (dvd_refl _)).mul_left _
    · have hh' := (Int.odd_iff.mpr (show G%2=1 by omega)).mul hX
      exact (show 2 ∣ 3*a-G*X by have := Int.odd_iff.mp ha; have := Int.odd_iff.mp hh'; omega).mul_right _
  obtain ⟨k,hk⟩ := h2
  have hs : (2*b-1)*(3*a^3-3*X*a+q) = N^2*k := by
    rw [hb, mul_assoc (N^2), hk] at hh
    linarith only [hh]
  have hc : IsCoprime (2*b-1) N := by
    have h : IsCoprime (2*b-1) (G*N) := by
      rw [hb]
      exact ⟨-(2*b+1), b, by ring⟩
    exact h.of_isCoprime_of_dvd_right (dvd_mul_left _ _)
  exact hc.symm.pow_left.dvd_of_dvd_mul_left ⟨k,hs⟩

private theorem basic (m : Model n j) :
    (m.N : ℤ) ∣ 3*(m.J : ℤ)^2 - m.X ∧ (m.N : ℤ)^2 ∣ m.form m.J 1 := by
  have h4 : (4 : ℤ) ∣ (m.G : ℤ) * m.N := by
    exact_mod_cast (by rw [← m.row]; exact m.even : 4 ∣ m.G * m.N)
  have ha : Odd (m.J : ℤ) := by exact_mod_cast m.odd
  have hx : Odd (m.X : ℤ) := by exact_mod_cast m.oddX
  simpa [Model.form] using content m.left m.right h4 ha hx

/-- Every shifted value at a lattice point is divisible by the square
of the reduced row, without restrictions on the two coordinates. -/
theorem lattice (m : Model n j) (w z : ℤ) :
    (m.N : ℤ)^2 ∣ m.form (w*m.J - z*m.N) w := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := basic m
  refine ⟨w^3*v - 3*w^2*z*u + 9*w*m.J*z^2 - 3*z^3*m.N, ?_⟩
  unfold Model.form at hv ⊢
  linear_combination w^3 * hv - 3*w^2*z*m.N * hu

private theorem factor {N a X q y : ℤ} (hu : N ∣ 3*a^2-X)
    (hv : N^2 ∣ 3*a^3-3*X*a+q) (hy : 3*y^3-3*X*y+q = 0) :
    N ∣ 6*(a-y)*(2*a+y) := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  have hz : N^2 ∣ (6*(a-y)*(2*a+y) - 3*N*u)^2 := by
    refine ⟨9*u^2 - 12*(2*a+y)*v, ?_⟩
    linear_combination -12*(2*a+y) * hv + 12*(2*a+y) * hy + 36*(a-y)*(2*a+y) * hu
  have ht := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hz
  exact (dvd_sub_left (show N ∣ 3*N*u by exact (dvd_mul_left _ _).mul_right _)).mp ht

private theorem peel {N r s : ℤ} {t : ℕ} (hd : N ∣ 3*2^t) (ho : Odd s)
    (h : N ∣ 6*r*s) : N ∣ 6*r := by
  have hc : IsCoprime s (2 : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    exact Nat.coprime_two_right.mpr ho.natAbs
  obtain ⟨a,b,hb⟩ := (show IsCoprime s (2^t) from hc.pow_right)
  have he : 6*r = a*(6*r*s) + (2*r*b)*(3*2^t) := by linear_combination -6*r * hb
  exact he ▸ dvd_add (h.mul_left _) (hd.mul_left _)

private theorem root_divides (m : Model n j) {y : ℤ} (hy : m.form y 1 = 0) :
    (m.N : ℤ) ∣ 6*((m.J : ℤ)-y) ∨ (m.N : ℤ) ∣ 6*(2*(m.J : ℤ)+y) := by
  have hv := basic m
  have hu : (m.N : ℤ) ∣ 6*((m.J : ℤ)-y)*(2*(m.J : ℤ)+y) :=
    factor (q := m.q) hv.1 (by simpa [Model.form] using hv.2) (by simpa [Model.form] using hy)
  have hs : (m.N : ℤ) ∣ 3*2^n.factorization 2 := by exact_mod_cast m.support
  have hj := Nat.odd_iff.mp m.odd
  by_cases h : 2 ∣ y
  · right
    rw [mul_right_comm] at hu
    exact peel hs (Int.odd_iff.mpr (by omega)) hu
  · exact .inl (peel hs (Int.odd_iff.mpr (by omega)) hu)

private theorem root_size (m : Model n j) {y : ℤ} (hy : m.form y 1 = 0) :
    ((m.G : ℤ)*y)^2 ≤ 2*(n : ℤ) := by
  let v : ℤ := m.G * y
  let K : ℤ := (m.G : ℤ)^2 * m.X
  have hk : K < n := by unfold K; exact_mod_cast m.top
  have hq : (m.G : ℤ)^3*m.q ≤ 3*K := by
    have h := Nat.mul_le_mul_left (m.G ^ 2) m.small.le
    unfold K
    zify at h
    linarith only [h]
  have hb : 3*v^3 = 3*K*v - (m.G : ℤ)^3*m.q := by
    unfold Model.form at hy
    unfold v K
    linear_combination (m.G : ℤ)^3 * hy
  have hK : 0 ≤ K := by unfold K; positivity
  have hh : 3*|v|^3 ≤ 3*K*|v| + 3*K := by
    have h := abs_sub (3*K*v) ((m.G : ℤ)^3*m.q)
    rw [← hb, abs_mul, abs_pow, abs_of_pos (by decide : (0 : ℤ) < 3), abs_mul (3*K) v,
      abs_of_nonneg (by positivity : 0 ≤ 3*K), abs_of_nonneg (by positivity : 0 ≤ (m.G : ℤ)^3*m.q)] at h
    exact h.trans (by omega)
  change v^2 ≤ 2*(n : ℤ)
  by_cases hz : v = 0
  · rw [hz]; simp
  have hv := Int.one_le_abs hz
  rw [← sq_abs]
  apply le_of_mul_le_mul_right _ (show 0 < |v| by omega)
  linarith only [hh, mul_le_mul_of_nonneg_left hv hK,
    mul_le_mul_of_nonneg_right hk.le (abs_nonneg v)]


theorem dist_cast (x y : ℕ) : (Nat.dist x y : ℤ) = |(x : ℤ) - y| := by
  rcases le_total x y with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (Int.ofNat_le.mpr h))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr h))]

private theorem forbidden {w : ℕ} {r : ℤ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hw : w = 6 ∨ w = 12) (hr : r^2 ≤ 72*(n : ℤ))
    (hd : (n : ℤ) ∣ (w : ℤ)*j-r) : False := by
  have hbig := (i3_large_row hj hjn hg).2
  have hn0 : 0 < (n : ℤ) := by omega
  have hq : 2 ^ 18 * w ^ 6 ≤ n := by rcases hw with rfl | rfl <;> omega
  obtain ⟨a,ha⟩ := hd
  have hb : |r| < n := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [sq_abs]
    nlinarith only [hr, show (73 : ℤ) ≤ n by omega, hn0]
  have hrr := abs_lt.mp hb
  have ha0 : 0 ≤ a := by
    by_contra! h
    have hne := mul_le_mul_of_nonneg_left (show a ≤ -1 by omega) hn0.le
    have hu : 0 ≤ (w : ℤ)*j := by positivity
    linarith
  have haq : 2*a ≤ (w : ℤ) := by
    by_contra! h
    have hh : (w : ℤ) + 2 ≤ 2*a := by omega
    have hm := mul_le_mul_of_nonneg_left hh hn0.le
    have hqj := mul_le_mul_of_nonneg_left (show 2*(j : ℤ) ≤ n by omega)
      (show 0 ≤ (w : ℤ) by positivity)
    linarith
  have hsmall := i3_rational_bound hj hjn hg (by omega : 1 ≤ w)
    (by omega : 2 * a.toNat ≤ w) hq
  zify at hsmall
  rw [dist_cast, Nat.cast_mul, Nat.cast_mul, Int.toNat_of_nonneg ha0,
    show (w : ℤ) * j - a * n = r by linarith only [ha]] at hsmall
  have hs := pow_lt_pow_left₀ hsmall (by positivity) (by decide : 2 ≠ 0)
  rw [mul_pow, ← pow_mul |r|, show 3 * 2 = 2 * 3 by decide, pow_mul |r|, sq_abs] at hs
  have hv := pow_le_pow_left₀ (sq_nonneg r) hr 3
  have ht := mul_le_mul_of_nonneg_right
    (show (100000000 : ℤ) ≤ n by omega) (show 0 ≤ (n : ℤ)^3 by positivity)
  linarith only [hs, hv, ht, show 0 < (n : ℤ)^3 by positivity]

/-- An integral root must be within O(√n) of a forbidden slope. -/
theorem no_integer_root (m : Model n j) (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (y : ℤ) : m.form y 1 ≠ 0 := by
  intro hy
  have hb := root_size m hy
  have hJ : (j : ℤ) = m.G * (m.J : ℤ) := by exact_mod_cast m.col
  have hN : (n : ℤ) = m.G * (m.N : ℤ) := by exact_mod_cast m.row
  rcases root_divides m hy with ⟨a,ha⟩ | ⟨a,ha⟩
  · apply forbidden (r := 6*(m.G : ℤ)*y) hj hjn hg (.inl rfl : (6 : ℕ) = 6 ∨ 6 = 12)
    · linarith only [hb]
    · refine ⟨a, ?_⟩
      rw [hJ,hN]
      push_cast
      linear_combination (m.G : ℤ)*ha
  · apply forbidden (r := -6*(m.G : ℤ)*y) hj hjn hg (.inr rfl : (12 : ℕ) = 6 ∨ 12 = 12)
    · linarith only [hb]
    · refine ⟨a, ?_⟩
      rw [hJ,hN]
      push_cast
      linear_combination (m.G : ℤ)*ha

open Polynomial

/-- Monic coordinates for the form, with variable scaled by three. -/
noncomputable def Model.polynomial (m : Model n j) : ℚ[X] :=
  Polynomial.X^3 - (C (9 * (m.X : ℚ)) * Polynomial.X - C (9 * (m.q : ℚ)))

private theorem integral_root {x q : ℕ} {t : ℚ}
    (h : t^3 - (9 * (x : ℚ) * t - 9 * (q : ℚ)) = 0) :
    ∃ y : ℤ, 3*y^3-3*(x : ℤ)*y+q = 0 := by
  let f : ℤ[X] := X^3 - (C (9 * (x : ℤ)) * X - C (9 * (q : ℤ)))
  have hm : f.Monic := by
    apply monic_X_pow_sub
    compute_degree!
  have hr : aeval t f = 0 := by
    simp only [f, map_sub, map_pow, aeval_X, map_mul, aeval_C]
    push_cast
    exact h
  obtain ⟨z, hz, -⟩ := exists_integer_of_is_root_of_monic hm hr
  rw [hz] at h
  change (z : ℚ)^3 - (9 * (x : ℚ) * z - 9 * (q : ℚ)) = 0 at h
  have hz' : z^3 - (9 * (x : ℤ) * z - 9 * (q : ℤ)) = 0 := by exact_mod_cast h
  have hd : (3 : ℤ) ∣ z^3 := ⟨3*x*z-3*q, by linarith only [hz']⟩
  obtain ⟨y, hy⟩ := Int.prime_three.dvd_of_dvd_pow hd
  rw [hy] at hz'
  exact ⟨y, by linarith only [hz']⟩

theorem irreducible (m : Model n j) (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    Irreducible m.polynomial := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have h : m.polynomial.natDegree = 3 := by unfold Model.polynomial; compute_degree!
    rw [h]
    decide
  · intro t ht
    obtain ⟨y, hy⟩ := integral_root (x := m.X) (q := m.q) (t := t)
      (by simpa [Polynomial.IsRoot, Model.polynomial] using ht)
    exact no_integer_root m hj hjn hg y (by simpa [Model.form] using hy)


theorem nonzero (m : Model n j) (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (r w : ℤ) (hw : w ≠ 0) : m.form r w ≠ 0 := by
  intro hz
  unfold Model.form at hz
  have hw' : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  have h : 3*(r : ℚ)^3 - 3*m.X*r*(w : ℚ)^2 + m.q*(w : ℚ)^3 = 0 := by exact_mod_cast hz
  have ht : (3*(r : ℚ)/w)^3 - (9 * (m.X : ℚ) * (3*(r : ℚ)/w) - 9*(m.q : ℚ)) = 0 := by
    field_simp
    linarith only [h]
  obtain ⟨y,hy⟩ := integral_root ht
  exact no_integer_root m hj hjn hg y (by simpa [Model.form] using hy)

/-- Scale back from the reduced row to the original row. -/
private theorem value_bound (m : Model n j) (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (w z : ℤ) (hw : w ≠ 0) :
    let r := w*j-z*n
    (m.G : ℤ)*n^2 ≤ |3*r*(r^2 - (m.G : ℤ)^2*m.X*w^2) + (m.G : ℤ)^3*m.q*w^3| := by
  let x : ℤ := w*m.J - z*m.N
  have hne := nonzero m hj hjn hg x w hw
  have hh : (m.N : ℤ)^2 ≤ |m.form x w| :=
    Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr (lattice m w z))
  have hn : (n : ℤ) = m.G * (m.N : ℤ) := by exact_mod_cast m.row
  have hj' : (j : ℤ) = m.G * (m.J : ℤ) := by exact_mod_cast m.col
  have hs := mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℤ) ≤ (m.G : ℤ)^3)
  rw [← abs_of_nonneg (by positivity : (0 : ℤ) ≤ (m.G : ℤ)^3), ← abs_mul] at hs
  dsimp only
  rw [hn, hj']
  rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ (m.G : ℤ)^3)] at hs
  convert hs using 1
  · ring
  · congr 1; unfold Model.form x; ring

private theorem estimate {n G X q w r : ℤ} (hw : 0 < w)
    (hG : 0 ≤ G) (hx : 0 ≤ X) (hq : 0 ≤ q) (ht : G^2 * X < n) (hs : q * G < 3 * X)
    (hv : G*n^2 ≤ |3*r*(r^2 - G^2*X*w^2) + G^3*q*w^3|) :
    G*n^2 < 3 * |r| * max (|r|^2) (n*w^2) + 3*n*w^3 := by
  have hb : |r^2-G^2*X*w^2| ≤ max (|r|^2) (n*w^2) := by
    rw [sq_abs]
    apply abs_sub_le_iff.mpr
    constructor
    · exact (sub_le_self _ (by positivity)).trans (le_max_left _ _)
    · exact (sub_le_self _ (sq_nonneg _)).trans
        ((mul_le_mul_of_nonneg_right ht.le (sq_nonneg w)).trans (le_max_right _ _))
  have hsq : G^3*q < 3*n := by
    linarith only [mul_le_mul_of_nonneg_left hs.le (sq_nonneg G), ht]
  apply lt_of_le_of_lt (hv.trans (abs_add_le _ _))
  rw [abs_mul (3*r), abs_mul 3 r, abs_of_pos (by decide : (0 : ℤ) < 3),
    abs_of_nonneg (show 0 ≤ G^3*q*w^3 by positivity)]
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by positivity))
    (mul_lt_mul_of_pos_right hsq (by positivity))

end Form

/-- A rational separation estimate valid for every nonzero denominator,
without an upper cutoff on the denominator or the numerator. -/
theorem i3_all_slopes {n j w : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hw : 1 ≤ w) (z : ℕ) :
    let r := Nat.dist (w*j) (z*n)
    n.gcd j * n^2 < 3*r*max (r^2) (n*w^2) + 3*n*w^3 := by
  obtain ⟨m⟩ := Form.exists_model hj hjn hg
  have hv := Form.value_bound m hj hjn hg w z (by omega)
  have ht : (m.G : ℤ)^2*m.X < n := by exact_mod_cast m.top
  have hs : (m.q : ℤ)*m.G < 3*m.X := by exact_mod_cast m.small
  have h := Form.estimate (by omega : 0 < (w : ℤ))
    (by positivity) (by positivity) (by positivity) ht hs hv
  dsimp only
  rw [← m.gcd]
  zify
  rw [Form.dist_cast, Nat.cast_mul, Nat.cast_mul]
  exact h

/-- In a strip of width one around a rational line, a cubic counterexample
must have a denominator larger than the cube root of gcd(n,j)·n/6. -/
theorem i3_unit_strip {n j w z : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hw : 1 ≤ w) (hr : Nat.dist (w*j) (z*n) ≤ w) : n.gcd j * n < 6*w^3 := by
  have h := i3_all_slopes hj hjn hg hw z
  dsimp only at h
  have hv : (Nat.dist (w*j) (z*n))^2 ≤ n*w^2 :=
    (Nat.pow_le_pow_left hr 2).trans (Nat.le_mul_of_pos_left _ (by omega))
  rw [max_eq_right hv] at h
  apply Nat.lt_of_mul_lt_mul_right (a := n)
  linarith only [h, Nat.mul_le_mul_right (n*w^2) hr]

end Erdos699I3
