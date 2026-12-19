module

public import Erdos699.CubicEvenHeight

/-!
# The leading term at a general rational slope

When the residual has size much smaller than the four-fifths power of
the row, a single term dominates the 31-term polynomial. Its coefficient
can vanish only at 0, 1/4, 1/3 or 1/2.
-/

@[expose] public section
namespace Erdos699I3.EvenSlope

namespace Leading

private def lead : Term :=
  ⟨3, 0, 1, [248832, -366336, 134400, -17664, 768, 0]⟩

private def rest : List Term := terms.take 29 ++ terms.drop 30

private lemma split (m b x z : ℤ) :
    eval terms m b x z = lead.eval m b x z + eval rest m b x z := by
  have h : terms = terms.take 29 ++ lead :: terms.drop 30 := by rfl
  conv_lhs => rw [h]
  simp only [rest, eval, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  ring

private def Small (l k : ℕ) : Prop :=
  (l = 0 ∧ k ≤ 9) ∨ (l = 6 ∧ k = 5) ∨ (l = 11 ∧ k = 1) ∨
    (1 ≤ l ∧ l ≤ 12 ∧ 4*l + 5*k ≤ 48)

private lemma small_rest : ∀ t ∈ rest, Good t ∧ Small (2*t.j+t.e) (t.i+(6-t.j)) := by
  unfold Good Small
  decide +kernel

private lemma total_rest : total rest ≤ 2 ^ 22 := by decide +kernel

private lemma small_monomial {m n X : ℤ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hX : 2^32*m^7 ≤ X) (hr : 2^32*m*X^5 ≤ n^4) (hc : 2^160*m^30 ≤ n)
    {l k : ℕ} (hs : Small l k) :
    2^32 * (m^(12-l) * X^l * n^k) ≤ m^5 * X * n^9 := by
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := by omega
  have hx0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hh : X^5 ≤ n^4 := (le_mul_of_one_le_left (by positivity : 0 ≤ X^5)
    (show 1 ≤ 2^32*m by omega)).trans hr
  rcases hs with ⟨rfl, hk⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hl, _, hk⟩
  · calc
      _ = m^5 * (2^32*m^7) * n^k := by norm_num; ring
      _ ≤ _ := by gcongr
  · calc
      _ = (2^32*m*X^5) * (m^5*X*n^5) := by norm_num; ring
      _ ≤ n^4 * (m^5*X*n^5) := by gcongr
      _ = _ := by ring
  · calc
      _ = (2^32*m*X^5) * X^5 * X * n := by norm_num; ring
      _ ≤ n^4 * n^4 * X * n := by gcongr
      _ = 1^5 * X * n^9 := by ring
      _ ≤ _ := by gcongr
  · have hpow : 4*(l-1) + 5*k ≤ 44 := by omega
    have hx : X^l = X * X^(l-1) := by
      rw [← pow_succ', Nat.sub_add_cancel hl]
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
    calc
      _ ≤ (2^32 * (m^11 * X^l * n^k))^5 := by gcongr; omega
      _ = 2^160*m^55*X^5*(X^5)^(l-1)*n^(5*k) := by rw [hx]; ring
      _ ≤ 2^160*m^55*X^5*(n^4)^(l-1)*n^(5*k) := by gcongr
      _ = 2^160*m^55*X^5*n^(4*(l-1)+5*k) := by ring
      _ ≤ 2^160*m^55*X^5*n^44 := by gcongr
      _ = (2^160*m^30) * (m^25 * X^5 * n^44) := by ring
      _ ≤ n * (m^25 * X^5 * n^44) := by gcongr
      _ = _ := by ring

private lemma small_sum {ts : List Term} {m n X b x z : ℤ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hX : 2^32*m^7 ≤ X) (hr : 2^32*m*X^5 ≤ n^4) (hc : 2^160*m^30 ≤ n)
    (hb : |b| ≤ m) (hmX : m ≤ X) (hx : |x| ≤ X) (hz : 0 ≤ z) (hzn : 1+z ≤ n)
    (ht : ∀ t ∈ ts, Good t ∧ Small (2*t.j+t.e) (t.i+(6-t.j))) :
    2^32 * |eval ts m b x z| ≤ total ts * (m^5 * X * n^9) := by
  induction ts with
  | nil => simp [eval, total]
  | cons t ts ih =>
    have ha := ht t (by simp)
    have hi := ih (fun t h => ht t (by simp [h]))
    have hnrm : 0 ≤ normCoeffs t.coeffs := by
      generalize t.coeffs = cs
      induction cs with
      | nil => exact le_rfl
      | cons a cs ih => exact add_nonneg (abs_nonneg a) ih
    have he := term_bound ha.1 hb hmX hx hz hzn
    have hw := mul_le_mul_of_nonneg_left (small_monomial hm hn hX hr hc ha.2) hnrm
    rw [show eval (t :: ts) m b x z = t.eval m b x z + eval ts m b x z by simp [eval], total]
    unfold monomial at he
    linarith only [he, hw, hi, abs_add_le (t.eval m b x z) (eval ts m b x z)]

private def coeff (m b : ℤ) : ℤ :=
  768*b^3*(b-m)*(b+m)*(2*b-m)*(2*b+m)*(3*b-m)^2*(3*b+m)^2

private lemma coeff_large {m b : ℤ} (hb : 1 ≤ b) (hb' : b < m)
    (h2 : 2*b ≠ m) (h3 : 3*b ≠ m) : m^5 ≤ |coeff m b| := by
  have hm : 0 < m := by omega
  have hv : 1 ≤ |3*b-m| := by
    have := abs_pos.mpr (show 3*b-m ≠ 0 by omega)
    omega
  have hu : 1 ≤ |2*b-m| := by
    have := abs_pos.mpr (show 2*b-m ≠ 0 by omega)
    omega
  have ht : 1 ≤ |b-m| := by
    have := abs_pos.mpr (show b-m ≠ 0 by omega)
    omega
  have hd : m ≤ 2*|b-m| * |3*b-m| := by
    have ht' := neg_le_abs (b-m)
    have hv' := le_abs_self (3*b-m)
    by_cases h : m ≤ 2*|b-m|
    · exact h.trans (le_mul_of_one_le_right (by positivity) hv)
    · have hw := le_mul_of_one_le_left (abs_nonneg (3*b-m)) ht
      linarith only [hw, show m ≤ 2*|3*b-m| by omega]
  have h1 : (1:ℤ) ≤ 384 := by decide
  unfold coeff
  simp only [abs_mul, abs_pow, abs_of_pos (by omega : (0:ℤ) < b),
    abs_of_pos (by omega : 0 < b+m), abs_of_pos (by omega : 0 < 2*b+m),
    abs_of_pos (by omega : 0 < 3*b+m), abs_of_pos (by decide : (0:ℤ) < 768)]
  calc
    _ = 1 * 1^3 * 1 * 1 * m * m * m * m^2 := by ring
    _ ≤ 384 * b^3 * |2*b-m| * |3*b-m| * (2*|b-m| * |3*b-m|) *
        (b+m) * (2*b+m) * (3*b+m)^2 := by gcongr <;> omega
    _ = _ := by ring

private lemma lead_large {m n b x z : ℤ} (hb : 1 ≤ b) (hb' : b < m)
    (h2 : 2*b ≠ m) (h3 : 3*b ≠ m) (hz : z = n-2) (hn : 4 ≤ n) :
    m^5 * |x| * n^9 ≤ 2^9 * |lead.eval m b x z| := by
  have hm : 0 < m := by omega
  have hz0 : 0 ≤ z := by omega
  have hz1 : 0 ≤ 1+z := by omega
  have h := coeff_large hb hb' h2 h3
  have he : lead.eval m b x z = coeff m b * x * z^3 * (1+z)^6 := by
    norm_num [lead, Term.eval, Term.base, hom, coeff]
    ring
  rw [he]
  simp only [abs_mul, abs_pow, abs_of_nonneg hz0, abs_of_nonneg hz1]
  calc
    _ = m^5 * |x| * n^3 * n^6 := by ring
    _ ≤ |coeff m b| * |x| * (2*z)^3 * (2*(1+z))^6 := by gcongr <;> omega
    _ = _ := by ring

/-- A coefficient gap prevents cancellation at all nonexceptional slopes. -/
theorem nonzero {m n b x z : ℤ} (hb : 1 ≤ b) (hb' : b < m)
    (h2 : 2*b ≠ m) (h3 : 3*b ≠ m) (hz : z = n-2)
    (hn : 4 ≤ n) (hmX : m ≤ |x|) (hX : 2^32*m^7 ≤ |x|)
    (hr : 2^32*m*|x|^5 ≤ n^4) (hc : 2^160*m^30 ≤ n) :
    eval terms m b x z ≠ 0 := by
  intro he
  have hm : 0 < m := by omega
  have hx : 0 < |x| := by omega
  have hp : 0 < m^5 * |x| * n^9 := by
    have hn' : 0 < n := by omega
    positivity
  have hsum := small_sum (by omega : 1 ≤ m) (by omega : 1 ≤ n) hX hr hc
    (by rw [abs_le]; omega : |b| ≤ m) hmX (le_refl |x|) (by omega : 0 ≤ z) (by omega) small_rest
  have hlead := lead_large (x := x) hb hb' h2 h3 hz hn
  rw [split] at he
  rw [show lead.eval m b x z = -eval rest m b x z by omega, abs_neg] at hlead
  linarith only [hp, hsum, hlead, mul_le_mul_of_nonneg_right total_rest hp.le]

end Leading
end Erdos699I3.EvenSlope
