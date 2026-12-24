module

public import Erdos699.CubicShifted

/-!
# Excluding the entire rational-cube branch of the shifted equation

If V/Y were (a/b)³ in lowest terms, write (V,Y) = t(a³,b³).
Then the large dyadic divisor of n must divide 2t(aB+b), since
the second factor of (aB)³+b³ is odd. This is impossible by size.
-/

@[expose] public section
namespace Erdos699I3.Shifted

variable {n j B L K Y V : ℕ}

theorem Data.y_bound (d : Data n j B L K Y V) : 2*Y<3*L*B := by
  rw [d.sum]
  linarith only [d.small]

theorem Data.coarse (d : Data n j B L K Y V) :
    Y < 5*B ∧ V*B^2 < n ∧ B^2 < n := by
  have h := d.y_bound
  have h' := d.size
  rw [mul_assoc] at h'
  have hp := Nat.le_mul_of_pos_left (B^2) d.vpos
  rcases d.lval with e|e <;> rw [e] at h h' <;> omega

private theorem odd_factor {x b : ℕ} (ho : Odd x ∨ Odd b) :
    ∃ u : ℕ, Odd u ∧ x^3+b^3=(x+b)*u := by
  have he : x*b ≤ x^2+b^2 := by nlinarith only [sq_nonneg ((x:ℤ)-b),Nat.zero_le (x*b)]
  refine ⟨x^2+b^2-x*b,?_,?_⟩
  · rw [Nat.odd_iff]
    have hsum := Nat.sub_add_cancel he
    have hh := congrArg (fun z : ℕ => z%2) hsum
    have hsq (a : ℕ) : a^2%2=a%2 := by
      rw [sq,Nat.mul_mod]
      rcases (show a%2=0 ∨ a%2=1 by omega) with h|h <;> rw [h]
    rw [Nat.add_mod, Nat.mul_mod x b, Nat.add_mod (x^2),hsq x,hsq b] at hh
    rcases ho with h|h <;> rw [Nat.odd_iff] at h <;>
      rcases (show x%2=0 ∨ x%2=1 by omega) with hx|hx <;>
      rcases (show b%2=0 ∨ b%2=1 by omega) with hb|hb <;>
      simp only [hx,hb] at hh <;> omega
  · zify [he]
    ring

private theorem tiny {t a b : ℕ} (d : Data n j B L K Y V)
    (ha : 0 < a) (hb : 0 < b) (hv : V=t*a^3) (hy : Y=t*b^3) :
    (2*t*(a*B+b))^3 < 100000*n^2 := by
  obtain ⟨hY,hV,_⟩ := d.coarse
  have hv0 := d.vpos
  have ht : 0 < t := Nat.pos_of_mul_pos_right (hv ▸ hv0)
  have h1 : t*B^2 < n := by
    have hx : t ≤ V := by rw [hv]; exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (Nat.mul_le_mul_right _ hx).trans_lt hV
  have h2 : t < 5*B := by
    rw [hy] at hY
    exact (Nat.le_mul_of_pos_right _ (pow_pos hb 3)).trans_lt hY
  have h3 : t^2*B < 5*n := by
    linarith only [Nat.mul_le_mul_right (t*B) h2.le,h1]
  have h4 : (t*a*B)^3 < 5*n^2 := by
    rw [hv] at hV
    linarith only [Nat.mul_lt_mul_of_lt_of_le h3 hV.le (show 0 < n by omega)]
  have hb' : b < 5*B := by
    have h0 : b ≤ b^3 := by simpa using Nat.pow_le_pow_right hb (show 1 ≤ 3 by decide)
    rw [hy] at hY
    exact h0.trans_lt ((Nat.le_mul_of_pos_left _ ht).trans_lt hY)
  have h5 : 2*t*(a*B+b) ≤ 12*(t*a*B) := by
    have h : a*B+b ≤ 6*(a*B) := by have := Nat.le_mul_of_pos_left B ha; omega
    linarith only [Nat.mul_le_mul_left (2*t) h]
  linarith only [Nat.pow_le_pow_left h5 3,h4,Nat.zero_le (n^2)]

theorem Data.not_cube_reduced (d : Data n j B L K Y V) {h : ℕ}
    (hd : 2^h ∣ n) (hh : 100000*n^2 < (2^h)^3)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) :
    V*b^3 ≠ Y*a^3 := by
  intro he
  have hdv : a^3 ∣ V := (hcop.pow 3 3).dvd_of_dvd_mul_right
    (by rw [he]; exact dvd_mul_left _ _)
  obtain ⟨t,ht⟩ := hdv
  have hv : V=t*a^3 := ht.trans (mul_comm _ _)
  have hy : Y=t*b^3 := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos ha 3)
    rw [← he,hv]
    ring
  have ho : Odd (a*B) ∨ Odd b := by
    by_cases h2 : 2 ∣ b
    · have hh := Nat.Coprime.of_dvd_right h2 hcop
      exact Or.inl (Nat.odd_mul.mpr ⟨Nat.coprime_two_right.mp hh,d.bodd⟩)
    · exact Or.inr (Nat.odd_iff.mpr (by omega))
  obtain ⟨u,hu,heq⟩ := odd_factor ho
  have hrow : n*K=2*t*(a*B+b)*u := by
    rw [d.row,hv,hy, mul_assoc (2*t), ← heq]
    ring
  have hle : 2^h ∣ 2*t*(a*B+b) := by
    apply ((Nat.coprime_two_left.mpr hu).pow_left _).dvd_of_dvd_mul_right
    rw [← hrow]
    exact hd.mul_right _
  have hp : 0 < 2*t*(a*B+b) := by
    have ht0 := Nat.pos_of_mul_pos_right (show 0 < t*a^3 by rw [← hv]; exact d.vpos)
    positivity
  exact (tiny d ha hb hv hy).not_ge (hh.le.trans (Nat.pow_le_pow_left (Nat.le_of_dvd hp hle) 3))

theorem Data.not_cube (d : Data n j B L K Y V) {h : ℕ}
    (hd : 2^h ∣ n) (hh : 100000*n^2 < (2^h)^3) :
    ∀ a b : ℕ, 0 < a → 0 < b → V*b^3 ≠ Y*a^3 := by
  intro a b ha hb he
  have hp := Nat.gcd_pos_of_pos_left b ha
  have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  apply d.not_cube_reduced hd hh (Nat.pos_of_mul_pos_right (h1.symm ▸ ha : 0 < a/a.gcd b * a.gcd b))
    (Nat.pos_of_mul_pos_right (h2.symm ▸ hb : 0 < b/a.gcd b * a.gcd b)) (Nat.coprime_div_gcd_div_gcd hp)
  apply Nat.eq_of_mul_eq_mul_right (pow_pos hp 3)
  rw [mul_assoc,mul_assoc,← mul_pow,← mul_pow,h1,h2]
  exact he

end Erdos699I3.Shifted
