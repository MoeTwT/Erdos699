module

public import Erdos699.EightTwistDen
public import Erdos699.EightKrawtchoukDen

/-!
# Remainders at all powers of a prime dividing the eighth binomial coefficient

Write P for a power of the prime. No carry gives j % P ≤ n % P even
when P exceeds the power occurring in n.choose 8. The two quotients
then give a rational approximation to j/n. Its denominator can be
reduced before applying the two rational approximation bounds.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight

set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

private theorem quotient_error {n j P a b : ℕ} (hj : j ≤ n/2)
    (hP : 0 < P) (hle : P ≤ n) (hr : j % P ≤ n % P)
    (he : b * (j/P) = a * (n/P)) :
    2*a ≤ b ∧ Nat.dist (b*j) (a*n) ≤ (b-a)*(n%P) := by
  have ha : 2*(j/P) ≤ n/P := by
    apply (Nat.le_div_iff_mul_le hP).mpr
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self j P)).trans (by omega)
  have hab : 2*a ≤ b := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.div_pos hle hP)
    rw [Nat.mul_assoc, ← he, Nat.mul_left_comm]
    exact Nat.mul_le_mul_left b ha
  refine ⟨hab,?_⟩
  have expand (x w : ℕ) : w*x = w*(x%P) + P*(w*(x/P)) := by
    calc
      _ = w*(x%P + P*(x/P)) := congrArg (w * ·) (Nat.mod_add_div x P).symm
      _ = _ := by rw [Nat.mul_add, Nat.mul_left_comm w P]
  have hl := Nat.mul_le_mul_left b hr
  have hu := Nat.mul_le_mul_right (n%P) (show a ≤ b-a by omega)
  rw [expand j b, expand n a, he, Nat.dist_eq_max_sub_min, Nat.sub_mul]
  rw [Nat.sub_mul] at hu
  omega

/-- Both approximation bounds apply to any representative a/b of the
quotient ratio. In particular one can use its reduced denominator. -/
theorem quotient_strip {n j P a b : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hP : 0 < P) (hle : P ≤ n) (hr : j % P ≤ n % P)
    (hb : 0 < b) (he : b * (j/P) = a * (n/P)) :
    n^633980 < ((b-a)*(n%P))^1000000 ∨
      n^133980 < b^1000000 ∧
      n^690630 < (b^2 * max b ((b-a)*(n%P)))^1000000 := by
  obtain ⟨ha,hd⟩ := quotient_error hj hP hle hr he
  have hab : a ≤ b := by omega
  rcases lt_or_ge (n^633980) (((b-a)*(n%P))^1000000) with h|h
  · exact Or.inl h
  have hdis := (Nat.pow_le_pow_left hd 1000000).trans h
  refine Or.inr ⟨lt_of_not_ge fun hx => hbad (rational_strip_sharp hij hj hb hab hx hdis), ?_⟩
  apply lt_of_not_ge
  intro hx
  exact hbad (rational_strip_twist hij hj hb hab
    ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (max_le_max le_rfl hd)) _).trans hx) hdis)

/-- High digits of every relevant prime give a remainder bound. The
exponent e need not be bounded by the valuation of n.choose 8. -/
theorem high_digits {n j p e : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p.Prime) (hp8 : 8 ≤ p) (hd : p ∣ n.choose 8) (hle : p^e ≤ n) :
    let b := n / p^e
    let u := n % p^e
    n^633980 < (b*u)^1000000 ∨
      n^133980 < b^1000000 ∧ n^690630 < (b^3 * max 1 u)^1000000 := by
  let b := n / p^e
  let a := j / p^e
  let u := n % p^e
  have hr : j % p^e ≤ n % p^e := by
    by_contra! h
    have he : 0 < e := Nat.pos_of_ne_zero (by
      rintro rfl
      rw [pow_zero, Nat.mod_one, Nat.mod_one] at h
      exact (lt_irrefl _ h))
    exact hbad ⟨p,hp,hp8,Nat.dvd_gcd hd
      (E699B3.dvd_choose_of_digit hp (by omega : j ≤ n) he h)⟩
  have hp0 := pow_pos hp.pos e
  have hb : 0 < b := Nat.div_pos hle hp0
  have hu : (b-a)*u ≤ b*u := Nat.mul_le_mul_right _ (Nat.sub_le ..)
  rcases quotient_strip (a:=a) hij hj hbad hp0 hle hr hb (Nat.mul_comm b a) with h|⟨h₁,h₂⟩
  · exact Or.inl (h.trans_le (Nat.pow_le_pow_left hu _))
  refine Or.inr ⟨h₁,h₂.trans_le (Nat.pow_le_pow_left ?_ _)⟩
  change b^2 * max b ((b-a)*u) ≤ b^3 * max 1 u
  rw [pow_succ b 2, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (max_le (Nat.le_mul_of_pos_right _ (by omega : 0 < max 1 u))
    (hu.trans (Nat.mul_le_mul_left _ (le_max_right ..))))

/-- The two denominator ranges overlap. In the overlap both bounds
hold. The second threshold is half the difference of the two costs. -/
theorem high_digits_ranges {n j p e : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p.Prime) (hp8 : 8 ≤ p) (hd : p ∣ n.choose 8) (hle : p^e ≤ n) :
    let b := n / p^e
    let u := n % p^e
    (b^1000000 ≤ n^133980 → n^633980 < (b*u)^1000000) ∧
    (n^28325 ≤ b^1000000 → n^690630 < (b^3 * max 1 u)^1000000) := by
  let b := n / p^e
  let u := n % p^e
  have hn := (pow_pos hp.pos e).trans_le hle
  rcases high_digits hij hj hbad hp hp8 hd hle with h|⟨h₁,h₂⟩
  · refine ⟨fun _ => h, fun hB => ?_⟩
    calc
      n^690630 = (n^28325)^2 * n^633980 := by rw [← pow_mul, ← pow_add]
      _ < (b^1000000)^2 * (b*u)^1000000 :=
        (Nat.mul_lt_mul_of_pos_left h (pow_pos (pow_pos hn 28325) 2)).trans_le
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB _))
      _ = (b^3 * u)^1000000 := by
        rw [← pow_mul b, Nat.mul_comm 1000000 2, pow_mul, ← mul_pow, ← Nat.mul_assoc, ← pow_succ]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (le_max_right ..)) _
  exact ⟨fun h => (h₁.not_ge h).elim, fun _ => h₂⟩

private theorem scale_cancel {n P b u c k C : ℕ} (hP : 0 < P)
    (hbp : b*P ≤ n) (he : c+C = k*1000000)
    (h : n^c < (b^k*u)^1000000) :
    P^(k*1000000) < n^C * u^1000000 := by
  apply Nat.lt_of_mul_lt_mul_left (a:=n^c)
  calc
    _ < (b^k*u)^1000000 * P^(k*1000000) :=
      Nat.mul_lt_mul_of_pos_right h (pow_pos hP _)
    _ = ((b*P)^k*u)^1000000 := by
      rw [pow_mul, ← mul_pow, mul_pow b P, Nat.mul_right_comm]
    _ ≤ (n^k*u)^1000000 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbp _)) _
    _ = _ := by rw [mul_pow, ← pow_mul, ← he, pow_add, Nat.mul_assoc]

/-- A version using only the prime power and the remainder. -/
theorem high_digits_power {n j p e : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p.Prime) (hp8 : 8 ≤ p) (hd : p ∣ n.choose 8) (hle : p^e ≤ n) :
    let P := p^e
    let u := n % P
    P^1000000 < n^366020 * u^1000000 ∨
      P^1000000 < n^866020 ∧ P^3000000 < n^2309370 * (max 1 u)^1000000 := by
  have hP := pow_pos hp.pos e
  have hbp := Nat.div_mul_le_self n (p^e)
  rcases high_digits hij hj hbad hp hp8 hd hle with h|⟨h₁,h₂⟩
  · exact Or.inl (scale_cancel (k:=1) hP hbp (by decide : 633980+366020 = 1*1000000)
      (by rw [pow_one]; exact h))
  refine Or.inr ⟨?_,scale_cancel (k:=3) hP hbp (by decide : 690630+2309370 = 3*1000000) h₂⟩
  have h := scale_cancel (k:=1) (u:=1) hP hbp (by decide : 133980+866020 = 1*1000000)
    (by rw [pow_one, mul_one]; exact h₁)
  simpa only [one_pow, mul_one, one_mul] using h

end Erdos699.Peaks.Eight
