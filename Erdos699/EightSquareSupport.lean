module

public import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-!
# Removing a square from a product of three consecutive integers

Away from 2, 3 and 7, a prime in one of the squarefree cofactors has
odd valuation in the whole product. It must survive division by any
square. At the other primes the three cofactors cost at most 42 cubed.
-/

@[expose] public section
namespace Erdos699.CyclicEight.Squares
set_option maxHeartbeats 900000

private theorem isolated {p n u v w : ℕ} (hn : 2 < n) (hp : p.Prime) (hp42 : ¬p ∣ 42)
    (hu : Squarefree u) (hv : Squarefree v) (hw : Squarefree w)
    (hu' : u ∣ n) (hv' : v ∣ n-1) (hw' : w ∣ n-2) :
    u.factorization p + v.factorization p + w.factorization p ≤ 1 := by
  have h₀ := hu.natFactorization_le_one p
  have h₁ := hv.natFactorization_le_one p
  have h₂ := hw.natFactorization_le_one p
  by_cases h : p ∣ u
  · have hpu := h.trans hu'
    have hpv : ¬p ∣ v := by
      intro he
      apply hp.not_dvd_one
      rw [← show n-(n-1) = 1 by omega]
      exact Nat.dvd_sub hpu (he.trans hv')
    have hpw : ¬p ∣ w := by
      intro he
      apply hp42
      apply dvd_trans _ (by decide : 2 ∣ 42)
      rw [← show n-(n-2) = 2 by omega]
      exact Nat.dvd_sub hpu (he.trans hw')
    rw [Nat.factorization_eq_zero_of_not_dvd hpv, Nat.factorization_eq_zero_of_not_dvd hpw]
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd h]
  by_cases hvp : p ∣ v
  · have hpw : ¬p ∣ w := by
      intro he
      apply hp.not_dvd_one
      rw [← show n-1-(n-2) = 1 by omega]
      exact Nat.dvd_sub (hvp.trans hv') (he.trans hw')
    rw [Nat.factorization_eq_zero_of_not_dvd hpw]
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd hvp]
  omega

private theorem odd_support {n u v w a b d X T R : ℕ} (hn : 2 < n)
    (hu : Squarefree u) (hv : Squarefree v) (hw : Squarefree w)
    (hu' : u ∣ n) (hv' : v ∣ n-1) (hw' : w ∣ n-2)
    (hX : X ≠ 0) (hT : T ≠ 0) (hR : R ≠ 0)
    (he : (2^a*3^b*7^d) * X^2 * (u*v*w) = T^2 * R) :
    u*v*w ∣ 42^3 * R := by
  have huv := mul_ne_zero hu.ne_zero hv.ne_zero
  have hprod := mul_ne_zero huv hw.ne_zero
  apply (Nat.factorization_le_iff_dvd hprod (mul_ne_zero (by decide) hR)).mp
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul huv hw.ne_zero, Nat.factorization_mul hu.ne_zero hv.ne_zero,
      Nat.factorization_mul (by decide : (42:ℕ)^3 ≠ 0) hR, Nat.factorization_pow,
      add_apply, add_apply, add_apply, smul_apply,smul_eq_mul]
    by_cases hp42 : p ∣ 42
    · have h3 := hp.factorization_pos_of_dvd (by decide : (42:ℕ) ≠ 0) hp42
      have h₀ := hu.natFactorization_le_one p
      have h₁ := hv.natFactorization_le_one p
      have h₂ := hw.natFactorization_le_one p
      omega
    have hfree : ¬p ∣ 2^a*3^b*7^d := by
      intro h
      rcases hp.dvd_mul.mp h with h|h
      · rcases hp.dvd_mul.mp h with h|h
        · exact hp42 ((hp.dvd_of_dvd_pow h).trans (by decide : 2 ∣ 42))
        · exact hp42 ((hp.dvd_of_dvd_pow h).trans (by decide : 3 ∣ 42))
      · exact hp42 ((hp.dvd_of_dvd_pow h).trans (by decide : 7 ∣ 42))
    have hsmall := isolated hn hp hp42 hu hv hw hu' hv' hw'
    have ha : 2^a*3^b*7^d ≠ 0 := by positivity
    have he' := congrArg (fun m : ℕ => m.factorization p) he
    rw [Nat.factorization_mul (mul_ne_zero ha (pow_ne_zero 2 hX)) hprod,
      Nat.factorization_mul ha (pow_ne_zero 2 hX), Nat.factorization_mul huv hw.ne_zero,
      Nat.factorization_mul hu.ne_zero hv.ne_zero, Nat.factorization_mul (pow_ne_zero 2 hT) hR,
      Nat.factorization_pow X, Nat.factorization_pow T] at he'
    simp only [add_apply, smul_apply, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hfree] at he'
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

private theorem extract {q n : ℕ} (h : q ∣ n) (hn : 0 < n) :
    ∃ X x : ℕ, X ≠ 0 ∧ Squarefree x ∧ q * X^2 * x = n := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨x,X,_,hX,he,hx⟩ := Nat.sq_mul_squarefree_of_pos
    (Nat.pos_of_mul_pos_left (show 0 < q*m by omega))
  exact ⟨X,x,hX.ne',hx,by rw [mul_assoc,he,hm]⟩

theorem support {n a b d T R : ℕ} (hn : 2 < n)
    (ha : 2^a ∣ n-2) (hb : 3^b ∣ n) (hd : 7^d ∣ n-1)
    (he : n*(n-1)*(n-2) = T^2 * R) :
    ∃ U V W u v w : ℕ, 3^b * U^2 * u = n ∧ 7^d * V^2 * v = n-1 ∧
      2^a * W^2 * w = n-2 ∧ Squarefree u ∧ Squarefree v ∧ Squarefree w ∧
      u*v*w ∣ 42^3 * R := by
  obtain ⟨U,u,hU,hu,eu⟩ := extract hb (by omega)
  obtain ⟨V,v,hV,hv,ev⟩ := extract hd (by omega)
  obtain ⟨W,w,hW,hw,ew⟩ := extract ha (by omega)
  have hpos : T^2 * R ≠ 0 := by
    rw [← he]
    exact mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)
  refine ⟨U,V,W,u,v,w,eu,ev,ew,hu,hv,hw,odd_support (a:=a) (b:=b) (d:=d)
    (T:=T) (X:=U*V*W) hn hu hv hw (dvd_of_mul_left_eq _ eu) (dvd_of_mul_left_eq _ ev)
    (dvd_of_mul_left_eq _ ew) (mul_ne_zero (mul_ne_zero hU hV) hW)
    (by rintro rfl; simp at hpos) (right_ne_zero_of_mul hpos) ?_⟩
  calc
    _ = (3^b * U^2 * u) * (7^d * V^2 * v) * (2^a * W^2 * w) := by ring
    _ = _ := by rw [eu,ev,ew,he]

end Erdos699.CyclicEight.Squares
