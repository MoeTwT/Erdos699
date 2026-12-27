module

public import Erdos699.EightSpacing

/-!
# A quadratic character at the repeated placement

For the placement (2,1,1,0), n-1 is 41 modulo 56. The character
(2/x)(x/7) has sign -1 there, but +1 at both 3 and 5.
A prime with negative sign and odd valuation in n-1 must therefore
occur, with its entire prime power, in one of the two lower indices.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight

set_option maxHeartbeats 6000000
set_option maxRecDepth 60000

/-- The negative sign of the quadratic character of discriminant -56. -/
def midNegative (m : ℕ) : Prop :=
  m % 56 ∈ [11,17,29,31,33,37,41,43,47,51,53,55]

instance (m : ℕ) : Decidable (midNegative m) := by
  unfold midNegative
  infer_instance

private def sign8 (r : ℕ) : ℤ :=
  if r = 1 ∨ r = 7 then 1 else if r = 3 ∨ r = 5 then -1 else 0

private def sign7 (r : ℕ) : ℤ :=
  if r = 1 ∨ r = 2 ∨ r = 4 then 1 else if r = 0 then 0 else -1

private def midSign (x : ℕ) : ℤ := sign8 (x % 8) * sign7 (x % 7)

private theorem mid_sign_mul (x y : ℕ) : midSign (x*y) = midSign x * midSign y := by
  have h8 : ∀ a b : Fin 8, sign8 (a.val * b.val % 8) = sign8 a.val * sign8 b.val := by
    decide +kernel
  have h7 : ∀ a b : Fin 7, sign7 (a.val * b.val % 7) = sign7 a.val * sign7 b.val := by
    decide +kernel
  have h8' : sign8 (x*y % 8) = sign8 (x % 8) * sign8 (y % 8) := by
    rw [Nat.mul_mod]
    exact h8 ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩
  have h7' : sign7 (x*y % 7) = sign7 (x % 7) * sign7 (y % 7) := by
    rw [Nat.mul_mod]
    exact h7 ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩
  unfold midSign
  rw [h8',h7']
  ac_rfl

private theorem mid_iff (x : ℕ) : midNegative x ↔ midSign x < 0 := by
  have h : ∀ a : Fin 56, midNegative a.val ↔ midSign a.val < 0 := by decide +kernel
  have ht := h ⟨x % 56,Nat.mod_lt _ (by decide)⟩
  change midNegative (x % 56) ↔ midSign (x % 56) < 0 at ht
  unfold midNegative midSign at ht ⊢
  rwa [Nat.mod_mod, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 56),
    Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 56)] at ht

private theorem mid_mul {x y : ℕ} (h : midNegative (x*y)) :
    midNegative x ∨ midNegative y := by
  rw [mid_iff, mid_sign_mul] at h
  rw [mid_iff, mid_iff]
  by_contra! hn
  exact h.not_ge (mul_nonneg hn.1 hn.2)

private theorem mid_not_square (x : ℕ) : ¬ midNegative (x^2) := by
  rw [mid_iff,sq,mid_sign_mul]
  exact not_lt.mpr (mul_self_nonneg _)

private theorem mid_pow {p e : ℕ} (h : midNegative (p^e)) : midNegative p ∧ Odd e := by
  have he : Odd e := by
    by_contra he
    obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp he
    rw [hk,← two_mul, mul_comm, pow_mul] at h
    exact mid_not_square _ h
  refine ⟨?_,he⟩
  obtain ⟨k,hk⟩ := he
  rw [hk,pow_succ, mul_comm 2 k,pow_mul] at h
  exact (mid_mul h).resolve_left (mid_not_square _)

theorem mid_cofactor {n b c m : ℕ} (h : n ≡ 7745626 [MOD 210^3])
    (he : n-1 = 3^b * 5^c * m) : midNegative m := by
  have hr : n % 56 = 42 := h.of_dvd (by decide : 56 ∣ 210^3)
  have hm : midNegative (n-1) := by
    unfold midNegative
    rw [show (n-1)%56 = 41 by omega]
    decide
  rw [he] at hm
  refine (mid_mul hm).resolve_left fun h35 => ?_
  rcases mid_mul h35 with h3|h5
  · exact (by decide : ¬midNegative 3) (mid_pow h3).1
  · exact (by decide : ¬midNegative 5) (mid_pow h5).1

theorem mid_prime {m : ℕ} (hm : midNegative m) :
    ∃ p : ℕ, p.Prime ∧ midNegative p ∧ Odd (m.factorization p) := by
  induction m using Nat.recOnPrimePow with
  | zero => exact absurd hm (by decide)
  | one => exact absurd hm (by decide)
  | prime_pow_mul a p e hp hpa _ ih =>
    have ha : a ≠ 0 := by rintro rfl; exact hpa (dvd_zero _)
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ha]
    rcases mid_mul hm with hpe|ha'
    · obtain ⟨hneg,hodd⟩ := mid_pow hpe
      refine ⟨p,hp,hneg,?_⟩
      rwa [add_apply,Nat.factorization_pow_self hp,Nat.factorization_eq_zero_of_not_dvd hpa,add_zero]
    · obtain ⟨q,hq,hneg,hodd⟩ := ih ha'
      have hqp : q ≠ p := by
        rintro rfl
        rw [Nat.factorization_eq_zero_of_not_dvd hpa] at hodd
        exact (by decide : ¬Odd (0 : ℕ)) hodd
      refine ⟨q,hq,hneg,?_⟩
      rwa [add_apply,hp.factorization_pow,Finsupp.single_eq_of_ne hqp,zero_add]

private theorem mid_eleven {p : ℕ} (hneg : midNegative p) : 11 ≤ p := by
  by_contra! h
  interval_cases p <;> exact absurd hneg (by decide)

theorem mid_large_prime {n : ℕ} (hn : 8 < n) (h2 : n % 8 = 2) (h3 : n % 27 = 1)
    (h5 : n % 125 = 1) (h7 : n % 343 = 0) : ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ n-1 := by
  have hr : residues n 3 = residues 7745626 3 := by
    change (⟨n%8,n%27,n%125,n%343⟩ : _) = residues 7745626 3
    rw [h2,h3,h5,h7]
    decide
  have hm := mid_cofactor (b:=0) (c:=0) (m:=n-1) (congruent_of_residues hr) (by simp)
  obtain ⟨p,hp,hneg,k,hk⟩ := mid_prime hm
  exact ⟨p,hp,(by decide : 8 ≤ 11).trans (mid_eleven hneg),
    (hp.dvd_iff_one_le_factorization (by omega : n-1 ≠ 0)).mpr (by omega)⟩

theorem mid_power_index {n j p e : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p.Prime) (hp11 : 11 ≤ p) (he : 0 < e) (hd : p^e ∣ n-1) :
    (p^e ∣ j ∧ ¬ p ∣ n-j) ∨ (p^e ∣ n-j ∧ ¬ p ∣ j) := by
  have hbig : 8 < p^e := lt_of_lt_of_le (by omega) (Nat.le_self_pow he.ne' p)
  have hr : n % p^e = 1 :=
    Eq.trans ((Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).mpr hd).symm
      (Nat.mod_eq_of_lt (by omega : 1 < p^e))
  have hc : p ∣ n.choose 8 := E699B3.dvd_choose_of_digit hp (by omega) he
    (by rw [hr,Nat.mod_eq_of_lt hbig]; decide)
  have hs : j % p^e ≤ 1 := by
    by_contra! h
    exact hbad ⟨p,hp,by omega,Nat.dvd_gcd hc
      (E699B3.dvd_choose_of_digit hp (by omega) he (by omega))⟩
  have hpp : p ∣ p^e := dvd_pow_self p he.ne'
  have hn : ¬p ∣ n := by
    intro hn
    have hu := Nat.dvd_sub hn (hpp.trans hd)
    rw [show n-(n-1) = 1 by omega] at hu
    exact hp.ne_one (Nat.eq_one_of_dvd_one hu)
  have hx (h : p ∣ j) (h' : p ∣ n-j) : False :=
    hn (by simpa only [Nat.add_sub_of_le (show j ≤ n by omega)] using Nat.dvd_add h h')
  rcases Nat.eq_or_lt_of_le hs with h|h
  · have hv : p^e ∣ n-j := (Nat.modEq_iff_dvd' (by omega : j ≤ n)).mp (h.trans hr.symm)
    exact Or.inr ⟨hv,fun hj' => hx hj' (hpp.trans hv)⟩
  · have hv : p^e ∣ j := Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h))
    exact Or.inl ⟨hv,hx (hpp.trans hv)⟩

theorem collision_middle_prime {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : hasCollision (residues n 3)) :
    ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ midNegative p ∧ Odd ((n-1).factorization p) ∧
      (p^((n-1).factorization p) ∣ j ∧ ¬p ∣ n-j ∨
       p^((n-1).factorization p) ∣ n-j ∧ ¬p ∣ j) := by
  have hm := mid_cofactor (b:=0) (c:=0) (m:=n-1) (repeated_congruence hij hj hbad hr) (by simp)
  obtain ⟨p,hp,hneg,hodd⟩ := mid_prime hm
  have h11 := mid_eleven hneg
  have he : 0 < (n-1).factorization p := by
    obtain ⟨k,hk⟩ := hodd
    omega
  exact ⟨p,hp,h11,hneg,hodd,mid_power_index hij hj hbad hp h11 he (Nat.ordProj_dvd _ _)⟩

theorem collision_middle_square {n j b c m : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hr : hasCollision (residues n 3)) (he : n-1 = 3^b * 5^c * m^2) :
    ∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra hbad
  exact mid_not_square m (mid_cofactor (repeated_congruence hij hj hbad hr) he)

end Erdos699.Peaks.Eight
