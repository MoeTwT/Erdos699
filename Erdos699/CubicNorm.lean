module

public import Erdos699.CubicCover

/-!
# A primitive cubic norm equation, by an elementary lattice argument

If X is odd, A is nonzero, gcd(X,A)=1 and X³=eA²+3B² for e=1 or e=2, the square of
the full 2-part of A is at most X. We also give a version for X³=3eA²+B²
with X congruent to 1 modulo 3. No factorization theorem for a
quadratic order is needed. We get a short vector by pigeonhole, then
cube a congruence to recover the exact direction of the original point.
-/

@[expose] public section
namespace Erdos699I3.Norm
open Finset

private theorem rectangle (X : ℕ) :
    X < ((2*X).sqrt+1) * ((X/2).sqrt+1) := by
  have h := Nat.lt_succ_sqrt (2*X)
  have k := Nat.lt_succ_sqrt (X/2)
  have ht : X < 2*((X/2).sqrt.succ*(X/2).sqrt.succ) := by omega
  have hh := Nat.mul_lt_mul_of_lt_of_lt h ht
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  simp only [Nat.succ_eq_add_one] at hh
  nlinarith only [hh]

private theorem box_bound {x y U : ℕ} (hx : x < U.sqrt+1) (hy : y < U.sqrt+1) :
    ((x:ℤ)-y)^2 ≤ U := by
  have h := Nat.sqrt_le U
  zify at h
  have he : ((x:ℤ)-y)^2 ≤ (U.sqrt:ℤ)^2 := by
    apply sq_le_sq'
    · omega
    · omega
  nlinarith only [he,h]

private theorem short_box {X U V : ℕ} (hx : 0 < X) (A B : ℤ)
    (hc' : X < (U.sqrt+1)*(V.sqrt+1)) :
    ∃ u v : ℤ, 0 < u^2 + 3*v^2 ∧ u^2 ≤ U ∧ v^2 ≤ V ∧ (X:ℤ) ∣ B*u-A*v := by
  let box := range (U.sqrt+1) ×ˢ range (V.sqrt+1)
  let f (p : ℕ × ℕ) : ℕ := ((B*p.1-A*p.2) % (X:ℤ)).toNat
  have hc : (range X).card < box.card := by
    simpa only [box, card_product, card_range] using hc'
  have hi : (0:ℤ) < X := by omega
  have hm (z : ℤ) : 0 ≤ z % (X:ℤ) ∧ z % (X:ℤ) < X :=
    ⟨Int.emod_nonneg _ hi.ne', Int.emod_lt_of_pos _ hi⟩
  have hmap : Set.MapsTo f (box : Set (ℕ × ℕ)) (range X : Set ℕ) := by
    intro p _
    have := hm (B*p.1-A*p.2)
    simp only [f, mem_coe, mem_range]
    omega
  obtain ⟨⟨a,b⟩,ha,⟨c,d⟩,hc',hne,he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hc hmap
  simp only [box, mem_product, mem_range] at ha hc'
  have hu := box_bound ha.1 hc'.1
  have hv := box_bound ha.2 hc'.2
  refine ⟨(a:ℤ)-c, (b:ℤ)-d, ?_, hu, hv, ?_⟩
  · have hp : ((a:ℤ)-c)^2 ≠ 0 ∨ ((b:ℤ)-d)^2 ≠ 0 := by
      simp only [ne_eq, sq_eq_zero_iff, sub_eq_zero, Nat.cast_inj]
      exact not_and_or.mp (fun h => hne (Prod.ext h.1 h.2))
    have := sq_nonneg ((a:ℤ)-c)
    have := sq_nonneg ((b:ℤ)-d)
    omega
  · simp only [f] at he
    have h1 := hm (B*a-A*b)
    have h2 := hm (B*c-A*d)
    have eq : (B*c-A*d) ≡ (B*a-A*b) [ZMOD (X:ℤ)] := by
      show (B*c-A*d) % (X:ℤ) = (B*a-A*b) % (X:ℤ)
      omega
    rw [show B*((a:ℤ)-c)-A*((b:ℤ)-d) = (B*a-A*b)-(B*c-A*d) by ring]
    exact eq.dvd

private theorem no_twice {u v X : ℤ} (hx : ¬ 2 ∣ X) : u^2 + 3*v^2 ≠ 2*X := by
  have h (z : ℤ) : z^2 % 4 = 0 ∨ z^2 % 4 = 1 := by
    rcases Int.even_or_odd z with ⟨a,ha⟩|⟨a,ha⟩
    · left
      rw [ha, show (a+a)^2 = 4*a^2 by ring]
      omega
    · right
      rw [ha, show (2*a+1)^2 = 4*(a^2+a)+1 by ring]
      omega
  have := h u
  have := h v
  omega

private theorem represent {X : ℕ} {A B : ℤ} (hx : 0 < X) (ho : ¬ 2 ∣ (X:ℤ))
    (hc : IsCoprime (X:ℤ) A) (ht : IsCoprime (X:ℤ) 3)
    (he : (X:ℤ)^3 = A^2 + 3*B^2) :
    ∃ u v : ℤ, u^2 + 3*v^2 = X ∧ (X:ℤ) ∣ B*u-A*v := by
  obtain ⟨u,v,hp,hu',hv',hd⟩ := short_box hx A B (rectangle X)
  push_cast at hu'
  have hu : u^2 + 3*v^2 < 4*(X:ℤ) := by omega
  have h0 : (0:ℤ) < X := by omega
  have hn : (X:ℤ) ∣ u^2 + 3*v^2 := by
    apply (hc.pow_right (n := 2)).dvd_of_dvd_mul_left
    rw [show A^2*(u^2+3*v^2) = (X:ℤ)^3*u^2 - 3*(B*u-A*v)*(B*u+A*v) by
      rw [he]; ring]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0)) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
  obtain ⟨k,hk⟩ := hn
  have hl : 0 < k := pos_of_mul_pos_right (by omega : 0 < (X:ℤ)*k) h0.le
  have hhi : k < 4 := lt_of_mul_lt_mul_left (by rw [← hk, mul_comm (X:ℤ) 4]; exact hu) h0.le
  interval_cases k
  · exact ⟨u,v,by simpa using hk,hd⟩
  · exact (no_twice ho (hk.trans (mul_comm _ _))).elim
  · have hcub : 3 ∣ u^2 := by omega
    have hd3 : (3:ℤ) ∣ u := Int.prime_three.dvd_of_dvd_pow hcub
    obtain ⟨w,hw⟩ := hd3
    subst u
    refine ⟨v,-w,by nlinarith only [hk],?_⟩
    apply ht.dvd_of_dvd_mul_left
    apply hc.dvd_of_dvd_mul_left
    rw [show A*(3*(B*v-A*(-w))) = (X:ℤ)^3*(3*w)-3*B*(B*(3*w)-A*v) by
      rw [he]; ring]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0)) _)
      (dvd_mul_of_dvd_right hd _)

private theorem square_three (a : ℤ) : a^2 % 3 = 0 ∨ a^2 % 3 = 1 := by
  have he : a^2 % 3 = (a%3)*(a%3)%3 := by rw [sq, ← Int.mul_emod]
  have h : a%3 = 0 ∨ a%3 = 1 ∨ a%3 = 2 := by omega
  rcases h with h|h|h <;> rw [he,h] <;> decide

private theorem mod_three {X A B : ℤ} (ht : ¬ 3 ∣ X)
    (he : X^3 = 2*A^2 + 3*B^2) : X%3 = 2 := by
  have h : X^3 % 3 = X % 3 := by
    have hmod : X%3 ≡ X [ZMOD 3] := Int.emod_emod _ _
    rw [show X^3 % 3 = (X%3)^3 % 3 from (hmod.pow 3).symm]
    rcases (show X%3 = 1 ∨ X%3 = 2 by omega) with h|h <;> rw [h] <;> decide
  have := square_three A
  omega

private theorem represent_two {X : ℕ} {A B : ℤ} (hx : 0 < X) (ho : ¬ 2 ∣ (X:ℤ))
    (hc : IsCoprime (X:ℤ) A) (ht : ¬ 3 ∣ (X:ℤ))
    (he : (X:ℤ)^3 = 2*A^2 + 3*B^2) :
    ∃ u v : ℤ, 2*u^2 + 3*v^2 = X ∧ (X:ℤ) ∣ B*u-A*v := by
  have hm := mod_three ht he
  obtain ⟨u,v,hp,hu,hv,hd⟩ := short_box hx A B (Nat.lt_succ_sqrt X)
  have h0 : (0:ℤ) < X := by omega
  have hn : (X:ℤ) ∣ 2*u^2 + 3*v^2 := by
    apply (hc.pow_right (n := 2)).dvd_of_dvd_mul_left
    rw [show A^2*(2*u^2+3*v^2) = (X:ℤ)^3*u^2 - 3*(B*u-A*v)*(B*u+A*v) by
      rw [he]; ring]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0)) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
  obtain ⟨k,hk⟩ := hn
  have hs := sq_nonneg u
  have hl : 0 < k := pos_of_mul_pos_right (by omega : 0 < (X:ℤ)*k) h0.le
  have hhi : k ≤ 5 := le_of_mul_le_mul_left (by rw [← hk]; omega) h0
  have hsq := square_three u
  have hposs : k = 1 ∨ k = 3 ∨ k = 4 := by interval_cases k <;> omega
  rcases hposs with rfl|rfl|rfl
  · exact ⟨u,v,by simpa using hk,hd⟩
  · have h3 : (3:ℤ) ∣ u := Int.prime_three.dvd_of_dvd_pow (show 3 ∣ u^2 by omega)
    obtain ⟨w,hw⟩ := h3
    rw [hw] at hk
    have h' : (X:ℤ) = 6*w^2+v^2 := by nlinarith only [hk]
    have := square_three v
    omega
  · obtain ⟨b,hb⟩ := Int.prime_two.dvd_of_dvd_pow (show (2:ℤ) ∣ v^2 by omega)
    subst v
    rw [mul_pow 2 b] at hk
    obtain ⟨a,ha⟩ := Int.prime_two.dvd_of_dvd_pow (show (2:ℤ) ∣ u^2 by omega)
    subst u
    refine ⟨a,b,by nlinarith only [hk],?_⟩
    have ht' : IsCoprime (X:ℤ) 2 := by
      rw [Int.isCoprime_iff_nat_coprime]
      change X.Coprime 2
      exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
    apply ht'.dvd_of_dvd_mul_left
    rwa [show 2*(B*a-A*b) = B*(2*a)-A*(2*b) by ring]

private theorem direction {X A B U V e f : ℤ} (hx : 0 < X) (he' : 2 ≤ f*e)
    (he : X^3 = e*A^2 + f*B^2) (hn : e*U^2 + f*V^2 = X^3)
    (hd : X^3 ∣ B*U - A*V) : U^2 = A^2 := by
  have hm : (e*A*U+f*B*V)^2 + f*e*(B*U-A*V)^2 = (X^3)^2 := by
    calc
      _ = (e*A^2+f*B^2) * (e*U^2+f*V^2) := by ring
      _ = _ := by rw [← he, hn, sq (X^3)]
  have hz : B*U-A*V = 0 := by
    obtain ⟨z,hz⟩ := hd
    rw [hz, mul_pow] at hm
    by_contra h
    have hh : 2 ≤ f*e*z^2 := by
      have hne : z ≠ 0 := by intro h0; simp [hz,h0] at h
      have hz2 : 1 ≤ z^2 := by have := sq_pos_of_ne_zero hne; omega
      exact le_trans (show (2:ℤ) ≤ 2*1 by decide) (mul_le_mul he' hz2 (by decide) (by omega))
    have hi := mul_le_mul_of_nonneg_left hh (sq_nonneg (X^3))
    have hp : 0 < (X^3)^2 := by positivity
    nlinarith only [hp,hm,hi,sq_nonneg (e*A*U+f*B*V)]
  have hi := congrArg (· ^ 2) (sub_eq_zero.mp hz)
  apply mul_left_cancel₀ (pow_ne_zero 3 hx.ne')
  calc
    _ = (e*A^2+f*B^2) * U^2 := by rw [he]
    _ = (e*U^2+f*V^2) * A^2 := by nlinarith only [congrArg (f * ·) hi]
    _ = _ := by rw [hn]

private theorem cube {X A B u v e f : ℤ} (hx : 0 < X) (he' : 2 ≤ f*e) (hc : IsCoprime X A)
    (he : X^3 = e*A^2 + f*B^2) (hu : e*u^2 + f*v^2 = X) (hd : X ∣ B*u-A*v) :
    (u*(e*u^2-3*f*v^2))^2 = A^2 := by
  let U := u*(e*u^2-3*f*v^2)
  let V := 3*e*u^2*v-f*v^3
  have hn : e*U^2 + f*V^2 = X^3 := by rw [← hu]; unfold U V; ring
  apply direction hx he' he hn
  apply (hc.pow_left (m := 3) |>.pow_right (n := 2)).dvd_of_dvd_mul_left
  rw [show A^2*(B*U-A*V) = X^3*(B*u^3-3*A*u^2*v)-f*(B*u-A*v)^3 by
    rw [he]; unfold U V; ring]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 3) _)


private theorem dyadic_aux {X A k : ℕ} {B e f u v : ℤ} (ha : 0 < A)
    (hx : 0 < X) (hu : ¬ 2 ∣ (X:ℤ)) (hi : IsCoprime (X:ℤ) (A:ℤ))
    (he : (X:ℤ)^3 = e*A^2 + f*B^2) (hd : 2^k ∣ A) (hep : 0 < e) (hfp : 0 < f)
    (hef : 2 ≤ f*e) (hn : e*u^2 + f*v^2 = X) (hd' : (X:ℤ) ∣ B*u-A*v) :
    (2^k)^2 ≤ X := by
  have hh := cube (by omega) hef hi he hn hd'
  have hnz : u ≠ 0 := by
    intro h
    have hA : (0:ℤ) < (A:ℤ)^2 := by positivity
    rw [h,zero_mul] at hh
    nlinarith only [hA,hh]
  have ho' : IsCoprime (2:ℤ) (e*u^2-3*f*v^2) := by
    rw [Int.isCoprime_iff_nat_coprime]
    change Nat.Coprime 2 _
    rw [Nat.prime_two.coprime_iff_not_dvd]
    intro h
    have h' : (2:ℤ) ∣ e*u^2-3*f*v^2 := Int.natAbs_dvd_natAbs.mp h
    have h0 : 2 ∣ (e*u^2 + f*v^2) := by
      rw [show e*u^2 + f*v^2 = (e*u^2-3*f*v^2)+4*(f*v^2) by ring]; omega
    exact hu (hn ▸ h0)
  have hdiv : (2:ℤ)^k ∣ u := by
    apply (ho'.pow_left (m := k)).dvd_of_dvd_mul_right
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    rw [hh]
    exact pow_dvd_pow_of_dvd (by exact_mod_cast hd) _
  have habs : (2:ℕ)^k ≤ u.natAbs := by
    apply Nat.le_of_dvd (Int.natAbs_pos.mpr hnz)
    simpa using Int.natAbs_dvd_natAbs.mpr hdiv
  have hu' : u.natAbs^2 ≤ X := by
    zify
    rw [sq_abs]
    have hpos := mul_nonneg (show (0:ℤ) ≤ e-1 by omega) (sq_nonneg u)
    nlinarith only [hn,mul_nonneg hfp.le (sq_nonneg v),hpos]
  exact le_trans (Nat.pow_le_pow_left habs 2) hu'

/-- For a primitive solution, the entire power of two dividing the real
component of the norm has square bounded by the odd cube base. -/
theorem dyadic {X A B k e : ℕ} (he' : e = 1 ∨ e = 2) (ho : Odd X) (ha : 0 < A) (hc : X.Coprime A)
    (he : X^3 = e*A^2 + 3*B^2) (hd : 2^k ∣ A) : (2^k)^2 ≤ X := by
  have hx := ho.pos
  have h3 : ¬ 3 ∣ X := by
    intro h
    have hh : 3 ∣ X^3 := dvd_pow h (by decide : 3 ≠ 0)
    have hj : 3 ∣ A := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ A^2 by
      rcases he' with rfl|rfl <;> omega)
    exact Nat.prime_three.not_dvd_one (hc ▸ Nat.dvd_gcd h hj : 3 ∣ 1)
  have hu : ¬ 2 ∣ (X:ℤ) := by exact_mod_cast ho.not_two_dvd_nat
  have ht : IsCoprime (X:ℤ) 3 := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa using (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  have hi : IsCoprime (X:ℤ) (A:ℤ) := by simpa [Int.isCoprime_iff_nat_coprime]
  zify at he
  have hr : ∃ u v : ℤ, e*u^2 + 3*v^2 = X ∧ (X:ℤ) ∣ B*u-A*v := by
    rcases he' with rfl|rfl
    · norm_num only [Nat.cast_one, one_mul] at he ⊢
      exact represent hx hu hi ht he
    · norm_num only [Nat.cast_ofNat] at he ⊢
      exact represent_two hx hu hi (by exact_mod_cast h3) he
  obtain ⟨u,v,hn,hd'⟩ := hr
  have hep : (0:ℤ) < e := by omega
  exact dyadic_aux ha hx hu hi he hd hep (by decide) (by omega) hn hd'

private theorem swapped {X : ℕ} {A B e : ℤ} (hx : X%3 = 1) (ho : Odd X)
    (hu : e = 3 ∨ e = 6) (hc : IsCoprime (X:ℤ) A)
    (he : (X:ℤ)^3 = e*A^2 + B^2) :
    ∃ u v : ℤ, e*u^2 + v^2 = X ∧ (X:ℤ) ∣ B*u-A*v := by
  have hp := ho.pos
  have h0 : (0:ℤ) < X := by omega
  obtain ⟨u,v,hs,ha,hb,hd⟩ := short_box hp A B (show X < ((X/2).sqrt+1)*((2*X).sqrt+1) by
    rw [mul_comm]; exact rectangle X)
  push_cast at hb
  have hn : (X:ℤ) ∣ e*u^2 + v^2 := by
    apply (hc.pow_right (n := 2)).dvd_of_dvd_mul_left
    rw [show A^2*(e*u^2+v^2) = (X:ℤ)^3*u^2-(B*u-A*v)*(B*u+A*v) by
      rw [he]; ring]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0)) _)
      (dvd_mul_of_dvd_left hd _)
  obtain ⟨k,hk⟩ := hn
  have hsu := sq_nonneg u
  have hsv := sq_nonneg v
  have hl : 0 < k := pos_of_mul_pos_right (by rcases hu with rfl|rfl <;> omega : 0 < (X:ℤ)*k) h0.le
  have hhi : k ≤ 5 := le_of_mul_le_mul_left (by rw [← hk]; rcases hu with rfl|rfl <;> omega) h0
  have hsq := square_three v
  have hposs : k = 1 ∨ k = 3 ∨ k = 4 := by
    rcases hu with rfl|rfl <;> interval_cases k <;> omega
  rcases hposs with rfl|rfl|rfl
  · exact ⟨u,v,by simpa using hk,hd⟩
  · have h3 : (3:ℤ) ∣ v := Int.prime_three.dvd_of_dvd_pow
      (show 3 ∣ v^2 by rcases hu with rfl|rfl <;> omega)
    obtain ⟨w,hw⟩ := h3
    subst v
    rcases hu with rfl|rfl
    · refine ⟨w,-u,by nlinarith only [hk],?_⟩
      have ht : IsCoprime (X:ℤ) 3 := by
        rw [Int.isCoprime_iff_nat_coprime]
        change X.Coprime 3
        exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
      apply hc.dvd_of_dvd_mul_left
      apply ht.dvd_of_dvd_mul_left
      rw [show 3*(A*(B*w-A*(-u))) = (X:ℤ)^3*u-B*(B*u-A*(3*w)) by rw [he]; ring]
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0)) _)
        (dvd_mul_of_dvd_right hd _)
    · have h' : (X:ℤ) = 2*u^2+3*w^2 := by nlinarith only [hk]
      have := square_three u
      omega
  · rcases hu with rfl|rfl
    · omega
    obtain ⟨b,hb'⟩ := Int.prime_two.dvd_of_dvd_pow (show (2:ℤ) ∣ v^2 by omega)
    subst v
    rw [mul_pow 2 b] at hk
    obtain ⟨a,ha'⟩ := Int.prime_two.dvd_of_dvd_pow (show (2:ℤ) ∣ u^2 by omega)
    subst u
    refine ⟨a,b,by nlinarith only [hk],?_⟩
    have ht : IsCoprime (X:ℤ) 2 := by
      rw [Int.isCoprime_iff_nat_coprime]
      exact Nat.coprime_two_right.mpr ho
    apply ht.dvd_of_dvd_mul_left
    rwa [show 2*(B*a-A*b) = B*(2*a)-A*(2*b) by ring]

theorem dyadic_swapped {X A B k e : ℕ} (he' : e = 3 ∨ e = 6) (ho : Odd X) (hx : X%3 = 1)
    (ha : 0 < A) (hc : X.Coprime A) (he : X^3 = e*A^2 + B^2) (hd : 2^k ∣ A) :
    (2^k)^2 ≤ X := by
  have hu : ¬ 2 ∣ (X:ℤ) := by exact_mod_cast ho.not_two_dvd_nat
  have hi : IsCoprime (X:ℤ) (A:ℤ) := by simpa [Int.isCoprime_iff_nat_coprime]
  zify at he
  obtain ⟨u,v,hn,hd'⟩ := swapped hx ho (by omega) hi he
  rw [← one_mul ((B:ℤ)^2)] at he
  rw [← one_mul (v^2)] at hn
  exact dyadic_aux ha ho.pos hu hi he hd (by omega) (by decide) (by omega) hn hd'

end Erdos699I3.Norm
