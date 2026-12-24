module

public import Erdos699.CubicRepresentatives
public import Erdos699.CubicHessianInert
import all Erdos699.CubicHessianInert

/-!
# Simultaneous quadratic and cubic obstructions at an odd prime

The quadratic obstruction keeps the prime out of the Hessian coefficient.
After descent, the cubic obstruction forces it back into that coefficient.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Binary

/-- Exclude an odd prime square together with an arbitrary power of four. -/
theorem exclude_inert_twist (f : Binary) {a e E k p : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (ht : f.d=-(2^a:ℤ)) (hE : E%4=0 ∨ E%4=1)
    (hp : p.Prime) (h3 : 3 < p) (hi : Inert p E)
    (hr : ∀ g : Binary, g.Valid → g.disc=E → (p:ℤ) ∣ g.d → (p:ℤ) ∣ g.C) :
    e ≠ E*4^k*p^2 := by
  intro he
  have hn (r : ℕ) : ¬p ∣ 2^r := by
    intro h
    exact (Nat.not_le.mpr (show 2 < p by omega))
      (Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h))
  have h4 : (4:ℕ)^k=(2^k)^2 := by
    rw [← pow_mul,mul_comm k 2,pow_mul]
    norm_num
  rw [h4] at he
  have hnC : ¬(p:ℤ) ∣ f.C := by
    intro h
    have hstep : f.disc=((E*(2^k)^2:ℕ):ℤ)*(p:ℤ)^2 := by rw [hd,he]; push_cast; rfl
    have hpd := f.tail_dvd hp h3 (hn k) hi hstep h
    rw [ht,dvd_neg] at hpd
    exact hn a (by exact_mod_cast hpd)
  have hco : IsCoprime (p:ℤ) f.C := by
    rw [Int.isCoprime_iff_nat_coprime]
    apply hp.coprime_iff_not_dvd.mpr
    exact fun h => hnC (Int.natAbs_dvd_natAbs.mp h)
  have hc : IsCoprime ((2^k*p:ℕ):ℤ) f.C := by
    push_cast
    exact ((f.coprime_two hv.1 hv.2.1).pow_left).mul_left hco
  have he' : f.disc=(E:ℤ)*((2^k*p:ℕ):ℤ)^2 := by rw [hd,he]; push_cast; ring
  obtain ⟨g,hgd,hgc,hg8,hgn,hgt,hgz⟩ :=
    f.descend (show 0<2^k*p by positivity) he' hE hc hv.1 hv.2.1 hv.2.2
  apply hnC
  rw [← hgz]
  apply hr g ⟨hgc,hg8,hgn⟩ hgd
  rw [hgt,Nat.cast_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

private theorem quadratic_five : Inert 5 229 := by
  intro x y h
  have hx : x%5 ≡ x [ZMOD 5] := Int.mod_modEq _ _
  have hy : y%5 ≡ y [ZMOD 5] := Int.mod_modEq _ _
  have hz := ((hx.pow 2).add ((hy.pow 2).mul_left (3*229))).trans (Int.modEq_zero_iff_dvd.mpr h)
  have hl : ∀ i j : ℤ, 0 ≤ i → i < 5 → 0 ≤ j → j < 5 →
      i^2+3*229*j^2 ≡ 0 [ZMOD 5] → j ≡ 0 [ZMOD 5] := by
    intro i j hi hi' hj hj'
    interval_cases i <;> interval_cases j <;> decide
  exact Int.modEq_zero_iff_dvd.mp (hy.symm.trans
    (hl _ _ (by omega) (by omega) (by omega) (by omega) hz))

private theorem cubic_five (g : Binary) (hg : g.Valid) (hd : g.disc=229)
    (ht : (5:ℤ) ∣ g.d) : (5:ℤ) ∣ g.C := by
  obtain ⟨x,y,-,hf,hz⟩ := rep229 hg hd
  have hx : x%5 ≡ x [ZMOD 5] := Int.mod_modEq _ _
  have hy : y%5 ≡ y [ZMOD 5] := Int.mod_modEq _ _
  have hd' : x^3-4*x*y^2-y^3 ≡ 0 [ZMOD 5] := by
    rw [← hf] at ht
    apply Int.modEq_zero_iff_dvd.mpr
    convert ht using 1
    simp [eval]
    ring
  have hh : (x%5)^3-4*(x%5)*(y%5)^2-(y%5)^3 ≡ 0 [ZMOD 5] := by
    apply Int.ModEq.trans _ hd'
    gcongr
  have hl : ∀ i j : ℤ, 0 ≤ i → i < 5 → 0 ≤ j → j < 5 →
      i^3-4*i*j^2-j^3 ≡ 0 [ZMOD 5] → 12*i^2+9*i*j+16*j^2 ≡ 0 [ZMOD 5] := by
    intro i j hi hi' hj hj'
    interval_cases i <;> interval_cases j <;> decide
  rw [← hz,← Int.modEq_zero_iff_dvd]
  apply Int.ModEq.trans _ (hl _ _ (by omega) (by omega) (by omega) (by omega) hh)
  symm
  gcongr

theorem exclude_229_twentyfive (f : Binary) {a e k : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (ht : f.d=-(2^a:ℤ)) : e ≠ 229*4^k*5^2 :=
  f.exclude_inert_twist hv hd ht (by decide) (by decide) (by decide) quadratic_five cubic_five

private theorem cover_fact (f : Binary) {e d X G C N q : ℕ} (D : Cover.Data G N X C q)
    (hd : d=1 ∨ d=3) (he : d^4*e=C) (hz : (d:ℤ)^2*f.C=3*X) :
    4*f.C^2*(((d:ℤ)*G)^2*f.C-9)=27*(e:ℤ)*((G:ℤ)*N-2)^2 := by
  have h₁ := D.eqn
  have h₂ := D.mono
  zify at h₁ h₂ he
  apply mul_left_cancel₀ (show (d:ℤ)^4 ≠ 0 by exact pow_ne_zero _ (by omega))
  calc
    _ = 4*((d:ℤ)^2*f.C)^2*((G:ℤ)^2*((d:ℤ)^2*f.C)-9) := by ring
    _ = _ := by
      rw [hz]
      rw [← he] at h₁ h₂
      linear_combination 27*(G:ℤ)^2*h₁ + 27*h₂

/-- Cancel the common divisor of Z and V before using the quadratic obstruction. -/
private theorem avoid_inert {Z V H : ℤ} {p E : ℕ} (hp : p.Prime) (hl : 3 < p)
    (hi : Inert p E) (hz : Z ≠ 0) (he : 4*Z^2*(H^2*Z-9)=27*(E:ℤ)*V^2) :
    ¬(p:ℤ) ∣ Z := by
  intro h
  obtain ⟨z,v,hco,hz',hv'⟩ := Nat.exists_coprime Z.natAbs V.natAbs
  let g := Z.natAbs.gcd V.natAbs
  have hg : (g:ℤ) ≠ 0 := by
    have := Nat.gcd_pos_of_pos_left V.natAbs (show 0<Z.natAbs by omega)
    unfold g
    omega
  have h₁ : ((z:ℤ)*g)^2=Z^2 := by
    rw [← Nat.cast_mul,← hz',Int.natCast_natAbs,sq_abs]
  have h₂ : ((v:ℤ)*g)^2=V^2 := by
    rw [← Nat.cast_mul,← hv',Int.natCast_natAbs,sq_abs]
  have he' : (6*(z:ℤ))^2+3*(E:ℤ)*(3*(v:ℤ))^2=4*z^2*H^2*Z := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    rw [← h₁,← h₂] at he
    linear_combination -he
  have hs : (p:ℤ) ∣ (6*(z:ℤ))^2+3*(E:ℤ)*(3*(v:ℤ))^2 := by
    rw [he']
    exact h.mul_left _
  have hv := hi _ _ hs
  have hp' := Nat.prime_iff_prime_int.mp hp
  have hz₀ := hp'.dvd_of_dvd_pow ((dvd_add_left ((dvd_pow hv (by decide : 2 ≠ 0)).mul_left _)).mp hs)
  have hn3 : ¬p ∣ 3 := fun hh => (Nat.not_le.mpr hl) (Nat.le_of_dvd (by decide) hh)
  have hn6 : ¬p ∣ 6 := by
    intro hh
    rcases hp.dvd_mul.mp (show p ∣ 2*3 from hh) with h₂|h₃
    · have := Nat.le_of_dvd (by decide : 0 < 2) h₂
      omega
    exact hn3 h₃
  have hpv := (hp.dvd_mul.mp (show p ∣ 3*v by exact_mod_cast hv)).resolve_left hn3
  have hpz := (hp.dvd_mul.mp (show p ∣ 6*z by exact_mod_cast hz₀)).resolve_left hn6
  have hgp := Nat.dvd_gcd hpz hpv
  rw [hco.gcd_eq_one] at hgp
  exact hp.not_dvd_one hgp

/-- No squarefreeness assumption on w is required. One obstructing cubic
prime suffices when all prime factors satisfy the quadratic condition. -/
theorem exclude_inert_squares (f : Binary) {e E k w d X G C N q : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (D : Cover.Data G N X C q)
    (hd' : d=1 ∨ d=3) (he : d^4*e=C) (hz : (d:ℤ)^2*f.C=3*X)
    (hE : E%4=0 ∨ E%4=1) (hw : 0 < w)
    (hi : ∀ p : ℕ, p.Prime → p ∣ w → 3 < p ∧ Inert p E)
    (hr : ∃ p : ℕ, p.Prime ∧ p ∣ w ∧ ∀ g : Binary, g.Valid → g.disc=E → (p:ℤ) ∣ g.d → (p:ℤ) ∣ g.C) :
    e ≠ E*4^k*w^2 := by
  intro hx
  have h4 : (4:ℕ)^k=(2^k)^2 := by
    rw [← pow_mul,mul_comm k 2,pow_mul]
    norm_num
  rw [h4] at hx
  have hc := cover_fact f D hd' he hz
  rw [hx] at hc
  push_cast at hc
  have h0 : f.C ≠ 0 := by
    intro h
    rw [h,mul_zero] at hz
    have := D.xpos
    omega
  have hco : IsCoprime (w:ℤ) f.C := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    apply Nat.coprime_of_dvd
    intro p hp hpw hpc
    obtain ⟨hl,hq⟩ := hi p hp hpw
    apply avoid_inert (H:=(d:ℤ)*G) (V:=(2:ℤ)^k*w*((G:ℤ)*N-2)) hp hl hq h0
    · linear_combination hc
    exact Int.natAbs_dvd_natAbs.mp hpc
  have hco' : IsCoprime ((2^k*w:ℕ):ℤ) f.C := by
    push_cast
    exact ((f.coprime_two hv.1 hv.2.1).pow_left).mul_left hco
  have hd₀ : f.disc=(E:ℤ)*((2^k*w:ℕ):ℤ)^2 := by rw [hd,hx]; push_cast; ring
  obtain ⟨g,hgd,hgc,hg8,hgn,hgt,hgz⟩ :=
    f.descend (show 0<2^k*w by positivity) hd₀ hE hco' hv.1 hv.2.1 hv.2.2
  obtain ⟨p,hpr,hpw,hp⟩ := hr
  have hpd : (p:ℤ) ∣ g.d := by
    rw [hgt,Nat.cast_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by exact_mod_cast hpw : (p:ℤ) ∣ w) _) _
  have hpc := hp g ⟨hgc,hg8,hgn⟩ hgd hpd
  rw [hgz] at hpc
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] at hco
  have hab := Nat.dvd_gcd hpw (show p ∣ f.C.natAbs from Int.natAbs_dvd_natAbs.mpr hpc)
  rw [hco.gcd_eq_one] at hab
  exact hpr.not_dvd_one hab

/-- In the discriminant 229 class the prime 5 is a cubic obstruction.
Additional prime factors of w need only pass the quadratic test. -/
theorem exclude_229_five_factor (f : Binary) {e k w d X G C N q : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (D : Cover.Data G N X C q)
    (hd' : d=1 ∨ d=3) (he : d^4*e=C) (hz : (d:ℤ)^2*f.C=3*X)
    (hw : 0 < w) (hw5 : 5 ∣ w)
    (hi : ∀ p : ℕ, p.Prime → p ∣ w → 3 < p ∧ Inert p 229) :
    e ≠ 229*4^k*w^2 :=
  f.exclude_inert_squares hv hd D hd' he hz (by decide) hw hi
    ⟨5,by decide,hw5,cubic_five⟩

/-- The cover identity also excludes every positive even exponent of five. -/
theorem exclude_229_five (f : Binary) {e k r d X G C N q : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (D : Cover.Data G N X C q)
    (hd' : d=1 ∨ d=3) (he : d^4*e=C) (hz : (d:ℤ)^2*f.C=3*X) (hr : 0 < r) :
    e ≠ 229*4^k*(5^r)^2 := by
  apply f.exclude_229_five_factor hv hd D hd' he hz (by positivity) (dvd_pow_self _ hr.ne')
  intro p hp hpw
  have hp5 : p=5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp
    (hp.dvd_of_dvd_pow hpw)
  subst p
  exact ⟨by decide,quadratic_five⟩

end Erdos699I3.Hessian.Binary
