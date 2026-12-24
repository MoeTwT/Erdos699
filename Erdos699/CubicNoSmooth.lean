module

public import Erdos699.CubicU1944Exclude
public import Erdos699.CubicHessianSmooth
import all Erdos699.CubicHessianPrimes
import all Erdos699.CubicHessianSmooth

/-!
# A prime greater than three in the normalized cubic discriminant

At two we can strip the entire square above 8, increasing the exponent
of the marked coefficient. At three we remove sixth powers without
changing that coefficient. The two terminal cases meet at 1944, with
the second contributing a single factor of three to the coefficient.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Binary

private theorem tail_unit {f : Binary} {a v : ℕ} (ht : f.d = -(2^a:ℤ)*v^3)
    (hu : ¬ 3 ∣ v) : ¬ (3:ℤ) ∣ f.d := by
  rw [ht]
  intro hd
  rcases Int.prime_three.dvd_mul.mp hd with h|h
  · exact (by decide : ¬ (3:ℤ) ∣ 2) (Int.prime_three.dvd_of_dvd_pow (dvd_neg.mp h))
  · exact hu (by exact_mod_cast Int.prime_three.dvd_of_dvd_pow h)

private theorem three_tail (f : Binary) {a s v : ℕ} (hv : f.Valid)
    (ht : f.d = -(2^a:ℤ)*v^3) (h3 : ¬ 3 ∣ v) (hd : f.disc=((2^3*3^s:ℕ):ℤ)) :
    ∃ (g : Binary) (w : Bool), g.Valid ∧ g.disc = 1944 ∧
      g.d = -(2^a:ℤ)*(if w then 3 else 1)*v^3 ∧ (w=true ↔ s%6=1) := by
  induction s using Nat.strong_induction_on generalizing f with
  | ind s ih =>
    have hu := tail_unit ht h3
    have hc := f.force_three hv hd
    by_cases hb : s ≤ 7
    · obtain ⟨-,-,lo,hmod⟩ := f.smooth hv hu hd
      rcases (show s=5 ∨ s=7 by omega) with rfl|rfl
      · exact ⟨f,false,hv,by norm_num at hd; exact hd,by simpa using ht,by decide⟩
      · have hs : f.disc=((1944:ℕ):ℤ)*3^2 := by norm_num at hd ⊢; exact hd
        obtain ⟨g,hg,hgd,hgt⟩ := f.wild hv hu hs (by decide) hc
        exact ⟨g,true,hg,hgd,by rw [hgt,ht]; norm_num; ring,by decide⟩
    let r := s-6
    have hr : s=r+6 := by unfold r; omega
    have hd' : f.disc=((2^3*3^r:ℕ):ℤ)*3^6 := by rw [hd,hr,pow_add]; push_cast; ring
    have hk : 9 ∣ 2^3*3^r := dvd_mul_of_dvd_right (pow_dvd_pow 3 (show 2 ≤ r by omega)) _
    obtain ⟨g,hg,hgd,hgt⟩ := f.wild_six hv hu hd' hk hc
    obtain ⟨l,w,hl,hld,hlt,hmod⟩ := ih r (by omega) g hg (hgt.trans ht) hgd
    exact ⟨l,w,hl,hld,hlt,by rw [hmod]; omega⟩

/-- Retain the exact exponent at two and the terminal case at three. -/
theorem smooth_to_1944_indexed (f : Binary) {h s a v : ℕ} (hv : f.Valid)
    (hd : f.disc=((2^h*3^s:ℕ):ℤ)) (ht : f.d = -(2^a:ℤ)*v^3) (hu : ¬ 3 ∣ v) :
    ∃ (g : Binary) (b : ℕ) (w : Bool), g.Valid ∧ g.disc = 1944 ∧ b=a+(h-3)/2 ∧
      g.d = -(2^b:ℤ)*(if w then 3 else 1)*v^3 ∧ (w=true ↔ s%6=1) := by
  obtain ⟨hh,⟨r,hr⟩,-,-⟩ := f.smooth hv (tail_unit ht hu) hd
  let k := r-1
  have heq : h=3+2*k := by unfold k; omega
  have hd' : f.disc=((2^3*3^s:ℕ):ℤ)*((2^k:ℕ):ℤ)^2 := by
    rw [hd,heq,pow_add,mul_comm 2 k,pow_mul]
    push_cast
    ring
  have hco : IsCoprime ((2^k:ℕ):ℤ) f.C := by
    push_cast
    exact (f.coprime_two hv.1 hv.2.1).pow_left
  have hm : (2^3*3^s)%4=0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (by decide : 4 ∣ 2^3) _)
  obtain ⟨g,hgd,hgc,hg8,hgn,hgt,-⟩ :=
    f.descend (by positivity) hd' (.inl hm) hco hv.1 hv.2.1 hv.2.2
  have htg : g.d = -(2^(a+k):ℤ)*v^3 := by rw [hgt,ht,pow_add]; push_cast; ring
  obtain ⟨l,w,hl,hld,hlt,hmod⟩ := three_tail g ⟨hgc,hg8,hgn⟩ htg hu hgd
  exact ⟨l,a+k,w,hl,hld,by omega,hlt,hmod⟩

/-- Preserve the extra odd cube produced by a sixth-power descent. -/
theorem smooth_to_1944 (f : Binary) {h s a v : ℕ} (hv : f.Valid)
    (hd : f.disc=((2^h*3^s:ℕ):ℤ)) (ht : f.d = -(2^a:ℤ)*v^3) (hu : ¬ 3 ∣ v) :
    ∃ (g : Binary) (b : ℕ) (w : Bool), g.Valid ∧ g.disc = 1944 ∧ a ≤ b ∧
      g.d = -(2^b:ℤ)*(if w then 3 else 1)*v^3 := by
  obtain ⟨g,b,w,hg,hgd,hb,hgt,-⟩ := f.smooth_to_1944_indexed hv hd ht hu
  exact ⟨g,b,w,hg,hgd,by omega,hgt⟩

theorem not_smooth (f : Binary) {a e h s : ℕ} (hv : f.Valid) (hd : f.disc=e)
    (ha : 8 ≤ a) (ht : f.d = -(2^a:ℤ)) : e ≠ 2^h*3^s := by
  intro he
  have hdisc : f.disc=((2^h*3^s:ℕ):ℤ) := hd.trans (by rw [he])
  obtain ⟨g,b,w,hg,hgd,hb,hgt⟩ := f.smooth_to_1944 (v:=1) (a:=a) hv hdisc
    (by simpa using ht) (by decide)
  exact U1944.no_tail w hg hgd (ha.trans hb) (by simpa using hgt)

theorem exists_large_prime (f : Binary) {a e : ℕ} (hv : f.Valid) (hd : f.disc=e)
    (ha : 8 ≤ a) (ht : f.d = -(2^a:ℤ)) (he : 0 < e) :
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ e := by
  obtain ⟨h,u,h2,hu⟩ := Nat.exists_eq_pow_mul_and_not_dvd he.ne' 2 (by decide)
  have hu0 : u ≠ 0 := fun h => h2 (h ▸ dvd_zero 2)
  obtain ⟨s,v,h3,hv'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hu0 3 (by decide)
  have hv1 : v ≠ 1 := by
    intro hv1
    exact f.not_smooth (h:=h) (s:=s) hv hd ha ht (by rw [hu,hv',hv1,mul_one])
  obtain ⟨p,hp,hpv⟩ := Nat.exists_prime_and_dvd hv1
  have hpu : p ∣ u := hv' ▸ dvd_mul_of_dvd_right hpv _
  have hpe : p ∣ e := hu ▸ dvd_mul_of_dvd_right hpu _
  have hp2 : p ≠ 2 := fun heq => h2 (heq ▸ hpu)
  have hp3 : p ≠ 3 := fun heq => h3 (heq ▸ hpv)
  exact ⟨p,hp,by have := hp.two_le; omega,hpe⟩

end Erdos699I3.Hessian.Binary
