module

public import Erdos699.CubicHessianPrimes

/-!
# Discriminants with no prime factors other than two and three

A cubic with a unit trailing coefficient at three admits a six-power
descent at sufficiently high valuation. The residual tests require
only two explicit discriminants.
-/

@[expose] public section
namespace Erdos699I3.Hessian

private def candidate (e : ℕ) : Bool :=
  (List.range 32).any fun m => [1,2].any fun a =>
    let r := 4*m^3-27*e*a^2
    decide (m^2 ≤ e ∧ 0 < r ∧ r.sqrt^2=r)

private theorem impossible {e : ℕ} (w : Witness e) (he : e=648 ∨ e=972) : False := by
  obtain ⟨m,a,p,hm,ha,hp,hme,heq,_⟩ := w
  have hm32 : m < 32 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hal : 27*a^2 < 4*m := by
    apply Nat.lt_of_mul_lt_mul_left (a := e)
    have := Nat.mul_le_mul_left m hme
    nlinarith only [this,heq,pow_pos hp 2]
  have ha3 : a ≤ 2 := by
    by_contra! h
    have := Nat.pow_le_pow_left (show 3 ≤ a by omega) 2
    omega
  have hr : 4*m^3-27*e*a^2=p^2 := by omega
  have hpass : candidate e=true := by
    refine List.any_eq_true.mpr ⟨m,List.mem_range.mpr hm32,?_⟩
    refine List.any_eq_true.mpr ⟨a,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    · dsimp only
      apply decide_eq_true
      rw [hr,Nat.sqrt_eq']
      exact ⟨hme,pow_pos hp 2,rfl⟩
  have hnone : candidate 648=false ∧ candidate 972=false := by decide +kernel
  rcases he with rfl|rfl <;> simp [hnone.1,hnone.2] at hpass

namespace Binary

private theorem modulo_four (f : Binary) {e : ℕ} (hd : f.disc=e) :
    e%4=0 ∨ e%4=1 := by
  have hh := f.det
  rw [hd,mul_assoc 4] at hh
  rcases Int.even_or_odd f.B with ⟨b,hb⟩|⟨b,hb⟩
  · have h : (4:ℤ) ∣ f.B^2 := ⟨b^2,by rw [hb]; ring⟩
    omega
  · have h : (4:ℤ) ∣ f.B^2-1 := ⟨b^2+b,by rw [hb]; ring⟩
    omega

private theorem short_base (f : Binary) {h s : ℕ} (hf : f.Valid)
    (hd : f.disc=((2^h*3^s:ℕ):ℤ)) (hs : s ≤ 5) : 3 ≤ h ∧ Odd h ∧ s=5 := by
  have hm := f.modulo_four hd
  have hb := f.odd_bound hd hm hf.1 hf.2.1 hf.2.2 (3^s) h
    ((by decide : Odd (3:ℕ)).pow) rfl
  have hs4 : 4 ≤ s := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show s ≤ 3 by omega)
    omega
  have hw : ∀ k r : ℕ, 2^h*3^s=k*(2^r)^2 → 0 < k → (k%4=0 ∨ k%4=1) → Witness k := by
    intro k r hkr hk hk4
    have hx : f.disc=(k:ℤ)*((2^r:ℕ):ℤ)^2 := by rw [hd,hkr]; push_cast; rfl
    apply f.square_witness (by positivity) hk hx hk4 _ hf.1 hf.2.1 hf.2.2
    push_cast
    exact (f.coprime_two hf.1 hf.2.1).pow_left
  rcases Nat.even_or_odd h with ⟨r,hr⟩|⟨r,hr⟩
  · rcases (show s=4 ∨ s=5 by omega) with rfl|rfl
    · have w := hw 81 r (by rw [hr,pow_add]; ring) (by decide) (by decide)
      have := (w.reduced_bounds (by decide)).1
      omega
    have hr0 : r ≠ 0 := by intro hh; subst r; norm_num [hr] at hm
    obtain ⟨b,hb'⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    have w := hw 972 b (by rw [show h=b+b+2 by omega,pow_add,pow_add]; ring) (by decide) (by decide)
    exact (impossible w (Or.inr rfl)).elim
  · have hr0 : r ≠ 0 := by
      intro hh
      subst r
      rcases (show s=4 ∨ s=5 by omega) with rfl|rfl <;> norm_num [hr] at hm
    obtain ⟨b,hb'⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    refine ⟨by omega,⟨r,hr⟩,?_⟩
    by_contra! hne
    have w := hw 648 b (by rw [show s=4 by omega,show h=b+b+3 by omega,pow_add,pow_add]; ring)
      (by decide) (by decide)
    exact impossible w (Or.inl rfl)

private theorem short (f : Binary) {h s : ℕ} (hf : f.Valid)
    (hd : f.disc=((2^h*3^s:ℕ):ℤ)) (hs : s ≤ 7) : 3 ≤ h ∧ Odd h ∧ (s=5 ∨ s=7) := by
  by_cases h5 : s ≤ 5
  · obtain ⟨hh,ho,he⟩ := f.short_base hf hd h5
    exact ⟨hh,ho,Or.inl he⟩
  let r := s-2
  have h6 : s=r+2 := by unfold r; omega
  have hr4 : 4 ≤ r := by omega
  have he : 2^h*3^s = 2^h*3^r*3^2 := by rw [h6,pow_add]; ring
  have hm := f.modulo_four hd
  rw [he] at hm
  have h3 : 81 ∣ 2^h*3^r := dvd_mul_of_dvd_right (pow_dvd_pow 3 hr4) _
  have hs' : f.disc=((2^h*3^r:ℕ):ℤ)*(3:ℤ)^2 := by rw [hd,he]; push_cast; rfl
  rcases f.step hf Nat.prime_three (by decide) hs' (by omega) (fun _ => h3)
    (by omega) with ⟨g,hg,hgd⟩|⟨g,hg,hgd⟩
  · obtain ⟨hh,ho,hr⟩ := g.short_base hg hgd (by omega)
    exact ⟨hh,ho,Or.inr (by omega)⟩
  · let a := r-2
    have ha : r=a+2 := by unfold a; omega
    have hd' : g.disc=((2^h*3^a:ℕ):ℤ) := by
      apply mul_left_cancel₀ (show (9:ℤ) ≠ 0 by decide)
      norm_num only [Nat.cast_ofNat] at hgd
      rw [← hgd,ha,pow_add]
      push_cast
      ring
    have := (g.short_base hg hd' (by omega)).2.2
    omega

private theorem shift_six_valid (f : Binary) (hf : f.Valid) (t : ℤ) :
    (f.change 1 t 0 1).Valid := by
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩,hn⟩ := hf
  refine ⟨?_,?_,f.change_nonzero hn (by ring)⟩
  · exact ⟨c+12*d*t,by simp only [change,hc,hd]; ring⟩
  · simpa [change,eval] using (show 8 ∣ f.d from ⟨_,hd⟩)

private theorem lift_six (f : Binary) {e : ℤ} (hd : IsCoprime 3 f.d)
    (hdsc : f.disc = e*3^2) (h729 : 729 ∣ e)
    (ha : 3 ∣ f.a) (hb : 3 ∣ f.b) (hc : 3 ∣ f.c) : 27 ∣ f.a ∧ 9 ∣ f.b := by
  have he : 81 ∣ e := by omega
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  obtain ⟨r,he⟩ := he
  unfold disc at hdsc
  rw [ha,hb,hc,he] at hdsc
  have h4 : IsCoprime (3:ℤ) 4 := by exact ⟨-1,1,by decide⟩
  have hb' : (3:ℤ) ∣ b := by
    apply Int.prime_three.dvd_of_dvd_pow (n := 3)
    apply h4.dvd_of_dvd_mul_left
    apply hd.dvd_of_dvd_mul_right
    refine ⟨b^2*c^2-4*a*c^3-3*a^2*f.d^2+6*a*b*c*f.d-9*r,?_⟩
    linarith only [hdsc]
  obtain ⟨b',hb'⟩ := hb'
  rw [hb'] at hdsc
  have hac : (3:ℤ) ∣ a*c^3 := by
    apply h4.dvd_of_dvd_mul_left
    refine ⟨3*b'^2*c^2-12*b'^3*f.d-a^2*f.d^2+6*a*b'*c*f.d-3*r,?_⟩
    linarith only [hdsc]
  have ha' : (3:ℤ) ∣ a := by
    rcases Int.prime_three.dvd_mul.mp hac with h|h
    · exact h
    obtain ⟨c',hc'⟩ := Int.prime_three.dvd_of_dvd_pow h
    rw [hc'] at hdsc
    apply Int.prime_three.dvd_of_dvd_pow (n := 2)
    apply (hd.pow_right (n := 2)).dvd_of_dvd_mul_right
    refine ⟨9*b'^2*c'^2-12*a*c'^3-4*b'^3*f.d+6*a*b'*c'*f.d-r,?_⟩
    linarith only [hdsc]
  obtain ⟨a',ha'⟩ := ha'
  obtain ⟨z,hz⟩ := h729
  have hr : r=9*z := by omega
  rw [ha',hr] at hdsc
  have hac' : (3:ℤ) ∣ a'*c^3 := by
    apply h4.dvd_of_dvd_mul_left
    refine ⟨b'^2*c^2-4*b'^3*f.d-3*a'^2*f.d^2+6*a'*b'*c*f.d-9*z,?_⟩
    linarith only [hdsc]
  have ha3 : (3:ℤ) ∣ a' := by
    rcases Int.prime_three.dvd_mul.mp hac' with h|h
    · exact h
    obtain ⟨c',hc'⟩ := Int.prime_three.dvd_of_dvd_pow h
    rw [hc'] at hdsc
    have hb3 : (3:ℤ) ∣ b' := by
      apply Int.prime_three.dvd_of_dvd_pow (n := 3)
      apply h4.dvd_of_dvd_mul_left
      apply hd.dvd_of_dvd_mul_right
      refine ⟨3*b'^2*c'^2-12*a'*c'^3-a'^2*f.d^2+6*a'*b'*c'*f.d-3*z,?_⟩
      linarith only [hdsc]
    obtain ⟨b'',hb''⟩ := hb3
    rw [hb''] at hdsc
    apply Int.prime_three.dvd_of_dvd_pow (n := 2)
    apply (hd.pow_right (n := 2)).dvd_of_dvd_mul_right
    refine ⟨9*b''^2*c'^2-4*a'*c'^3-12*b''^3*f.d+6*a'*b''*c'*f.d-z,?_⟩
    linarith only [hdsc]
  omega

private theorem remove_six (f : Binary) (hf : f.Valid) {e : ℤ}
    (hs : f.disc = e*3^6) (ha : 27 ∣ f.a) (hb : 9 ∣ f.b) (hc : 3 ∣ f.c) :
    ∃ g : Binary, g.Valid ∧ g.disc=e ∧ g.d=f.d := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  let g : Binary := ⟨a,b,c,f.d⟩
  have hco := hf.1
  rw [hc] at hco
  refine ⟨g,⟨(Int.odd_mul.mp hco).2,hf.2.1,?_⟩,?_,rfl⟩
  · intro u v h hv
    apply hf.2.2 u (3*v) (h.imp_right (mul_ne_zero (by decide)))
    simp only [eval,g,ha,hb,hc] at hv ⊢
    linear_combination 27*hv
  · simp only [disc,g,ha,hb,hc] at hs ⊢
    linarith only [hs]

private theorem wild_six (f : Binary) (hf : f.Valid) {k : ℕ} (hd : ¬ (3:ℤ) ∣ f.d)
    (hs : f.disc = (k:ℤ)*3^6) (hk : 9 ∣ k) (hC : 3 ∣ f.C) :
    ∃ g : Binary, g.Valid ∧ g.disc = k ∧ g.d=f.d := by
  let e := k*81
  have hdsc : f.disc=(e:ℤ)*3^2 := by rw [hs]; unfold e; push_cast; ring
  have hdu : IsCoprime 3 f.d := by
    rw [Int.isCoprime_iff_nat_coprime]
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro he
    exact hd (Int.natAbs_dvd_natAbs.mp he)
  have hc : 3 ∣ f.c := by
    apply Int.prime_three.dvd_of_dvd_pow (n := 2)
    rw [show f.c^2 = f.C+3*(f.b*f.d) by unfold C; ring]
    exact dvd_add hC (dvd_mul_right _ _)
  have hb : 3 ∣ f.b := by
    have h4 : IsCoprime (3:ℤ) 4 := by exact ⟨-1,1,by decide⟩
    apply Int.prime_three.dvd_of_dvd_pow (n := 3)
    apply h4.dvd_of_dvd_mul_left
    apply hdu.dvd_of_dvd_mul_right
    obtain ⟨c,hc⟩ := hc
    unfold disc at hdsc
    rw [hc] at hdsc
    refine ⟨3*f.b^2*c^2-36*f.a*c^3-9*f.a^2*f.d^2+18*f.a*f.b*c*f.d-3*e,?_⟩
    linear_combination -hdsc
  have ht : ∃ t : ℤ, 3 ∣ f.a+f.d*t^3 := by
    by_cases h : (3:ℤ) ∣ f.a
    · exact ⟨0,by simpa using h⟩
    by_cases h' : (3:ℤ) ∣ f.a+f.d
    · exact ⟨1,by simpa using h'⟩
    have ha' : f.a%3=1 ∨ f.a%3=2 := by omega
    have hd' : f.d%3=1 ∨ f.d%3=2 := by omega
    refine ⟨-1,?_⟩
    norm_num
    rcases ha' with ha'|ha' <;> rcases hd' with hd'|hd' <;> omega
  obtain ⟨t,ht⟩ := ht
  let r := f.change 1 t 0 1
  have hrd : r.d=f.d := by simp [r,change,eval]
  have hra : 3 ∣ r.a := by
    rw [show r.a=f.a+f.d*t^3+f.b*t+f.c*t^2 by simp only [r,change,eval]; ring]
    exact dvd_add (dvd_add ht (hb.mul_right _)) (hc.mul_right _)
  have hrb : 3 ∣ r.b := by
    rw [show r.b=f.b+f.c*(2*t)+3*(f.d*t^2) by simp only [r,change]; ring]
    exact dvd_add (dvd_add hb (hc.mul_right _)) (dvd_mul_right _ _)
  have hrc : 3 ∣ r.c := by
    rw [show r.c=f.c+3*(f.d*t) by simp only [r,change]; ring]
    exact dvd_add hc (dvd_mul_right _ _)
  have hrdsc : r.disc=(e:ℤ)*3^2 := by simp [r,change_disc,hdsc]
  have hd' : IsCoprime 3 r.d := by rwa [hrd]
  have he : (729:ℤ) ∣ (e:ℤ) := by unfold e; push_cast; omega
  obtain ⟨ha,hb'⟩ := r.lift_six hd' hrdsc he hra hrb hrc
  have hs' : r.disc=(k:ℤ)*3^6 := by simp [r,change_disc,hs]
  obtain ⟨g,hg,hgd,hgt⟩ := r.remove_six (f.shift_six_valid hf t) hs' ha hb' hrc
  exact ⟨g,hg,hgd,hgt.trans hrd⟩
private theorem force_three (f : Binary) {h s : ℕ} (hf : f.Valid)
    (hd : f.disc=((2^h*3^s:ℕ):ℤ)) : 3 ∣ f.C := by
  by_contra hC
  have hco : IsCoprime 3 f.C := by
    rw [Int.isCoprime_iff_nat_coprime]
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro he
    exact hC (Int.natAbs_dvd_natAbs.mp he)
  let r := s/2
  let v := 3^(s%2)
  have hv : v=1 ∨ v=3 := by
    unfold v
    rcases (show s%2=0 ∨ s%2=1 by omega) with hs|hs <;> simp [hs]
  have he : 2^h*3^s=2^h*v*(3^r)^2 := by
    have h : s=s%2+2*r := by unfold r; omega
    conv => lhs; rw [h,pow_add,mul_comm 2 r,pow_mul]
    unfold v
    ring
  have h3o : Odd (3^r) := (by decide : Odd (3:ℕ)).pow
  have hm := f.modulo_four hd
  have hb : (2^h*3^s)%8=(2^h*v)%8 := by
    rw [he,Nat.mul_mod,Cover.odd_square h3o,mul_one,Nat.mod_mod]
  have hk : (2^h*v)%4=0 ∨ (2^h*v)%4=1 := by omega
  have hd' : f.disc=((2^h*v:ℕ):ℤ)*((3^r:ℕ):ℤ)^2 := by rw [hd,he]; push_cast; rfl
  have hc' : IsCoprime ((3^r:ℕ):ℤ) f.C := by push_cast; exact hco.pow_left
  obtain ⟨g,hg,hgc,hg8,hgn,_⟩ := f.descend (by positivity) hd' hk hc' hf.1 hf.2.1 hf.2.2
  have hv' : Odd v := by rcases hv with h|h <;> rw [h] <;> decide
  have := g.odd_bound hg hk hgc hg8 hgn v h hv' rfl
  omega

/-- For a cubic of the required shape whose last coefficient is a unit
at three, a discriminant supported on {2,3} is severely restricted. -/
theorem smooth (f : Binary) {h s : ℕ} (hf : f.Valid) (hu : ¬ 3 ∣ f.d)
    (hd : f.disc=((2^h*3^s:ℕ):ℤ)) :
    3 ≤ h ∧ Odd h ∧ 5 ≤ s ∧ (s%6=1 ∨ s%6=5) := by
  induction s using Nat.strong_induction_on generalizing f with
  | ind s ih =>
    by_cases hs : s ≤ 7
    · obtain ⟨hh,ho,he⟩ := f.short hf hd hs
      exact ⟨hh,ho,by omega,by omega⟩
    let r := s-6
    have hr : s=r+6 := by unfold r; omega
    have hd' : f.disc=((2^h*3^r:ℕ):ℤ)*3^6 := by rw [hd,hr,pow_add]; push_cast; ring
    have hk : 9 ∣ 2^h*3^r := dvd_mul_of_dvd_right (pow_dvd_pow 3 (show 2 ≤ r by omega)) _
    obtain ⟨g,hg,hgd,hgt⟩ := f.wild_six hf hu hd' hk (f.force_three hf hd)
    obtain ⟨hh,ho,hl,hm⟩ := ih r (by omega) g hg (by rwa [hgt]) hgd
    exact ⟨hh,ho,by omega,by omega⟩

end Binary
end Erdos699I3.Hessian

namespace Erdos699I3

/-- The integer e is the same discriminant as in the cover coordinates:
d^4 e = C. In particular no upper limit on the exponents is assumed. -/
theorem i3_hessian_smooth {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ (m : Form.Model n j) (a d e C : ℕ),
      Cover.Data m.G m.N m.X C m.q ∧ (d=1 ∨ d=3) ∧ m.N=d*2^a ∧ 36 ≤ a ∧ d^4*e=C ∧
      ∀ h s : ℕ, e=2^h*3^s → 3 ≤ h ∧ Odd h ∧ 5 ≤ s ∧ (s%6=1 ∨ s%6=5) := by
  obtain ⟨m,C,_,D⟩ := Form.exists_data hj hjn hg
  obtain ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,_⟩ := Hessian.associate m hj hjn hg D
  have h8 : (8:ℤ) ∣ f.d := by
    rw [hf]
    exact dvd_neg.mpr (pow_dvd_pow 2 (show 3 ≤ a by omega))
  have hu : ¬ 3 ∣ f.d := by
    rw [hf,dvd_neg]
    exact fun h => (by decide : ¬ (3:ℤ) ∣ 2) (Int.prime_three.dvd_of_dvd_pow h)
  refine ⟨m,a,d,e,C,D,hd,hN,ha,he,?_⟩
  intro h s hs
  exact f.smooth ⟨ho,h8,hc⟩ hu (hnd.trans (by rw [hs]))

end Erdos699I3
