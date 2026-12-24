module

public import Erdos699.CubicHessianSupport

/-!
# Small discriminants in a fixed integral basis

For each discriminant we transport the *same vector* through the reduction
of the binary cubic and of its Hessian. The depressed equation determines
the second change of variables without a table of equivalence classes.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Binary

private def H (f : Binary) (x y : ℤ) : ℤ := f.A*x^2+f.B*x*y+f.C*y^2

set_option maxHeartbeats 1800000 in
private theorem pull_H (f : Binary) (u v s t : ℤ) (hd : u*t-v*s=1) :
    H (f.change u v s t) (-s) u = f.C := by
  have hh : H (f.change u v s t) (-s) u = (u*t-v*s)^4*f.C := by
    simp only [H,A,B,C,change,eval]
    ring
  rw [hh,hd,one_pow,one_mul]

private theorem depressed_eval (f : Binary) (x y : ℤ) :
    27*f.a^2*f.eval x y =
      (3*f.a*x+f.b*y)^3-3*f.A*(3*f.a*x+f.b*y)*y^2+f.P*y^3 := by
  unfold A P eval
  ring

private theorem depressed_H (f : Binary) (x y : ℤ) :
    9*f.a^2*H f x y =
      f.A*(3*f.a*x+f.b*y)^2-f.P*(3*f.a*x+f.b*y)*y+f.A^2*y^2 := by
  unfold H A B C P
  ring

private def shortlist (e : ℕ) : List ℕ :=
  (List.range 29).filter fun k =>
    decide (k^2 ≤ e ∧ 4*k^3 = (4*k^3-27*e).sqrt^2+27*e)

private theorem limits {g : Binary} {e : ℕ} (he : 0 < e) (he' : e < 784 ∨ e=837) (hne : e ≠ 729)
    (hd : g.disc = e) (hn : g.Nonzero) (hp : 0 < g.A) (hs : g.A^2 ≤ (e:ℤ)) :
    g.a^2=1 ∧ g.A.toNat ∈ shortlist e := by
  have hz : g.a ≠ 0 := by simpa [eval] using hn 1 0 (Or.inl one_ne_zero)
  have ha : g.A < 29 := by
    by_contra! h
    have := pow_le_pow_left₀ (by norm_num) h 2
    omega
  have hstrict : g.A^3 < 27*(e:ℤ) := by
    by_cases h28 : g.A = 28
    · rw [h28] at hs ⊢
      norm_num at hs ⊢
      omega
    by_cases h : g.A = 27
    · rw [h] at hs ⊢
      norm_num at hs ⊢
      omega
    have h' : g.A < 27 := by omega
    linarith only [mul_le_mul_of_nonneg_left hs hp.le,
      mul_lt_mul_of_pos_right h' (show 0 < (e:ℤ) by omega)]
  have hnorm := g.norm
  rw [hd] at hnorm
  have hpos : 0 < (e:ℤ) := by omega
  have haa : g.a^2=1 := by
    have ht : g.a^2 < 4 := by
      apply lt_of_mul_lt_mul_left _ hpos.le
      linarith only [hnorm,hstrict,sq_nonneg g.P]
    have : g.a = 1 ∨ g.a = -1 := by
      by_contra! h
      rcases (show g.a ≤ -2 ∨ 2 ≤ g.a by omega) with h|h <;> nlinarith
    rcases this with h|h <;> rw [h] <;> norm_num
  rw [haa,mul_one] at hnorm
  have hm : g.A.toNat ∈ shortlist e := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by omega),decide_eq_true ?_⟩
    have hn' : 4*g.A.toNat^3=g.P.natAbs^2+27*e := by
      zify
      rw [Int.toNat_of_nonneg hp.le,sq_abs]
      exact hnorm
    have hsub : 4*g.A.toNat^3-27*e=g.P.natAbs^2 := by omega
    rw [hsub,Nat.sqrt_eq']
    exact ⟨by zify; rwa [Int.toNat_of_nonneg hp.le],hn'⟩
  exact ⟨haa,hm⟩

private theorem mod_three (g : Binary) : (3:ℤ) ∣ g.P-2*g.b := by
  have hc : (3:ℤ) ∣ g.b^3-g.b := by
    rw [show g.b^3-g.b=(g.b-1)*g.b*(g.b+1) by ring]
    rcases (show (3:ℤ) ∣ g.b-1 ∨ 3 ∣ g.b ∨ 3 ∣ g.b+1 by omega) with h|h|h
    · exact (h.mul_right _).mul_right _
    · exact (h.mul_left _).mul_right _
    · exact h.mul_left _
  obtain ⟨c,hc⟩ := hc
  refine ⟨2*c-3*g.a*g.b*g.c+9*g.a^2*g.d,?_⟩
  unfold P
  linear_combination 2*hc

private theorem primitive (f r : Binary) (hf : f.Valid) {u v : ℤ} (h : H r u v=f.C) :
    Odd u ∨ Odd v := by
  by_contra! hh
  obtain ⟨x,hx⟩ := even_iff_two_dvd.mp hh.1
  obtain ⟨y,hy⟩ := even_iff_two_dvd.mp hh.2
  have hd : (2:ℤ) ∣ f.C := by
    rw [← h,hx,hy]
    exact ⟨2*H r x y,by unfold H; ring⟩
  have hc := f.coprime_two hf.1 hf.2.1
  rw [Int.isCoprime_iff_nat_coprime] at hc
  have h2 := hc.eq_one_of_dvd (Int.natAbs_dvd_natAbs.mpr hd)
  exact (by decide : (2:ℤ).natAbs ≠ 1) h2

private theorem transport {f g : Binary} (r : Binary) (hf : f.Valid)
    {x y : ℤ} (hev : g.eval x y=f.d) (hH : H g x y=f.C)
    (ha : g.a^2=1) (hr : r.a=1) (hA : g.A=r.A)
    (hP : g.P=r.P ∨ g.P= -r.P) :
    ∃ u v : ℤ, (Odd u ∨ Odd v) ∧ r.eval u v=f.d ∧ H r u v=f.C := by
  obtain ⟨s,hs,hps⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧ g.P=s*r.P := by
    rcases hP with hp|hp
    · exact ⟨1,Or.inl rfl,by rw [hp,one_mul]⟩
    · exact ⟨-1,Or.inr rfl,by rw [hp,neg_one_mul]⟩
  have hd : (3:ℤ) ∣ g.b-s*r.b := by
    have h1 := mod_three g
    have h2 := mod_three r
    rcases hs with rfl|rfl <;> norm_num at hps ⊢ <;> omega
  obtain ⟨k,hk⟩ := hd
  let u := g.a*x+k*y
  let v := s*y
  have hz : 3*g.a*x+g.b*y=3*r.a*u+r.b*v := by
    unfold u v
    rw [hr]
    linear_combination y*hk
  have hh : H r u v=f.C := by
    rw [← hH]
    apply mul_left_cancel₀ (by decide : (9:ℤ) ≠ 0)
    have h1 := depressed_H g x y
    have h2 := depressed_H r u v
    rw [ha,mul_one,hA,hps,hz] at h1
    rw [hr,one_pow,mul_one] at h2
    rw [hr] at h1
    rw [h1,h2]
    unfold v
    rcases hs with rfl|rfl <;> ring
  refine ⟨u,v,primitive f r hf hh,?_,hh⟩
  rw [← hev]
  apply mul_left_cancel₀ (by decide : (27:ℤ) ≠ 0)
  have h1 := depressed_eval g x y
  have h2 := depressed_eval r u v
  rw [ha,mul_one,hA,hps,hz,hr] at h1
  rw [hr,one_pow,mul_one] at h2
  rw [h1,h2]
  unfold v
  rcases hs with rfl|rfl <;> ring

private theorem unique_form {f : Binary} (hf : f.Valid) (r : Binary) {e : ℕ}
    (he : 0 < e) (he' : e < 784 ∨ e=837) (hne : e ≠ 729)
    (hd : f.disc=e) (hr : r.a=1) (hrd : r.disc=e) (hra : 0 < r.A)
    (hl : shortlist e = [r.A.toNat]) :
    ∃ u v : ℤ, (Odd u ∨ Odd v) ∧ r.eval u v=f.d ∧ H r u v=f.C := by
  obtain ⟨u,v,s,t,hdet,hp,hs⟩ := f.reduce he hd
  let g := f.change u v s t
  have hg : g.disc=e := by rw [show g=f.change u v s t from rfl,change_disc,hdet,one_pow,one_mul,hd]
  obtain ⟨ha,hm⟩ := limits he he' hne hg (f.change_nonzero hf.2.2 hdet) hp hs
  rw [hl,List.mem_singleton] at hm
  have hk : g.A=r.A := by change 0 < g.A at hp; omega
  have heq : g.eval (-s) u=f.d := by
    unfold g
    rw [change_eval,show u * -s + s*u = 0 by ring,show v * -s+t*u = 1 by linarith only [hdet]]
    simp [eval]
  refine transport r hf heq (pull_H f u v s t hdet) ha hr hk ?_
  have h1 := g.norm
  have h2 := r.norm
  rw [ha,hg,hk] at h1
  rw [hr,hrd] at h2
  have hz : (g.P-r.P)*(g.P+r.P)=0 := by linarith only [h1,h2]
  rcases mul_eq_zero.mp hz with h|h <;> omega

theorem rep229 {f : Binary} (hf : f.Valid) (he : f.disc=229) :
    ∃ u v : ℤ, (Odd u ∨ Odd v) ∧ (Binary.mk 1 0 (-4) (-1)).eval u v=f.d ∧
      12*u^2+9*u*v+16*v^2=f.C := by
  simpa [H,A,B,C,sub_eq_add_neg] using
    unique_form (e:=229) hf ⟨1,0,-4,-1⟩ (by decide) (by decide) (by decide) he
      rfl (by decide) (by decide) (by decide +kernel)

theorem rep316 {f : Binary} (hf : f.Valid) (he : f.disc=316) :
    ∃ u v : ℤ, (Odd u ∨ Odd v) ∧ (Binary.mk 1 1 (-4) (-2)).eval u v=f.d ∧
      13*u^2+14*u*v+22*v^2=f.C := by
  simpa [H,A,B,C] using
    unique_form (e:=316) hf ⟨1,1,-4,-2⟩ (by decide) (by decide) (by decide) he
      rfl (by decide) (by decide) (by decide +kernel)

theorem rep469 {f : Binary} (hf : f.Valid) (he : f.disc=469) :
    ∃ u v : ℤ, (Odd u ∨ Odd v) ∧ (Binary.mk 1 1 (-5) (-4)).eval u v=f.d ∧
      16*u^2+31*u*v+37*v^2=f.C := by
  simpa [H,A,B,C,sub_eq_add_neg] using
    unique_form (e:=469) hf ⟨1,1,-5,-4⟩ (by decide) (by decide) (by decide) he
      rfl (by decide) (by decide) (by decide +kernel)

theorem rep568 {f : Binary} (hf : f.Valid) (he : f.disc=568) :
    ∃ u v : ℤ, (Odd u ∨ Odd v) ∧ (Binary.mk 1 1 (-6) 2).eval u v=f.d ∧
      19*u^2-24*u*v+30*v^2=f.C := by
  simpa [H,A,B,C,sub_eq_add_neg] using
    unique_form (e:=568) hf ⟨1,1,-6,2⟩ (by decide) (by decide) (by decide) he
      rfl (by decide) (by decide) (by decide +kernel)

theorem rep592 {f : Binary} (hf : f.Valid) (he : f.disc=592) :
    ∃ u v : ℤ, (Odd u ∨ Odd v) ∧ (Binary.mk 1 1 (-5) (-1)).eval u v=f.d ∧
      16*u^2+4*u*v+28*v^2=f.C := by
  simpa [H,A,B,C,sub_eq_add_neg] using
    unique_form (e:=592) hf ⟨1,1,-5,-1⟩ (by decide) (by decide) (by decide) he
      rfl (by decide) (by decide) (by decide +kernel)

theorem rep621 {f : Binary} (hf : f.Valid) (he : f.disc=621) :
    ∃ u v : ℤ, (Odd u ∨ Odd v) ∧ (Binary.mk 1 0 (-6) 3).eval u v=f.d ∧
      18*u^2-27*u*v+36*v^2=f.C := by
  simpa [H,A,B,C,sub_eq_add_neg] using
    unique_form (e:=621) hf ⟨1,0,-6,3⟩ (by decide) (by decide) (by decide) he
      rfl (by decide) (by decide) (by decide +kernel)

theorem rep733 {f : Binary} (hf : f.Valid) (he : f.disc=733) :
    ∃ u v : ℤ, (Odd u ∨ Odd v) ∧ (Binary.mk 1 1 (-7) (-8)).eval u v=f.d ∧
      22*u^2+65*u*v+73*v^2=f.C := by
  simpa [H,A,B,C,sub_eq_add_neg] using
    unique_form (e:=733) hf ⟨1,1,-7,-8⟩ (by decide) (by decide) (by decide) he
      rfl (by decide) (by decide) (by decide +kernel)

theorem rep837 {f : Binary} (hf : f.Valid) (he : f.disc=837) :
    ∃ u v : ℤ, (Odd u ∨ Odd v) ∧ (Binary.mk 1 0 (-6) 1).eval u v=f.d ∧
      18*u^2-9*u*v+36*v^2=f.C := by
  simpa [H,A,B,C,sub_eq_add_neg] using
    unique_form (e:=837) hf ⟨1,0,-6,1⟩ (by decide) (by decide) (by decide) he
      rfl (by decide) (by decide) (by decide +kernel)

end Erdos699I3.Hessian.Binary
