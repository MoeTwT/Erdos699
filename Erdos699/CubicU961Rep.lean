module

public import Erdos699.CubicRepresentatives
import all Erdos699.CubicRepresentatives

/-!
# A representative of the split cubic order of discriminant 961

All values are even. The shortest Hessian direction therefore has leading
coefficient ±2. The depressed equation determines the form and its Hessian
in the same basis. A cyclic change of variables puts the second coordinate
in 2ℤ, so that division of the form by two gives an integral norm.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Binary

private theorem short_961 {g : Binary} (hd : g.disc=961) (hn : g.Nonzero)
    (hp : 0 < g.A) (hs : g.A^2 ≤ 961) (he : (2:ℤ) ∣ g.a) :
    g.a^2=4 ∧ g.A=31 ∧ (g.P= -124 ∨ g.P=124) := by
  have ha : g.a ≠ 0 := by simpa [eval] using hn 1 0 (Or.inl one_ne_zero)
  have hu : g.A ≤ 31 := by
    by_contra! h
    nlinarith only [hs,show 32 ≤ g.A by omega]
  have hnorm := g.norm
  rw [hd] at hnorm
  have h3 := pow_le_pow_left₀ hp.le hu 3
  have h2 : -2 ≤ g.a ∧ g.a ≤ 2 := by
    constructor <;> by_contra! h
    · nlinarith only [show g.a ≤ -3 by omega,h3,hnorm,sq_nonneg g.P]
    · nlinarith only [show 3 ≤ g.a by omega,h3,hnorm,sq_nonneg g.P]
  have haa : g.a^2=4 := by
    rcases (show g.a=2 ∨ g.a= -2 by omega) with h|h <;> rw [h] <;> decide
  rw [haa] at hnorm
  have hl : 30 ≤ g.A := by
    by_contra! h
    have := pow_le_pow_left₀ hp.le (show g.A ≤ 29 by omega) 3
    linarith only [this,hnorm,sq_nonneg g.P]
  have hA : g.A=31 := by
    by_contra! h
    rw [show g.A=30 by omega] at hnorm
    rcases (show g.P ≤ -65 ∨ (-64 ≤ g.P ∧ g.P ≤ 64) ∨ 65 ≤ g.P by omega) with h|h|h
    · nlinarith only [h,hnorm]
    · nlinarith only [h.1,h.2,hnorm]
    · nlinarith only [h,hnorm]
  rw [hA] at hnorm
  have hh : (g.P+124)*(g.P-124)=0 := by linarith only [hnorm]
  exact ⟨haa,hA,by rcases mul_eq_zero.mp hh with h|h <;> omega⟩

private def rep : Binary := ⟨2,1,-5,-2⟩

private theorem transport_961 {f g : Binary} (hf : f.Valid)
    {x y : ℤ} (hev : g.eval x y=f.d) (hh : H g x y=f.C)
    (ha : g.a^2=4) (hA : g.A=31) (hP : g.P= -124 ∨ g.P=124) :
    ∃ u v : ℤ, (Odd u ∨ Odd v) ∧ rep.eval u v=f.d ∧ H rep u v=f.C := by
  obtain ⟨s,hs,hps⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧ g.P= -124*s := by
    rcases hP with h|h
    · exact ⟨1,Or.inl rfl,by omega⟩
    · exact ⟨-1,Or.inr rfl,by omega⟩
  have ha' : (g.a-2)*(g.a+2)=0 := by linarith only [ha]
  obtain ⟨t,ht⟩ : (2:ℤ) ∣ g.a := by rcases mul_eq_zero.mp ha' with h|h <;> omega
  have hb : (2:ℤ) ∣ g.b-1 := by
    have hb' : g.b^2=31+6*(t*g.c) := by
      unfold A at hA
      rw [ht] at hA
      linarith only [hA]
    by_contra h
    obtain ⟨u,hu⟩ : (2:ℤ) ∣ g.b := by omega
    rw [hu] at hb'
    have : 4*u^2=31+6*(t*g.c) := by linarith only [hb']
    omega
  have hd : (6:ℤ) ∣ g.b-s := by
    have := mod_three g
    rcases hs with h|h <;> omega
  obtain ⟨k,hk⟩ := hd
  let u := t*x+k*y
  let v := s*y
  have hz : 3*g.a*x+g.b*y=6*u+v := by
    unfold u v
    linear_combination 3*x*ht + y*hk
  have hH : H rep u v=f.C := by
    have h := depressed_H g x y
    rw [ha,hA,hps,hz,hh] at h
    simp only [rep,H,A,B,C] at h ⊢
    unfold v at h ⊢
    rcases hs with rfl|rfl <;> linarith only [h]
  refine ⟨u,v,primitive f rep hf hH,?_,hH⟩
  have h := depressed_eval g x y
  rw [ha,hA,hps,hz,hev] at h
  simp only [rep,eval]
  unfold v at h ⊢
  rcases hs with rfl|rfl <;> linarith only [h]

private theorem rotate_961 (x y : ℤ) (ho : Odd x ∨ Odd y) :
    ∃ u v : ℤ, Odd u ∧ rep.eval u (2*v)=rep.eval x y ∧ H rep u (2*v)=H rep x y := by
  simp only [Int.odd_iff] at ho
  by_cases h : (2:ℤ) ∣ y
  · obtain ⟨w,hw⟩ := h
    exact ⟨x,w,Int.odd_iff.mpr (by omega),by rw [hw],by rw [hw]⟩
  by_cases hx : (2:ℤ) ∣ x
  · obtain ⟨w,hw⟩ := hx
    refine ⟨-x-y,w,Int.odd_iff.mpr (by omega),?_,?_⟩ <;>
      rw [← hw] <;> simp only [rep,eval,H,A,B,C] <;> ring
  obtain ⟨w,hw⟩ : (2:ℤ) ∣ -x-y := by omega
  refine ⟨y,w,Int.odd_iff.mpr (by omega),?_,?_⟩ <;>
    rw [← hw] <;> simp only [rep,eval,H,A,B,C] <;> ring

theorem rep961 {f : Binary} (hf : f.Valid) (he : f.disc=961) :
    ∃ x y : ℤ, Odd x ∧ 2*x^3+2*x^2*y-20*x*y^2-16*y^3=f.d ∧
      31*(x^2+2*x*y+4*y^2)=f.C := by
  obtain ⟨u,v,s,t,hdet,hp,hs⟩ := f.reduce (e:=961) (by decide) he
  let g := f.change u v s t
  have hd : g.disc=961 := by simp [g,change_disc,hdet,he]
  have he2 : (2:ℤ) ∣ g.a := f.even_eval (e:=961) he hf.1 hf.2.1 (by decide) u v
  obtain ⟨ha,hA,hP⟩ := short_961 hd (f.change_nonzero hf.2.2 hdet) hp hs he2
  have hv : g.eval (-s) u=f.d := by
    unfold g
    rw [change_eval,show u * -s + s*u = 0 by ring,show v * -s+t*u = 1 by linarith only [hdet]]
    simp [eval]
  obtain ⟨w,z,ho,hw,hz⟩ := transport_961 hf hv (pull_H f u v s t hdet) ha hA hP
  obtain ⟨x,y,hx,he',hH⟩ := rotate_961 w z ho
  refine ⟨x,y,hx,?_,?_⟩
  · rw [← hw,← he']
    simp only [rep,eval]
    ring
  · rw [← hz,← hH]
    simp only [rep,H,A,B,C]
    ring

end Erdos699I3.Hessian.Binary
