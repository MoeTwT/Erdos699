module

public import Erdos699.CubicRepresentatives
import all Erdos699.CubicRepresentatives

/-!
# A monic representative of discriminant 1304

Both shortest directions have leading coefficient of absolute value two.
The depressed cubic determines the required shear modulo six. Each of
the resulting forms is then transported to the same monic model, with
the Hessian evaluated at the very same vector.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Binary

private def shortPairs (e : ℕ) : List (ℕ × ℕ) :=
  ((List.range 38).flatMap (fun k => [1,2].map (fun a => (k,a)))).filter fun (k,a) =>
    decide (4*k^3=(4*k^3-27*e*a^2).sqrt^2+27*e*a^2)

private theorem reducedPairs {f : Binary} {e : ℕ} (hf : f.Valid) (hd : f.disc=e)
    (hl : 1304 ≤ e) (hu : e ≤ 1384) :
    ∃ (g : Binary) (x y : ℤ), g.disc=e ∧ g.eval x y=f.d ∧ H g x y=f.C ∧
      (g.A.toNat,g.a.natAbs) ∈ shortPairs e := by
  obtain ⟨u,v,s,t,hdet,hp,hs⟩ := f.reduce (e:=e) (by omega) hd
  let g := f.change u v s t
  have hg : g.disc=e := by simp [g,change_disc,hdet,hd]
  have hn : g.Nonzero := f.change_nonzero hf.2.2 hdet
  have ha : g.a ≠ 0 := by simpa [eval] using hn 1 0 (Or.inl one_ne_zero)
  change 0 < g.A at hp
  change g.A^2 ≤ (e:ℤ) at hs
  have hu' : g.A ≤ 37 := by
    by_contra! h
    have := pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 38) (show (38:ℤ) ≤ g.A by omega) 2
    omega
  have hh := g.norm
  rw [hg] at hh
  have h3 := pow_le_pow_left₀ hp.le hu' 3
  have h2 : -2 ≤ g.a ∧ g.a ≤ 2 := by
    have h9 : g.a^2 < 9 := by
      by_contra! h
      have he := mul_le_mul (show (1304:ℤ) ≤ e by omega) h (by norm_num) (by positivity)
      linarith only [he,h3,hh,sq_nonneg g.P]
    constructor <;> by_contra! h
    · nlinarith only [show g.a ≤ -3 by omega,h9]
    · nlinarith only [show 3 ≤ g.a by omega,h9]
  have he : 4*g.A.toNat^3=g.P.natAbs^2+27*e*g.a.natAbs^2 := by
    zify
    rw [Int.toNat_of_nonneg hp.le,sq_abs,sq_abs]
    exact hh
  have heq : g.eval (-s) u=f.d := by
    unfold g
    rw [change_eval,show u * -s + s*u = 0 by ring,show v * -s+t*u = 1 by linarith only [hdet]]
    simp [eval]
  refine ⟨g,-s,u,hg,heq,pull_H f u v s t hdet,?_⟩
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨_,List.mem_range.mpr (by omega),List.mem_map.mpr
      ⟨_,by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega,rfl⟩⟩,?_⟩
  dsimp only
  apply decide_eq_true
  rw [show 4*g.A.toNat^3-27*e*g.a.natAbs^2=g.P.natAbs^2 by omega,Nat.sqrt_eq']
  exact he

private theorem signP {g r : Binary} (hd : g.disc=r.disc)
    (ha : g.a^2=r.a^2) (hA : g.A=r.A) : g.P=r.P ∨ g.P= -r.P := by
  have h := g.norm
  rw [hd,ha,hA] at h
  have hh : (g.P-r.P)*(g.P+r.P)=0 := by linarith only [h,r.norm]
  rcases mul_eq_zero.mp hh with hh|hh <;> omega

private theorem transportTwo {g : Binary} (r : Binary) (x y : ℤ)
    (ha : g.a^2=4) (hr : r.a=2) (hd : g.disc=r.disc) (hA : g.A=r.A) :
    ∃ u v : ℤ, r.eval u v=g.eval x y ∧ H r u v=H g x y := by
  have hP := signP hd (show g.a^2=r.a^2 by rw [hr,ha]; norm_num) hA
  obtain ⟨s,hs,hps⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧ g.P=s*r.P := by
    rcases hP with h|h
    · exact ⟨1,Or.inl rfl,by rw [h,one_mul]⟩
    · exact ⟨-1,Or.inr rfl,by rw [h,neg_one_mul]⟩
  have ha' : (g.a-2)*(g.a+2)=0 := by linarith only [ha]
  obtain ⟨t,ht⟩ : (2:ℤ) ∣ g.a := by rcases mul_eq_zero.mp ha' with h|h <;> omega
  have hb : (2:ℤ) ∣ g.b-r.b := by
    apply Int.prime_two.dvd_of_dvd_pow (n:=2)
    refine ⟨3*(t*g.c-r.c)-r.b*(g.b-r.b),?_⟩
    have h := hA
    unfold A at h
    rw [ht,hr] at h
    linear_combination h
  have h6 : (6:ℤ) ∣ g.b-s*r.b := by
    have h1 := mod_three g
    have h2 := mod_three r
    rcases hs with rfl|rfl <;> norm_num at hps ⊢ <;> omega
  obtain ⟨k,hk⟩ := h6
  let u := t*x+k*y
  let v := s*y
  have hz : 3*g.a*x+g.b*y=3*r.a*u+r.b*v := by
    unfold u v
    rw [hr]
    linear_combination 3*x*ht+y*hk
  refine ⟨u,v,?_,?_⟩
  · have h1 := depressed_eval g x y
    have h2 := depressed_eval r u v
    rw [ha,hA,hps,hz,hr] at h1
    rw [hr] at h2
    unfold v at h1 h2 ⊢
    rcases hs with rfl|rfl <;> linarith only [h1,h2]
  · have h1 := depressed_H g x y
    have h2 := depressed_H r u v
    rw [ha,hA,hps,hz,hr] at h1
    rw [hr] at h2
    unfold v at h1 h2 ⊢
    rcases hs with rfl|rfl <;> linarith only [h1,h2]

private theorem pairs1304 : shortPairs 1304 = [(33,2),(34,2)] := by decide +kernel

theorem rep1304 {f : Binary} (hf : f.Valid) (hd : f.disc=1304) :
    ∃ x y : ℤ, x^3-8*x^2*y-9*x*y^2-2*y^3=f.d ∧ 91*x^2+90*x*y+33*y^2=f.C := by
  obtain ⟨g,x,y,hg,heq,hH,ht⟩ := reducedPairs (e:=1304) hf hd (by decide) (by decide)
  rw [pairs1304] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ht
  have ha : g.a^2=4 := by
    rcases (show g.a=2 ∨ g.a= -2 by omega) with h|h <;> rw [h] <;> decide
  rcases ht with h|h
  · let r : Binary := ⟨2,3,-4,-2⟩
    obtain ⟨u,v,h1,h2⟩ := transportTwo r x y ha rfl (hg.trans (by unfold r; decide))
      ((show g.A=33 by omega).trans (by unfold r; decide))
    refine ⟨-v,v-u,?_,?_⟩
    · rw [← heq,← h1]
      simp only [r,eval]
      ring
    rw [← hH,← h2]
    simp only [r,H,A,B,C]
    ring
  · let r : Binary := ⟨2,2,-5,-3⟩
    obtain ⟨u,v,h1,h2⟩ := transportTwo r x y ha rfl (hg.trans (by unfold r; decide))
      ((show g.A=34 by omega).trans (by unfold r; decide))
    refine ⟨u+v,-u-2*v,?_,?_⟩
    · rw [← heq,← h1]
      simp only [r,eval]
      ring
    rw [← hH,← h2]
    simp only [r,H,A,B,C]
    ring

end Erdos699I3.Hessian.Binary
