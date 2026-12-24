module

public import Erdos699.CubicRepresentatives
import all Erdos699.CubicRepresentatives

/-!
# A single representative of discriminant 1944

In the reduced Hessian direction the two positive parameters are at
most 44 and 2. The norm identity fixes both of them. The transformation
keeps the value of the cubic and Hessian in the original direction.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Binary

private def shortTest (k a : ℕ) : Bool :=
  decide (4*k^3=(4*k^3-27*1944*a^2).sqrt^2+27*1944*a^2)

private theorem unique :
    (((List.range 45).flatMap (fun k => [1,2].map (fun a => (k,a)))).filter
      (fun t => shortTest t.1 t.2)) = [(27,1)] := by
  decide +kernel

private theorem short1944 {g : Binary} (hd : g.disc=1944) (hn : g.Nonzero)
    (hp : 0 < g.A) (hs : g.A^2 ≤ 1944) : g.a^2=1 ∧ g.A=27 := by
  have ha : g.a ≠ 0 := by simpa [eval] using hn 1 0 (Or.inl one_ne_zero)
  have hu : g.A ≤ 44 := by
    by_contra! h
    have := pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 45) (show (45:ℤ) ≤ g.A by omega) 2
    omega
  have hh := g.norm
  rw [hd] at hh
  have h3 := pow_le_pow_left₀ hp.le hu 3
  have h2 : -2 ≤ g.a ∧ g.a ≤ 2 := by
    constructor <;> by_contra! h
    · nlinarith only [show g.a ≤ -3 by omega,h3,hh,sq_nonneg g.P]
    · nlinarith only [show 3 ≤ g.a by omega,h3,hh,sq_nonneg g.P]
  have he : 4*g.A.toNat^3=g.P.natAbs^2+27*1944*g.a.natAbs^2 := by
    zify
    rw [Int.toNat_of_nonneg hp.le,sq_abs,sq_abs]
    exact hh
  have ht : shortTest g.A.toNat g.a.natAbs = true := by
    unfold shortTest
    apply decide_eq_true
    rw [show 4*g.A.toNat^3-27*1944*g.a.natAbs^2=g.P.natAbs^2 by omega,Nat.sqrt_eq']
    exact he
  have hm : (g.A.toNat,g.a.natAbs) ∈
      (((List.range 45).flatMap (fun k => [1,2].map (fun a => (k,a)))).filter
        (fun t => shortTest t.1 t.2)) :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr
      ⟨_,List.mem_range.mpr (by omega),List.mem_map.mpr
        ⟨_,by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega,rfl⟩⟩,ht⟩
  rw [unique,List.mem_singleton,Prod.mk.injEq] at hm
  exact ⟨by rcases (show g.a=1 ∨ g.a= -1 by omega) with h|h <;> rw [h] <;> decide,by omega⟩

private def model1944 : Binary := ⟨1,0,-9,6⟩

theorem rep1944 {f : Binary} (hf : f.Valid) (hd : f.disc=1944) :
    ∃ x y : ℤ, x^3-9*x*y^2+6*y^3=f.d ∧ Odd (-x+y+0) ∧ 27*x^2-54*x*y+81*y^2=f.C := by
  obtain ⟨u,v,s,t,hdet,hp,hs⟩ := f.reduce (e:=1944) (by decide) hd
  let g := f.change u v s t
  have hg : g.disc=1944 := by simp [g,change_disc,hdet,hd]
  obtain ⟨ha,hA⟩ := short1944 hg (f.change_nonzero hf.2.2 hdet) hp hs
  have heq : g.eval (-s) u=f.d := by
    unfold g
    rw [change_eval,show u * -s + s*u = 0 by ring,show v * -s+t*u = 1 by linarith only [hdet]]
    simp [eval]
  have hv : g.P=model1944.P ∨ g.P= -model1944.P := by
    have h := g.norm
    rw [hg,hA,ha] at h
    have hh : (g.P-162)*(g.P+162)=0 := by linarith only [h]
    rw [show model1944.P=162 by decide]
    rcases mul_eq_zero.mp hh with h|h <;> omega
  obtain ⟨x,y,-,hx,hy⟩ := transport model1944 hf heq (pull_H f u v s t hdet) ha rfl
    (hA.trans (by decide)) hv
  refine ⟨x,y,?_,?_⟩
  · rw [← hx]
    simp only [model1944,eval]
    ring
  have hh : 27*x^2-54*x*y+81*y^2=f.C := by
    rw [← hy]
    simp only [model1944,H,A,B,C]
    ring
  refine ⟨?_,hh⟩
  rw [Int.odd_iff]
  have ho : Odd f.C := by
    have h := f.coprime_two hf.1 hf.2.1
    rw [Int.isCoprime_iff_nat_coprime] at h
    have := Nat.coprime_two_left.mp h
    rw [Nat.odd_iff] at this
    rw [Int.odd_iff]
    omega
  have hx2 : (2:ℤ) ∣ x^2-x := by
    rcases (show (2:ℤ) ∣ x ∨ 2 ∣ x-1 by omega) with h|h
    · rw [sq]; exact dvd_sub (h.mul_right _) h
    rw [show x^2-x=x*(x-1) by ring]
    exact h.mul_left _
  have hy2 : (2:ℤ) ∣ y^2-y := by
    rcases (show (2:ℤ) ∣ y ∨ 2 ∣ y-1 by omega) with h|h
    · rw [sq]; exact dvd_sub (h.mul_right _) h
    rw [show y^2-y=y*(y-1) by ring]
    exact h.mul_left _
  rw [Int.odd_iff] at ho
  rw [show 54*x*y=54*(x*y) by ring] at hh
  omega

end Erdos699I3.Hessian.Binary
