module

public import Erdos699.CubicHessianOnePrime
public import Erdos699.CubicHessianMinimum568

/-!
# The remaining low discriminants of a binary cubic

Enumerate directions only after bounding their two positive parameters
by the Hessian norm identity. In particular, a discriminant below 1016
divisible by eight leaves only 568 once the content and prime conditions
have been checked.
-/

@[expose] public section
namespace Erdos699I3.Hessian

private def nextTest (e : ℕ) : Bool :=
  decide (e%4=0 ∨ e%4=1) &&
  (List.range 32).any fun k => [1,2].any fun a =>
    let r := 4*k^3-27*e*a^2
    let p := r.sqrt
    decide (k^2 ≤ e ∧ 0 < r ∧ p^2 = r ∧ (3 ∣ k → 27 ∣ p) ∧ (e%8=1 → 2 ∣ a) ∧
      2^3+p ≠ 3*k*2 ∧ 3^3+p ≠ 3*k*3 ∧ 7^3 ≠ 3*k*7+p)

private theorem Witness.next {e : ℕ} (w : Witness e) (hl : 568 ≤ e) (hu : e < 1016)
    (hm : e%4=0 ∨ e%4=1) : nextTest e = true := by
  obtain ⟨k,a,p,_,ha,hp,hke,heq,h3,h8,hr⟩ := w
  have hkl : k < 32 := by
    by_contra! ht
    have := Nat.pow_le_pow_left ht 2
    omega
  have hal : 27*a^2 < 4*k := by
    apply Nat.lt_of_mul_lt_mul_left (a := e)
    have := Nat.mul_le_mul_left k hke
    nlinarith only [this,heq,pow_pos hp 2]
  have ha' : a < 3 := by
    by_contra! ht
    have := Nat.pow_le_pow_left ht 2
    omega
  have hr' : 4*k^3-27*e*a^2=p^2 := by omega
  rw [nextTest,Bool.and_eq_true]
  refine ⟨decide_eq_true hm,List.any_eq_true.mpr ⟨k,List.mem_range.mpr hkl,
    List.any_eq_true.mpr ⟨a,by simp; omega,?_⟩⟩⟩
  dsimp only
  apply decide_eq_true
  rw [hr',Nat.sqrt_eq']
  exact ⟨hke,pow_pos hp 2,rfl,h3,h8,(hr 2).1,(hr 3).1,(hr 7).2⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32000 in
private theorem nextList : ((List.range 448).map (568+·)).filter nextTest =
    [568,592,621,733,756,784,788,813,837,892,900,916,940,961,973] := by decide +kernel

theorem Witness.four_range {e : ℕ} (w : Witness e) (hl : 568 ≤ e) (hm : e%8=4) :
    756 ≤ e ∧ (e%16=12 → 892 ≤ e) := by
  by_cases hu : e < 1016
  · have hh : e ∈ ((List.range 448).map (568+·)).filter nextTest := List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨e-568,List.mem_range.mpr (by omega),by omega⟩,w.next hl hu (by omega)⟩
    rw [nextList] at hh
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    omega
  omega

theorem Binary.next_list (f : Binary) {a e : ℕ} (hv : f.Valid)
    (ht : f.d=-(2^a:ℤ)) (hd : f.disc=e) (w : Witness e) (hl : 568 ≤ e) (hu : e < 1016)
    (hm : e%8=0 ∨ e%8=1 ∨ e%8=5) (h8 : f.C%8=1) :
    e=568 ∨ e=621 ∨ e=733 ∨ e=813 ∨ e=837 ∨ e=961 ∨ e=973 := by
  have hh : e ∈ ((List.range 448).map (568+·)).filter nextTest := List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨e-568,List.mem_range.mpr (by omega),by omega⟩,w.next hl hu (by omega)⟩
  rw [nextList] at hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  have h592 : e ≠ 592 := by
    intro h
    obtain ⟨x,y,-,-,hz⟩ := rep592 hv (by rw [hd,h]; rfl)
    have h4 : (4:ℤ) ∣ f.C := ⟨4*x^2+x*y+7*y^2,by linarith only [hz]⟩
    omega
  have h784 : e ≠ 784 := by
    intro h
    have h1 := f.one_prime (h:=4) (p:=7) (s:=2) (w:=1)
      (by decide) (by decide) hv ht (by rw [hd,h]; rfl) odd_one (by decide) (by decide)
    have := h1.1
    omega
  omega

end Erdos699I3.Hessian
