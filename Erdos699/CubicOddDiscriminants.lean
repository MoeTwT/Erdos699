module

public import Erdos699.CubicHessianNext
import all Erdos699.CubicHessian

/-!
# Odd discriminants after the first unit obstructions

An extra parity condition on the *same* shortest vector rules out two
spurious solutions of 4A³=P²+27ea². If A and a are even, so is b, and
the formula for P then forces 4 to divide it.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Binary

private theorem parity (g : Binary) (ha : (2:ℤ) ∣ g.a) (hk : (2:ℤ) ∣ g.A) :
    (4:ℤ) ∣ g.P := by
  have hb : (2:ℤ) ∣ g.b^2 := by
    rw [show g.b^2=g.A+3*g.a*g.c by unfold A; ring]
    exact dvd_add hk ((ha.mul_left 3).mul_right g.c)
  obtain ⟨s,hs⟩ := Int.prime_two.dvd_of_dvd_pow hb
  obtain ⟨r,hr⟩ := ha
  refine ⟨4*s^3-9*r*s*g.c+27*r^2*g.d,?_⟩
  unfold P
  rw [hs,hr]
  ring

private def oddTest (e : ℕ) : Bool :=
  decide (e%8=1 ∨ (e%16=5 ∧ 1016 ≤ e ∧ e<1509)) &&
  (List.range 43).any fun k => [1,2].any fun a =>
    let t := 4*k^3-27*e*a^2
    let p := t.sqrt
    decide (k^2 ≤ e ∧ 0 < t ∧ p^2 = t ∧ (3 ∣ k → 27 ∣ p) ∧ (e%8=1 → 2 ∣ a) ∧
      (2 ∣ a → 2 ∣ k → 4 ∣ p) ∧ 1^3+p ≠ 3*k*1 ∧ 7^3+p ≠ 3*k*7)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 48000 in
private theorem oddList : ((List.range 888).map (961+·)).filter oddTest = [961] := by
  decide +kernel

private theorem pass {e k a p : ℕ} (hl : 961 ≤ e) (hu : e < 1849)
    (hm : e%8=1 ∨ (e%16=5 ∧ 1016 ≤ e ∧ e<1509))
    (ha : 0 < a) (hp : 0 < p) (hs : k^2 ≤ e) (he : 4*k^3=p^2+27*e*a^2)
    (h3 : 3 ∣ k → 27 ∣ p) (h8 : e%8=1 → 2 ∣ a)
    (h4 : 2 ∣ a → 2 ∣ k → 4 ∣ p) (hz : ∀ z : ℕ, z^3+p ≠ 3*k*z) :
    e=961 := by
  have hkl : k < 43 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hal : 27*a^2 < 4*k := by
    apply Nat.lt_of_mul_lt_mul_left (a := e)
    nlinarith only [Nat.mul_le_mul_left k hs,he,pow_pos hp 2]
  have ha' : a < 3 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have ht : 4*k^3-27*e*a^2=p^2 := by omega
  have hp' : oddTest e=true := by
    rw [oddTest,Bool.and_eq_true]
    refine ⟨decide_eq_true hm,List.any_eq_true.mpr ⟨k,List.mem_range.mpr hkl,
      List.any_eq_true.mpr ⟨a,by simp; omega,?_⟩⟩⟩
    dsimp only
    apply decide_eq_true
    rw [ht,Nat.sqrt_eq']
    exact ⟨hs,pow_pos hp 2,rfl,h3,h8,h4,hz 1,hz 7⟩
  have hh : e ∈ ((List.range 888).map (961+·)).filter oddTest := List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨e-961,List.mem_range.mpr (by omega),by omega⟩,hp'⟩
  rwa [oddList,List.mem_singleton] at hh

private theorem test_form (f : Binary) {e : ℕ} (hv : f.Valid) (hd : f.disc=e)
    (hl : 961 ≤ e) (hu : e < 1849) (hm : e%8=1 ∨ (e%16=5 ∧ 1016 ≤ e ∧ e<1509)) :
    e=961 := by
  obtain ⟨u,v,s,t,hu',hk,hk2⟩ := f.reduce (by omega : 0 < e) hd
  let g := f.change u v s t
  have hgi : g.Nonzero := f.change_nonzero hv.2.2 hu'
  have hgd : g.disc=e := by simp [g,change_disc,hu',hd]
  have hga : g.a ≠ 0 := by simpa [eval] using hgi 1 0 (Or.inl one_ne_zero)
  have hgp : g.P ≠ 0 := by simpa using g.depressed hgi 0
  have heq := g.norm
  rw [hgd] at heq
  change 0 < g.A at hk
  change g.A^2 ≤ (e:ℤ) at hk2
  refine pass (k:=g.A.toNat) (a:=g.a.natAbs) (p:=g.P.natAbs)
    hl hu hm (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · zify
    rwa [Int.toNat_of_nonneg hk.le]
  · zify
    rw [Int.toNat_of_nonneg hk.le,sq_abs,sq_abs]
    exact heq
  · intro h
    exact Int.natAbs_dvd_natAbs.mpr (g.three (by omega))
  · intro h
    exact Int.natAbs_dvd_natAbs.mpr (f.even_eval hd hv.1 hv.2.1 h u v)
  · intro h1 h2
    exact Int.natAbs_dvd_natAbs.mpr (parity g (by omega) (by omega))
  · intro z h
    have hp := g.depressed hgi z
    have hn := g.depressed hgi (-z)
    zify at h
    rw [Int.toNat_of_nonneg hk.le] at h
    rcases le_total 0 g.P with hs|hs
    · rw [abs_of_nonneg hs] at h
      exact hp (by linarith only [h])
    · rw [abs_of_nonpos hs] at h
      exact hn (by linarith only [h])

theorem split_gap (f : Binary) {e : ℕ} (hv : f.Valid) (hd : f.disc=e)
    (he : 0 < e) (hm : e%8=1) (hne : e ≠ 961) : 1849 ≤ e := by
  have hl := (f.witness he hd hv.1 hv.2.1 hv.2.2).split_bound hm
  by_contra! hu
  exact hne (f.test_form hv hd hl hu (Or.inl hm))

theorem odd_gap (f : Binary) {e : ℕ} (hv : f.Valid) (hd : f.disc=e)
    (hl : 1016 ≤ e) (hm : e%16=5) : 1509 ≤ e := by
  by_contra! hu
  have := f.test_form hv hd (by omega) (by omega) (Or.inr ⟨hm,hl,hu⟩)
  omega

end Erdos699I3.Hessian.Binary
