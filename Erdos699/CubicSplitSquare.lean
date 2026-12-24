module

public import Erdos699.CubicU961Exclude

/-!
# A stronger bound for the original split discriminant

The square condition at two forces the split discriminant to be one
modulo sixteen. The short direction then leaves just 961 below 3969.
This test uses the original discriminant, before removing factors of four.
-/

@[expose] public section
namespace Erdos699I3.Hessian

theorem split_mod_sixteen {e : ℕ} {z q : ℤ} (hm : e%8=1) (hz : z%8=1)
    (hq : (64:ℤ) ∣ z*(z^2+3*(e:ℤ))-q^2) : e%16=1 := by
  by_contra h
  obtain ⟨t,ht⟩ : (8:ℤ) ∣ z-1 := by omega
  obtain ⟨r,hr⟩ : (16:ℤ) ∣ (e:ℤ)-9 := by omega
  have h16 : (16:ℤ) ∣ z*(z^2+3*(e:ℤ))-12 := by
    rw [show z=1+8*t by omega,show (e:ℤ)=9+16*r by omega]
    exact ⟨32*t^3+12*t^2+15*t+24*r*t+3*r+1,by ring⟩
  have hne : q^2%16 ≠ 12 := by
    rw [sq,Int.mul_emod]
    have := Int.emod_nonneg q (by decide : (16:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos q (by decide : (0:ℤ) < 16)
    interval_cases q%16 <;> decide
  omega

private def splitSquare (e : ℕ) : Bool :=
  (List.range 63).any fun k =>
    let r := 4*k^3-27*e*2^2
    let p := r.sqrt
    decide (k^2 ≤ e ∧ 0 < r ∧ p^2=r ∧ (3 ∣ k → 27 ∣ p) ∧
      1^3+p ≠ 3*k*1 ∧ 3^3+p ≠ 3*k*3)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
private theorem splitSquareList :
    ((List.range 188).map (fun i => 961+16*i)).filter splitSquare = [961] := by
  decide +kernel

private theorem split_short {e : ℕ} (w : Witness e) (hm : e%16=1) (hu : e < 3969) :
    e=961 := by
  have hm8 : e%8=1 := by omega
  have hl := w.split_bound hm8
  obtain ⟨k,a,p,_,ha,hp,hke,heq,h3,h8,hr⟩ := w
  have hk : k < 63 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hal : 27*a^2 < 4*k := by
    apply Nat.lt_of_mul_lt_mul_left (a := e)
    nlinarith only [Nat.mul_le_mul_left k hke,heq,pow_pos hp 2]
  have ha2 : a = 2 := by
    have := h8 hm8
    by_contra! h
    have := Nat.pow_le_pow_left (show 4 ≤ a by omega) 2
    omega
  subst a
  have hr' : 4*k^3-27*e*2^2=p^2 := by omega
  have hpass : splitSquare e = true := by
    refine List.any_eq_true.mpr ⟨k,List.mem_range.mpr hk,?_⟩
    dsimp only
    apply decide_eq_true
    rw [hr',Nat.sqrt_eq']
    exact ⟨hke,pow_pos hp 2,rfl,h3,(hr 1).1,(hr 3).1⟩
  have hmem : e ∈ ((List.range 188).map (fun i => 961+16*i)).filter splitSquare :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(e-961)/16,List.mem_range.mpr (by omega),
      by omega⟩,hpass⟩
  rw [splitSquareList] at hmem
  exact List.mem_singleton.mp hmem

theorem Binary.original_split (f : Binary) {a e : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (he : 0 < e) (ha : 36 ≤ a) (ht : f.d=-(2^a:ℤ)) (h8 : f.C%8=1)
    (hq : ∃ y : ℤ, 64 ∣ f.C*(f.C^2+3*(e:ℤ))-y^2)
    (hp : ∃ y : ℤ, 4*f.C^3-27*(e:ℤ)*(2^a:ℤ)^2+12*(e:ℤ)*f.C=y^2)
    (hm : e%8=1) : 3969 ≤ e := by
  obtain ⟨q,hq⟩ := hq
  have h16 := split_mod_sixteen hm h8 hq
  have w := f.witness (e:=e) he hd hv.1 hv.2.1 hv.2.2
  by_contra! hu
  have heq := split_short w h16 hu
  subst e
  exact f.not_961 hv hd ha ht h8 ⟨q,hq⟩ hp

end Erdos699I3.Hessian
