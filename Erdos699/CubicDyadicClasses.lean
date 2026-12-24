module

public import Erdos699.CubicDyadicSquare
public import Erdos699.CubicHessianNext

/-!
# The only two possible odd parts below 127

Separate the parity of the exponent of two. After descent, the short
direction for the resulting discriminant is still subject to the norm
identity. In the even exponent case the reduced discriminant may equal
4 modulo 8, so the older list of small forms is needed as well.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Binary

theorem small_odd_part (f : Binary) {a e : ℕ} (hv : f.Valid)
    (hd : f.disc=e) (ht : f.d=-(2^a:ℤ)) (hm : e%4=0 ∨ e%4=1) (h8 : f.C%8=1)
    (hq : ∃ y : ℤ, 64 ∣ f.C*(f.C^2+3*(e:ℤ))-y^2)
    (hp : ∃ y : ℤ, 4*f.C^3-27*(e:ℤ)*(2^a:ℤ)^2+12*(e:ℤ)*f.C=y^2)
    {h v : ℕ} (ho : Odd v) (he : e=2^h*v) (hs : v < 127) :
    (v=79 ∧ ∃ k : ℕ, e=316*4^k) ∨ (v=71 ∧ ∃ k : ℕ, e=568*4^k) := by
  have hv0 := ho.pos
  have hv2 := Nat.odd_iff.mp ho
  have hw : ∀ k r : ℕ, e=k*4^r → 0 < k → (k%4=0 ∨ k%4=1) →
      (k < 568 → k=229 ∨ k=316 ∨ k=469) ∧
      (8 ∣ k → k < 1016 → k=568) := by
    intro k r hk hk0 hk4
    obtain ⟨g,hg,hgd,hgt,-,hgc,-⟩ := f.descend_dyadic_tests hv hd ht hk hk4 h8 hq hp
    have hl := g.below_568 hg hk0 hk4 hgd
    refine ⟨hl,?_⟩
    intro hd8 hupper
    have w := g.witness hk0 hgd hg.1 hg.2.1 hg.2.2
    have hh := (w.bounds (by omega)).2 hd8
    have := g.next_list hg hgt hgd w hh hupper (by omega) hgc
    omega
  rcases Nat.even_or_odd h with ⟨r,hr⟩|⟨r,hr⟩
  · by_cases hv1 : v%4=1
    · have hkr : e=v*4^r := by rw [he,hr,pow_add,show (4:ℕ)=2*2 by decide,mul_pow]; ring
      have := (hw v r hkr hv0 (Or.inr hv1)).1 (by omega)
      omega
    have hr0 : r ≠ 0 := by
      intro h0
      simp [h0] at hr
      simp [hr] at he
      omega
    obtain ⟨s,hs'⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    have hkr : e=4*v*4^s := by
      rw [he,show h=s+s+2 by omega,pow_add,pow_add,show (4:ℕ)=2*2 by decide,mul_pow]
      ring
    have := (hw _ _ hkr (by omega) (by omega)).1 (by omega)
    have hh : v=79 := by omega
    exact Or.inl ⟨hh,s,by rw [hkr,hh]⟩
  · have hr0 : r ≠ 0 := by
      intro h0
      norm_num [h0] at hr
      norm_num [hr] at he
      omega
    obtain ⟨s,hs'⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    have hkr : e=8*v*4^s := by
      rw [he,show h=s+s+3 by omega,pow_add,pow_add,show (4:ℕ)=2*2 by decide,mul_pow]
      ring
    have hh := (hw _ _ hkr (by omega) (by omega)).2 (dvd_mul_right _ _) (by omega)
    exact Or.inr ⟨by omega,s,by rw [hkr,hh]⟩

end Erdos699I3.Hessian.Binary
