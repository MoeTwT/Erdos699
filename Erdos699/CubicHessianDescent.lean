module

public import Erdos699.CubicHessian

/-!
# Removing square factors of a binary cubic discriminant

A shift and a change of lattice remove w² if the final discriminant
is 0 or 1 modulo 4 and w is coprime to the last Hessian coefficient.
This allows even w and multiples of 3.
-/

@[expose] public section
namespace Erdos699I3.Hessian
namespace Binary

private theorem residue {e : ℕ} (he : e%4=0 ∨ e%4=1) :
    (4:ℤ) ∣ (e:ℤ)^2+3*e := by
  rcases he with he|he
  · obtain ⟨t,ht⟩ : (4:ℤ) ∣ (e:ℤ) := by omega
    exact ⟨4*t^2+3*t,by rw [ht]; ring⟩
  · obtain ⟨t,ht⟩ : (4:ℤ) ∣ (e:ℤ)-1 := by omega
    have he' : (e : ℤ) = 4*t+1 := by omega
    exact ⟨4*t^2+5*t+1,by rw [he']; ring⟩

private theorem shift {A B C e w : ℤ} (hd : 4*A*C-B^2 = 3*(e*w^2))
    (hc : IsCoprime w C) (he : 4 ∣ e^2+3*e) :
    ∃ t s : ℤ, B+2*C*t=w*s ∧ 4 ∣ s^2+3*e := by
  obtain ⟨z,hz⟩ := he
  have h2 : (2:ℤ) ∣ (w*e-B)^2 := by
    refine ⟨2*A*C-3*e*w^2+2*z*w^2-w*e*B,?_⟩
    linear_combination -hd+w^2*hz
  obtain ⟨v,hv⟩ := Int.prime_two.dvd_of_dvd_pow h2
  obtain ⟨a,b,hab⟩ := hc
  exact ⟨b*v,e-2*a*v,by linear_combination -hv+2*v*hab,
    z-e*a*v+a^2*v^2,by linear_combination hz⟩

private theorem products (f : Binary) {e w : ℤ}
    (hd : f.disc = e*w^2) (hc : IsCoprime w f.C)
    {s : ℤ} (hb : f.B=w*s) (hs : 4 ∣ s^2+3*e) :
    w^2 ∣ f.a ∧ w ∣ f.b := by
  have hA : w^2 ∣ f.A := by
    obtain ⟨L,hL⟩ := hs
    apply (hc.pow_left (m := 2)).dvd_of_dvd_mul_left
    refine ⟨L,?_⟩
    have hh := f.det
    rw [hd,hb] at hh
    linarith only [hh,congrArg (fun z : ℤ => z*w^2) hL]
  have hβ : w ∣ f.b := by
    apply hc.dvd_of_dvd_mul_left
    rw [show f.C*f.b = f.c*f.B-3*f.d*f.A by unfold A B C; ring]
    exact dvd_sub ((show w ∣ f.B from ⟨_,hb⟩).mul_left _)
      (((dvd_pow (dvd_refl w) (by decide : 2 ≠ 0)).trans hA).mul_left _)
  have hγ : IsCoprime w f.c := by
    obtain ⟨b,hb⟩ := hβ
    obtain ⟨u,v,hu⟩ := hc
    unfold C at hu
    rw [hb] at hu
    exact ⟨u-3*b*v*f.d,v*f.c,by linear_combination hu⟩
  have h3 : w^2 ∣ 3*f.a := by
    apply (hγ.pow_left (m := 2)).dvd_of_dvd_mul_right
    rw [show 3*f.a*f.c = f.b^2-f.A by unfold A; ring]
    exact dvd_sub (pow_dvd_pow_of_dvd hβ 2) hA
  have h4 : w^2 ∣ 4*f.a := by
    apply ((hγ.pow_left (m := 2)).pow_right (n := 3)).dvd_of_dvd_mul_right
    obtain ⟨t,ht⟩ := h3
    obtain ⟨b,hb'⟩ := hβ
    refine ⟨b^2*f.c^2-4*w*b^3*f.d-9*t*f.a*f.d^2+6*t*f.b*f.c*f.d-e,?_⟩
    unfold disc at hd
    rw [hb'] at hd ⊢
    linear_combination -hd+(-9*f.a*f.d^2+6*(w*b)*f.c*f.d)*ht
  have h := dvd_sub h4 h3
  rw [show 4*f.a-3*f.a=f.a by ring] at h
  exact ⟨h,hβ⟩

private theorem remove (f : Binary) {w e : ℤ} (hw : w ≠ 0)
    (hd : f.disc = e*w^2) (hc : Odd f.c) (h8 : 8 ∣ f.d)
    (hn : f.Nonzero) (ha : w^2 ∣ f.a) (hb : w ∣ f.b) :
    ∃ g : Binary, g.disc = e ∧ Odd g.c ∧ 8 ∣ g.d ∧ g.Nonzero ∧
      g.d = w*f.d ∧ g.C = f.C := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  let g : Binary := ⟨a,b,f.c,w*f.d⟩
  refine ⟨g,?_,hc,h8.mul_left _,?_,rfl,?_⟩
  · apply mul_right_cancel₀ (pow_ne_zero 2 hw)
    rw [← hd]
    simp only [disc,g,ha,hb]
    ring
  · intro u v h hv
    apply hn u (w*v) (h.imp_right (mul_ne_zero hw))
    simp only [eval,g,ha,hb] at hv ⊢
    linear_combination w^2*hv
  · simp only [C,g,hb]
    ring

/-- Every admissible square removal preserves the last Hessian coefficient,
a nonzero value at every primitive direction and the parity of the two
last coefficients. -/
theorem descend (f : Binary) {w e : ℕ} (hw : 0 < w)
    (hd : f.disc = (e : ℤ)*w^2) (he : e%4=0 ∨ e%4=1)
    (hco : IsCoprime (w : ℤ) f.C) (hc : Odd f.c)
    (h8 : 8 ∣ f.d) (hn : f.Nonzero) :
    ∃ g : Binary, g.disc = e ∧ Odd g.c ∧ 8 ∣ g.d ∧ g.Nonzero ∧
      g.d = (w : ℤ)*f.d ∧ g.C = f.C := by
  have h := f.det
  rw [hd] at h
  obtain ⟨t,s,ht,hs⟩ := shift h hco (residue he)
  let r := f.change 1 t 0 1
  have hrB : r.B = (w:ℤ)*s := by
    simp only [r,change,B,eval]
    unfold B C at ht
    linear_combination ht
  have hrC : r.C = f.C := by simp only [r,C,change,eval]; ring
  have hrd : r.d = f.d := by simp [r,change,eval]
  have hrdsc : r.disc = (e:ℤ)*w^2 := by simp [r,change_disc,hd]
  have hrco : IsCoprime (w : ℤ) r.C := by rwa [hrC]
  obtain ⟨ha,hb⟩ := r.products hrdsc hrco hrB hs
  have hrc : Odd r.c := by
    rw [show r.c = f.c+3*f.d*t by simp only [r,change]; ring]
    obtain ⟨d,hd'⟩ := h8
    obtain ⟨c,hc'⟩ := hc
    exact ⟨c+12*d*t,by rw [hd',hc']; ring⟩
  obtain ⟨g,hg,hgc,hg8,hgn,hgd,hgC⟩ := r.remove (by omega : (w:ℤ) ≠ 0) hrdsc hrc
    (by rwa [hrd]) (f.change_nonzero hn (by ring)) ha hb
  exact ⟨g,hg,hgc,hg8,hgn,hgd.trans (by rw [hrd]),hgC.trans hrC⟩

theorem square_witness (f : Binary) {w e : ℕ} (hw : 0 < w) (he : 0 < e)
    (hd : f.disc = (e : ℤ)*w^2) (he4 : e%4=0 ∨ e%4=1)
    (hco : IsCoprime (w : ℤ) f.C) (hc : Odd f.c)
    (h8 : 8 ∣ f.d) (hn : f.Nonzero) : Witness e := by
  obtain ⟨g,hg,hgc,hg8,hgn,_⟩ := f.descend hw hd he4 hco hc h8 hn
  exact g.witness he hg hgc hg8 hgn

end Binary

private def splitCandidate (e : ℕ) : Bool :=
  decide (e%8 = 1) && [28,29,30].any fun k =>
    let r := k^3-27*e
    decide (k^2 ≤ e ∧ 0 < r ∧ r.sqrt^2=r)

/-- In the split case the leading coefficient is even, so the first
possible positive discriminant is at least 961. -/
theorem Witness.split_bound {e : ℕ} (w : Witness e) (hm : e%8=1) : 961 ≤ e := by
  by_contra! he
  obtain ⟨k,a,p,hk,ha,hp,hke,heq,_,h8,_⟩ := w
  have hk31 : k ≤ 30 := by
    by_contra! h
    have := Nat.pow_le_pow_left (show 31 ≤ k by omega) 2
    omega
  have hal : 27*a^2 < 4*k := by
    apply Nat.lt_of_mul_lt_mul_left (a := e)
    have := Nat.mul_le_mul_left k hke
    nlinarith only [this,heq,pow_pos hp 2]
  have ha2 : a = 2 := by
    have := h8 hm
    by_contra! h
    have := Nat.pow_le_pow_left (show 4 ≤ a by omega) 2
    omega
  subst a
  norm_num at hal heq
  have h2 : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ p^2 by omega)
  obtain ⟨q,hq⟩ := h2
  have hq0 : 0 < q := by omega
  have hr : k^3-27*e=q^2 := by rw [hq,mul_pow] at heq; omega
  have hpass : splitCandidate e = true := by
    rw [splitCandidate,Bool.and_eq_true]
    refine ⟨decide_eq_true hm,List.any_eq_true.mpr ⟨k,?_,?_⟩⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    · dsimp only
      apply decide_eq_true
      rw [hr,Nat.sqrt_eq']
      exact ⟨hke,pow_pos hq0 2,rfl⟩
  have hnone : (List.range 961).filter splitCandidate = [] := by decide +kernel
  have hmem : e ∈ (List.range 961).filter splitCandidate :=
    List.mem_filter.mpr ⟨List.mem_range.mpr he,hpass⟩
  simp [hnone] at hmem

end Erdos699I3.Hessian

namespace Erdos699I3

/-- One triple of parameters controls all admissible square removals.
The estimates apply to the remaining factor k, not only to the original e. -/
theorem i3_hessian_squares {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ (a d e : ℕ) (f : Hessian.Binary),
      (d=1 ∨ d=3) ∧ n=n.gcd j*d*2^a ∧ 36 ≤ a ∧ f.disc=e ∧ f.Nonzero ∧ Odd f.c ∧
      f.d = -(2^a:ℤ) ∧ 229 ≤ e ∧ (Odd (n.gcd j) → 568 ≤ e) ∧ 16*e*(n.gcd j*d)^4 < 27*n ∧
      ∀ k w : ℕ, e=k*w^2 → (k%4=0 ∨ k%4=1) → IsCoprime (w : ℤ) f.C →
        Hessian.Witness k ∧ 148 ≤ k ∧ (k%8 ≠ 4 → 229 ≤ k) ∧
          (8 ∣ k → 568 ≤ k) ∧ (k%8=1 → 961 ≤ k) := by
  obtain ⟨a,d,e,f,hd,hn,ha,he,hf,hc,ht,_,hl,hu,hs,_⟩ := i3_hessian_profile hj hjn hg
  refine ⟨a,d,e,f,hd,hn,ha,he,hf,hc,ht,hl,hu,hs,?_⟩
  intro k w hkw hk hco
  have hp : 0 < k*w^2 := by omega
  have hk0 := Nat.pos_of_mul_pos_right hp
  have hw0 : 0 < w := Nat.pos_of_mul_pos_left (by
    rw [sq] at hp
    exact Nat.pos_of_mul_pos_left hp : 0 < w*w)
  have h8 : (8:ℤ) ∣ f.d := by
    rw [ht]
    exact dvd_neg.mpr (pow_dvd_pow 2 (show 3 ≤ a by omega))
  have hdsc : f.disc=(k:ℤ)*w^2 := by rw [he,hkw]; push_cast; rfl
  have h := f.square_witness hw0 hk0 hdsc hk hco hc h8 hf
  obtain ⟨h1,h2,h3⟩ := h.reduced_bounds hk
  exact ⟨h,h1,h2,h3,h.split_bound⟩

end Erdos699I3

namespace Erdos699I3.Hessian

/-- The last Hessian coefficient is odd. Thus all possible dyadic
square factors can be removed without a coprimality check. -/
theorem Binary.coprime_two (f : Binary) (hc : Odd f.c) (h8 : 8 ∣ f.d) :
    IsCoprime (2:ℤ) f.C := by
  rw [Int.isCoprime_iff_nat_coprime]
  apply Nat.coprime_two_left.mpr
  apply Odd.natAbs
  obtain ⟨c,hc⟩ := hc
  obtain ⟨d,hd⟩ := h8
  exact ⟨2*c^2+2*c-12*f.b*d,by unfold C; rw [hc,hd]; ring⟩

set_option maxRecDepth 4096 in
private theorem odd_four {v : ℕ} (w : Witness (4*v)) (hv : v%4 ≠ 1) : 71 ≤ v := by
  by_contra! h
  have hcheck : (List.range 284).filter smallTest = [148,229] := by decide +kernel
  have hh : 4*v ∈ (List.range 284).filter smallTest :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),w.small (by omega) (by omega)⟩
  rw [hcheck] at hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  omega

theorem Binary.odd_bound (f : Binary) {e : ℕ} (he : f.disc = e)
    (hm : e%4=0 ∨ e%4=1) (hc : Odd f.c) (h8 : 8 ∣ f.d) (hn : f.Nonzero)
    (v h : ℕ) (hv : Odd v) (hh : e=2^h*v) : 71 ≤ v := by
  have hv0 : 0 < v := hv.pos
  have hvo := Nat.odd_iff.mp hv
  have hw : ∀ k r : ℕ, e=k*(2^r)^2 → 0 < k → (k%4=0 ∨ k%4=1) → Witness k := by
    intro k r hkr hk hk4
    have hs : f.disc = (k:ℤ)*((2^r:ℕ):ℤ)^2 := by rw [he,hkr]; push_cast; rfl
    apply f.square_witness (by positivity) hk hs hk4 _ hc h8 hn
    push_cast
    exact (f.coprime_two hc h8).pow_left
  rcases Nat.even_or_odd h with ⟨r,hr⟩|⟨r,hr⟩
  · by_cases hv1 : v%4=1
    · have hkr : e=v*(2^r)^2 := by rw [hh,hr,pow_add]; ring
      have hh' := ((hw v r hkr hv0 (Or.inr hv1)).reduced_bounds (Or.inr hv1)).1
      omega
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0] at hr
      simp [hr] at hh
      omega
    obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    have hkr : e=4*v*(2^s)^2 := by rw [hh,show h=s+s+2 by omega,pow_add,pow_add]; ring
    exact odd_four (hw _ _ hkr (by omega) (by omega)) hv1
  · have hr0 : r ≠ 0 := by
      intro h0
      rw [h0] at hr
      norm_num [hr] at hh
      omega
    obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    have hkr : e=8*v*(2^s)^2 := by rw [hh,show h=s+s+3 by omega,pow_add,pow_add]; ring
    have w := hw _ _ hkr (by omega) (by omega)
    have h8v := (w.bounds (by omega)).2 (by omega)
    omega

end Erdos699I3.Hessian

namespace Erdos699I3
namespace Hessian

private theorem odd_source {e d C G : ℕ} (hd : d = 1 ∨ d = 3) (hc : d^4*e=C)
    (hm : (C+3)%8 = (3*G^2)%8) :
    (e%8 = 0 ∨ e%8 = 1 ∨ e%8 = 5) ∧ (Odd G → 8 ∣ e) := by
  have hs : G^2%8 = 0 ∨ G^2%8 = 1 ∨ G^2%8 = 4 := by
    have h : G^2%8 = (G%8)^2%8 := by rw [sq,Nat.mul_mod,sq]
    rw [h]
    have hh := Nat.mod_lt G (by decide : 0 < 8)
    interval_cases G%8 <;> decide
  have he : C%8=e%8 := by rcases hd with rfl|rfl <;> norm_num at hc <;> omega
  refine ⟨by omega,?_⟩
  intro ho
  have := Cover.odd_square ho
  omega

private theorem odd_square_size {a n H k w : ℕ} (hn : n = H*2^a) (hp : 0 < H)
    (he : 229 ≤ k) (h1 : Odd H → 568 ≤ k) (hz : 16*(k*w^2)*H^4 < 27*n)
    (u : ℕ) (hu : u ∣ n) (ho : Odd u) : 9088*w^2*u^4 < 27*n := by
  have hd : u ∣ H := ((Nat.coprime_two_right.mpr ho).pow_right a).dvd_of_dvd_mul_right
    (hn ▸ hu)
  rcases Nat.even_or_odd H with h|h
  · have h2u := (Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd
      (even_iff_two_dvd.mp h) hd
    have hh := Nat.mul_le_mul he (Nat.pow_le_pow_left (Nat.le_of_dvd hp h2u) 4)
    nlinarith only [Nat.mul_le_mul_right (w^2) hh,hz,Nat.zero_le (w^2*u^4)]
  · have hh := Nat.mul_le_mul (h1 h) (Nat.pow_le_pow_left (Nat.le_of_dvd hp hd) 4)
    nlinarith only [Nat.mul_le_mul_right (w^2) hh,hz]

end Hessian

/-- The odd part of the associated discriminant is at least 71.
This and the estimate for every odd row divisor hold after removing
the square of any odd integer coprime to the last Hessian coefficient. -/
theorem i3_hessian_odd_part {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ (a d e : ℕ) (f : Hessian.Binary),
      (d=1 ∨ d=3) ∧ n=n.gcd j*d*2^a ∧ 36 ≤ a ∧ f.disc=e ∧ f.Nonzero ∧ Odd f.c ∧
      f.d = -(2^a:ℤ) ∧ 16*e*(n.gcd j*d)^4 < 27*n ∧
      (∀ v h : ℕ, Odd v → e=2^h*v → 71 ≤ v) ∧
      ∀ k w : ℕ, e=k*w^2 → Odd w → IsCoprime (w : ℤ) f.C →
        Hessian.Witness k ∧ (∀ v h : ℕ, Odd v → k=2^h*v → 71 ≤ v) ∧
          ∀ u : ℕ, u ∣ n → Odd u → 9088*w^2*u^4 < 27*n := by
  obtain ⟨m,C,_,D⟩ := Form.exists_data hj hjn hg
  obtain ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,_,hl,_⟩ := Hessian.associate m hj hjn hg D
  have hn := m.row
  have hJ : m.J ≤ m.N := by
    apply Nat.le_of_mul_le_mul_left _ D.gpos
    rw [← hn,← m.col]
    omega
  have hX : 3*(m.J*(m.N-m.J)) = (n-1)*m.X := by
    have hh := m.left
    rw [show (m.G:ℤ)*m.N = n by exact_mod_cast hn.symm] at hh
    zify [hJ,show 1 ≤ n by omega]
    nlinarith only [hh]
  have hz := Cover.sharp D m.even hn (by omega) (Nat.add_sub_of_le hJ).symm hX
  have hsz : 16*e*(m.G*d)^4 < 27*n := by rw [← he] at hz; nlinarith only [hz]
  have hrow : n=m.G*d*2^a := hn.trans (by rw [hN,mul_assoc])
  have hpos : 0 < m.G*d := Nat.mul_pos D.gpos (by omega)
  have h8 : (8:ℤ) ∣ f.d := by
    rw [hf]
    exact dvd_neg.mpr (pow_dvd_pow 2 (show 3 ≤ a by omega))
  have hN8 : 8 ∣ m.N := by
    rw [hN]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (show 3 ≤ a by omega)) _
  obtain ⟨hem,heo⟩ := Hessian.odd_source hd he (D.mod_eight hN8 m.oddX)
  rw [← m.gcd]
  refine ⟨a,d,e,f,hd,hrow,ha,hnd,hc,ho,hf,hsz,
    f.odd_bound hnd (by omega) ho h8 hc,?_⟩
  intro k w hkw hwo hco
  have hk0 : 0 < k := Nat.pos_of_mul_pos_right (show 0 < k*w^2 by omega)
  have hke : e%8=k%8 := by
    rw [hkw,Nat.mul_mod,Cover.odd_square hwo,mul_one,Nat.mod_mod]
  have hk : k%4=0 ∨ k%4=1 := by omega
  have hdsc : f.disc=(k:ℤ)*w^2 := by rw [hnd,hkw]; push_cast; rfl
  obtain ⟨g,hg0,hgc,hg8,hgn,_⟩ := f.descend hwo.pos hdsc hk hco ho h8 hc
  have hw := g.witness hk0 hg0 hgc hg8 hgn
  obtain ⟨h1,h2⟩ := hw.bounds (by omega)
  have h3 : Odd (m.G*d) → 568 ≤ k := by
    intro hh
    have := heo (Nat.odd_mul.mp hh).1
    exact h2 (by omega)
  rw [hkw] at hsz
  exact ⟨hw,g.odd_bound hg0 hk hgc hg8 hgn,Hessian.odd_square_size hrow hpos h1 h3 hsz⟩

end Erdos699I3
