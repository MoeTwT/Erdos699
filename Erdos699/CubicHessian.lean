module

public import Erdos699.CubicLattice
public import Erdos699.CubicThreeQ
public import Erdos699.CubicOddSharp

/-!
# A reduced integral binary cubic for index three

This file uses only the arithmetic of a binary cubic and its Hessian.
The small search is a necessary condition for every row, with no bound
on the row or the column.
-/

@[expose] public section
namespace Erdos699I3
namespace Hessian

structure Binary where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

namespace Binary

variable (f : Binary)

def eval (u v : ℤ) : ℤ := f.a*u^3 + f.b*u^2*v + f.c*u*v^2 + f.d*v^3

def disc : ℤ := f.b^2*f.c^2 - 4*f.a*f.c^3 - 4*f.b^3*f.d - 27*f.a^2*f.d^2 +
  18*f.a*f.b*f.c*f.d

def A : ℤ := f.b^2-3*f.a*f.c

def B : ℤ := f.b*f.c-9*f.a*f.d

def C : ℤ := f.c^2-3*f.b*f.d

def P : ℤ := 2*f.b^3-9*f.a*f.b*f.c+27*f.a^2*f.d

def scale (r : ℤ) : Binary := ⟨r*f.a,r*f.b,r*f.c,r*f.d⟩

def change (u v s t : ℤ) : Binary :=
  ⟨f.eval u v,
   3*f.a*u^2*s+f.b*(u^2*t+2*u*v*s)+f.c*(2*u*v*t+s*v^2)+3*f.d*v^2*t,
   3*f.a*u*s^2+f.b*(2*u*s*t+v*s^2)+f.c*(u*t^2+2*v*s*t)+3*f.d*v*t^2,
   f.eval s t⟩

theorem scale_eval (r u v : ℤ) : (f.scale r).eval u v = r*f.eval u v := by
  simp only [eval,scale]
  ring

theorem scale_disc (r : ℤ) : (f.scale r).disc = r^4*f.disc := by
  simp only [disc,scale]
  ring

theorem change_eval (u v s t x y : ℤ) :
    (f.change u v s t).eval x y = f.eval (u*x+s*y) (v*x+t*y) := by
  simp only [change,eval]
  ring

theorem det : 4*f.A*f.C-f.B^2 = 3*f.disc := by
  unfold A B C disc
  ring

theorem norm : 4*f.A^3 = f.P^2+27*f.disc*f.a^2 := by
  unfold A P disc
  ring

set_option maxHeartbeats 1200000 in
theorem change_A (u v s t : ℤ) :
    (f.change u v s t).A = (u*t-v*s)^2*(f.A*u^2+f.B*u*v+f.C*v^2) := by
  simp only [A,B,C,change,eval]
  ring

set_option maxHeartbeats 1200000 in
private theorem change_B (u v s t : ℤ) :
    (f.change u v s t).B = (u*t-v*s)^2*(2*f.A*u*s+f.B*(u*t+v*s)+2*f.C*v*t) := by
  simp only [A,B,C,change,eval]
  ring

set_option maxHeartbeats 1200000 in
private theorem change_C (u v s t : ℤ) :
    (f.change u v s t).C = (u*t-v*s)^2*(f.A*s^2+f.B*s*t+f.C*t^2) := by
  simp only [A,B,C,change,eval]
  ring

private theorem det_change (A B C u v s t : ℤ) :
    4*((u*t-v*s)^2*(A*u^2+B*u*v+C*v^2))*((u*t-v*s)^2*(A*s^2+B*s*t+C*t^2)) -
      ((u*t-v*s)^2*(2*A*u*s+B*(u*t+v*s)+2*C*v*t))^2 =
      (u*t-v*s)^6*(4*A*C-B^2) := by ring

theorem change_disc (u v s t : ℤ) :
    (f.change u v s t).disc = (u*t-v*s)^6*f.disc := by
  have h := (f.change u v s t).det
  rw [change_A,change_B,change_C,det_change,f.det] at h
  linarith only [h]

def Nonzero : Prop := ∀ u v, u ≠ 0 ∨ v ≠ 0 → f.eval u v ≠ 0

theorem change_nonzero {u v s t : ℤ} (hn : f.Nonzero) (hd : u*t-v*s = 1) :
    (f.change u v s t).Nonzero := by
  intro x y h
  rw [change_eval]
  apply hn
  by_contra! hh
  rcases h with h|h
  · apply h
    linear_combination t*hh.1-s*hh.2-x*hd
  · apply h
    linear_combination -v*hh.1+u*hh.2-y*hd

theorem depressed (hn : f.Nonzero) (z : ℤ) :
    z^3-3*f.A*z+f.P ≠ 0 := by
  have ha : f.a ≠ 0 := by simpa [eval] using hn 1 0 (Or.inl one_ne_zero)
  intro he
  apply hn (z-f.b) (3*f.a) (Or.inr (mul_ne_zero (by decide) ha))
  unfold A P at he
  unfold eval
  linear_combination f.a * he

theorem three (h : 3 ∣ f.A) : 27 ∣ f.P := by
  unfold A at h
  have hh : (3 : ℤ) ∣ f.b^2 :=
    (dvd_sub_left (dvd_mul_of_dvd_left (dvd_mul_right 3 f.a) f.c)).mp h
  obtain ⟨b,hb⟩ := Int.prime_three.dvd_of_dvd_pow hh
  unfold P
  rw [hb]
  exact ⟨2*b^3-f.a*b*f.c+f.a^2*f.d,by ring⟩

theorem positive (h : 0 < f.disc) : 0 < f.C := by
  have h1 : 0 ≤ f.A := by
    by_contra! hh
    have hn : 0 ≤ 4*f.A^3 := by rw [f.norm]; positivity
    have hm := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hh.ne) hh
    linarith only [hm,hn]
  have ht : 0 < 4*f.A*f.C := by nlinarith only [f.det,h,sq_nonneg f.B]
  exact pos_of_mul_pos_right ht (by positivity)

/-- Choose the first direction by binary quadratic reduction. -/
theorem reduce {e : ℕ} (he : 0 < e) (hd : f.disc = e) :
    ∃ u v s t : ℤ, u*t-v*s = 1 ∧ 0 < (f.change u v s t).A ∧
      (f.change u v s t).A^2 ≤ (e : ℤ) := by
  have hp := f.positive (by omega)
  obtain ⟨u,v,hg,hpos,hb⟩ := Lattice.shortest
    (by positivity : 0 < 9*(e : ℤ)) (by positivity : 0 < 2*f.C) f.B
  let s := -(u.gcdB v)
  let t := u.gcdA v
  have hdet : u*t-v*s = 1 := by
    have h := Int.gcd_eq_gcd_ab u v
    rw [hg] at h
    simpa [s,t,sub_neg_eq_add] using h.symm
  have hh : 9*(e : ℤ)*u^2 + 3*(f.B*u+2*f.C*v)^2 = 12*f.C*(f.change u v s t).A := by
    rw [change_A,hdet]
    have ht := f.det
    rw [hd] at ht
    linear_combination -3*u^2*ht
  rw [hh] at hpos hb
  refine ⟨u,v,s,t,hdet,pos_of_mul_pos_right hpos (by positivity),?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (12*f.C)^2 by positivity)
  linarith only [hb]


private theorem odd_sq (x : ℤ) (hx : Odd x) : 8 ∣ x^2-1 := by
  obtain ⟨a,ha⟩ := hx
  have h : (2 : ℤ) ∣ a*(a+1) := by
    rcases (show (2 : ℤ) ∣ a ∨ 2 ∣ a+1 by omega) with h|h
    · exact h.mul_right _
    · exact h.mul_left _
  obtain ⟨t,ht⟩ := h
  exact ⟨t,by rw [ha]; linear_combination 4*ht⟩

/-- In the split case at 2, all integral values are even. -/
theorem even_eval {e : ℕ} (hd : f.disc = e) (hc : Odd f.c) (h8 : (8 : ℤ) ∣ f.d)
    (he : e%8 = 1) (u v : ℤ) : 2 ∣ f.eval u v := by
  obtain ⟨z,hz⟩ := h8
  have hh : (8 : ℤ) ∣ (e : ℤ)-(f.b*f.c)^2+4*(f.a*f.c^3) := by
    refine ⟨-4*f.b^3*z-216*f.a^2*z^2+18*f.a*f.b*f.c*z,?_⟩
    rw [← hd]
    unfold disc
    rw [hz]
    ring
  have hb : Odd f.b := by
    apply Int.odd_iff.mpr
    by_contra! h
    obtain ⟨b,hb⟩ : (2 : ℤ) ∣ f.b := by omega
    rw [hb,show (2*b*f.c)^2 = 4*(b*f.c)^2 by ring] at hh
    omega
  have hodd := odd_sq _ (hb.mul hc)
  have h2 : (2 : ℤ) ∣ f.a*f.c^3 := by omega
  have ha := (Int.prime_two.dvd_mul.mp h2).resolve_right (by
    intro h
    have := Int.prime_two.dvd_of_dvd_pow h
    have := Int.odd_iff.mp hc
    omega)
  have hpair : (2 : ℤ) ∣ u*v*(u+v) := by
    rcases (show (2 : ℤ) ∣ u ∨ 2 ∣ v ∨ 2 ∣ u+v by omega) with h|h|h
    · exact (h.mul_right _).mul_right _
    · exact (h.mul_left _).mul_right _
    · exact h.mul_left _
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  obtain ⟨w,hw⟩ := hpair
  refine ⟨a*u^3+b*u^2*v+c*u*v^2+4*z*v^3+w,?_⟩
  unfold eval
  rw [ha,hb,hc,hz]
  linear_combination hw

end Binary

/-- Necessary conditions obtained from the shortest Hessian direction. -/
def Witness (e : ℕ) : Prop :=
  ∃ k a p : ℕ, 0 < k ∧ 0 < a ∧ 0 < p ∧ k^2 ≤ e ∧
    4*k^3 = p^2 + 27*e*a^2 ∧ (3 ∣ k → 27 ∣ p) ∧ (e%8=1 → 2 ∣ a) ∧
    ∀ z : ℕ, z^3+p ≠ 3*k*z ∧ z^3 ≠ 3*k*z+p

theorem Binary.witness (f : Binary) {e : ℕ} (he : 0 < e)
    (hd : f.disc = e) (hc : Odd f.c) (h8 : (8 : ℤ) ∣ f.d) (hn : f.Nonzero) :
    Witness e := by
  obtain ⟨u,v,s,t,hu,hk,hk2⟩ := f.reduce he hd
  let g := f.change u v s t
  have hgi : g.Nonzero := f.change_nonzero hn hu
  have hgd : g.disc = e := by simp [g,change_disc,hu,hd]
  have hga : g.a ≠ 0 := by simpa [eval] using hgi 1 0 (Or.inl one_ne_zero)
  have hgp : g.P ≠ 0 := by simpa using g.depressed hgi 0
  have heq := g.norm
  rw [hgd] at heq
  change 0 < g.A at hk
  change g.A^2 ≤ (e : ℤ) at hk2
  refine ⟨g.A.toNat,g.a.natAbs,g.P.natAbs,by omega,by omega,by omega,?_,?_,?_,?_,?_⟩
  · zify
    rwa [Int.toNat_of_nonneg hk.le]
  · zify
    rw [Int.toNat_of_nonneg hk.le,sq_abs,sq_abs]
    exact heq
  · intro h
    have hh : (3 : ℤ) ∣ g.A := by omega
    have hp := g.three hh
    exact Int.natAbs_dvd_natAbs.mpr hp
  · intro h
    exact Int.natAbs_dvd_natAbs.mpr (f.even_eval hd hc h8 h u v)
  · intro z
    have hp := g.depressed hgi z
    have hm := g.depressed hgi (-z)
    rw [show (-(z : ℤ))^3 = -(z : ℤ)^3 by ring] at hm
    constructor <;> intro h <;> zify at h <;>
      rw [Int.toNat_of_nonneg hk.le] at h <;>
      rcases le_total 0 g.P with hs|hs <;>
      first | (rw [abs_of_nonneg hs] at h; first | exact hp (by linarith only [h]) | exact hm (by linarith only [h]))
            | (rw [abs_of_nonpos hs] at h; first | exact hp (by linarith only [h]) | exact hm (by linarith only [h]))

/-- The bounded inner test is only used below 568. -/
def smallTest (e : ℕ) : Bool :=
  decide (e%8 = 0 ∨ e%8 = 4 ∨ e%8 = 5) &&
  (List.range 24).any fun k =>
    let r := 4*k^3-27*e
    let p := r.sqrt
    decide (k^2 ≤ e ∧ 0 < r ∧ p^2 = r ∧ (3 ∣ k → 27 ∣ p) ∧
      1^3+p ≠ 3*k*1 ∧ 2^3+p ≠ 3*k*2 ∧ 5^3+p ≠ 3*k*5 ∧ 6^3+p ≠ 3*k*6)

theorem Witness.small {e : ℕ} (w : Witness e) (hh : e < 568)
    (hm : e%4 = 0 ∨ e%4 = 1) : smallTest e = true := by
  obtain ⟨k,a,p,hk,ha,hp,hke,heq,h3,h8,hr⟩ := w
  have he : 0 < e := by have := pow_pos hk 2; omega
  have hkl : k < 24 := by
    by_contra! ht
    have := Nat.pow_le_pow_left ht 2
    omega
  have hal : 27*a^2 < 4*k := by
    apply Nat.lt_of_mul_lt_mul_left (a := e)
    have := Nat.mul_le_mul_left k hke
    nlinarith only [this,heq,pow_pos hp 2]
  have ha1 : a = 1 := by
    by_contra! ht
    have := Nat.pow_le_pow_left (show 2 ≤ a by omega) 2
    omega
  subst a
  have hr' : 4*k^3-27*e = p^2 := by norm_num at heq; omega
  rw [smallTest,Bool.and_eq_true]
  refine ⟨decide_eq_true (by omega),List.any_eq_true.mpr ⟨k,List.mem_range.mpr hkl,?_⟩⟩
  dsimp only
  apply decide_eq_true
  rw [hr',Nat.sqrt_eq']
  exact ⟨hke,pow_pos hp 2,rfl,h3,(hr 1).1,(hr 2).1,(hr 5).1,(hr 6).1⟩

set_option maxRecDepth 4096 in
theorem Witness.reduced_bounds {e : ℕ} (w : Witness e) (hm : e%4 = 0 ∨ e%4 = 1) :
    148 ≤ e ∧ (e%8 ≠ 4 → 229 ≤ e) ∧ (8 ∣ e → 568 ≤ e) := by
  by_cases he : e < 568
  · have hcheck : (List.range 568).filter smallTest = [148,229,316,404,469,564] := by decide +kernel
    have hh : e ∈ (List.range 568).filter smallTest :=
      List.mem_filter.mpr ⟨List.mem_range.mpr he,w.small he hm⟩
    rw [hcheck] at hh
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    omega
  omega

theorem Witness.bounds {e : ℕ} (w : Witness e)
    (hm : e%8 = 0 ∨ e%8 = 1 ∨ e%8 = 5) : 229 ≤ e ∧ (8 ∣ e → 568 ≤ e) := by
  obtain ⟨_,h1,h2⟩ := w.reduced_bounds (by omega)
  exact ⟨h1 (by omega),h2⟩


private def original (X q : ℤ) : Binary := ⟨3,0,-3*X,q⟩

private theorem coefficients {G N J X q d a b c t : ℤ}
    (hl : 3*J*(N-J) = (G*N-1)*X)
    (ha : 3*J^3-3*X*J+q = 3*d*N^2*a) (hb : G*X-3*J = d*b)
    (hc : 3*J = d*c) (ht : -N = d*t) :
    (original X q).change J 1 (-N) 0 = (Binary.mk a b c t).scale (3*d*N^2) := by
  simp only [original,Binary.change,Binary.eval,Binary.scale,Binary.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination ha
  · linear_combination 3*N*hl+3*N^2*hb
  · linear_combination 3*N^2*hc
  · linear_combination 3*N^2*ht

private theorem raw {G N J X q : ℤ} (hN : N ≠ 0) (h8 : 8 ∣ N) (ho : Odd J)
    (hl : 3*J*(N-J) = (G*N-1)*X) (hr : 2*X*(N-2*J) = (G*N-2)*q)
    (hm : N^2 ∣ 3*J^3-3*X*J+q) (hq : 3 ∣ q)
    (hj : 3 ∣ N → ¬3 ∣ G*J) (hx : 3 ∣ N → 3 ∣ X) :
    ∃ (d : ℕ) (f : Binary), (d = 1 ∧ ¬3 ∣ N ∨ d = 3 ∧ 3 ∣ N) ∧ Odd f.c ∧
      8 ∣ f.d ∧ (original X q).change J 1 (-N) 0 = f.scale (3*d*N^2) := by
  obtain ⟨w,hw⟩ := hm
  by_cases h3 : (3 : ℤ) ∣ N
  · have hid : (G*N-1)*(G*N-2)*w = 3*J*(G*J-1)*(G*J-2) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hN)
      linear_combination (3*G*N*J-2*J-2*N)*hl-(G*N-1)*hr-(G*N-1)*(G*N-2)*hw
    have hc : IsCoprime (3 : ℤ) ((G*N-1)*(G*N-2)) := by
      rw [Int.isCoprime_iff_nat_coprime]
      apply Nat.prime_three.coprime_iff_not_dvd.mpr
      intro h
      have hd := Int.natAbs_dvd_natAbs.mp (show (3 : ℤ).natAbs ∣ _ from h)
      have h3' := h3.mul_left G
      rcases Int.prime_three.dvd_mul.mp hd with he|he <;> omega
    have hw9 : (9 : ℤ) ∣ w := by
      apply (hc.pow_left (m := 2)).dvd_of_dvd_mul_left
      rw [hid]
      have hunit := hj h3
      have hp : (3 : ℤ) ∣ (G*J-1)*(G*J-2) := by
        rcases (show (3 : ℤ) ∣ G*J-1 ∨ 3 ∣ G*J-2 by omega) with h|h
        · exact h.mul_right _
        · exact h.mul_left _
      rw [mul_assoc (3*J)]
      exact mul_dvd_mul (dvd_mul_right _ _) hp
    obtain ⟨a,ha⟩ := hw9
    obtain ⟨x,hx⟩ := hx h3
    obtain ⟨T,hT⟩ := h3
    refine ⟨3,⟨a,G*x-J,J,-T⟩,Or.inr ⟨rfl,by omega⟩,ho,show (8 : ℤ) ∣ -T by omega,?_⟩
    apply coefficients hl
    · rw [hw,ha]; norm_num; ring
    · rw [hx]; norm_num; ring
    · norm_num
    · rw [hT]; norm_num
  have hw3 : (3 : ℤ) ∣ w := by
    have hp : (3 : ℤ) ∣ N^2*w := by
      rw [← hw,mul_assoc 3 X J]
      omega
    exact (Int.prime_three.dvd_mul.mp hp).resolve_left (fun h => h3
      (Int.prime_three.dvd_of_dvd_pow h))
  obtain ⟨a,ha⟩ := hw3
  refine ⟨1,⟨a,G*X-3*J,3*J,-N⟩,Or.inl ⟨rfl,h3⟩,(by decide : Odd (3:ℤ)).mul ho,
    dvd_neg.mpr h8,?_⟩
  apply coefficients hl
  · rw [hw,ha]; norm_num; ring
  · norm_num
  · norm_num
  · norm_num

private theorem binary_disc {N J X q C d : ℤ} {f : Binary}
    (hN : N ≠ 0) (he : 4*X^3 = C*N^2+3*q^2)
    (hf : (original X q).change J 1 (-N) 0 = f.scale (3*d*N^2)) :
    d^4*f.disc = C := by
  have h0 : (original X q).disc = 81*C*N^2 := by
    simp only [original,Binary.disc]
    linear_combination 81*he
  have hh := congrArg Binary.disc hf
  rw [Binary.change_disc,Binary.scale_disc,h0] at hh
  apply mul_left_cancel₀ (by positivity : 81*N^8 ≠ 0)
  linear_combination -hh

private theorem binary_nonzero {N J X q d : ℤ} {f : Binary} (hN : N ≠ 0)
    (hf : (original X q).change J 1 (-N) 0 = f.scale (3*d*N^2))
    (hirr : ∀ r u : ℤ, u ≠ 0 → 3*r^3-3*X*r*u^2+q*u^3 ≠ 0) :
    f.Nonzero := by
  intro u v h hv
  have he := congrArg (fun g : Binary => g.eval u v) hf
  rw [Binary.change_eval,Binary.scale_eval,hv,mul_zero] at he
  simp only [original,Binary.eval,zero_mul,add_zero,one_mul] at he
  by_cases hu : u = 0
  · subst u
    have hv' := h.resolve_left (not_not.mpr rfl)
    simp [hN,hv'] at he
  apply hirr (J*u + -N*v) u hu
  linear_combination he

private theorem unit_col {n j G N : ℕ} (hn : n = G*N) (hg : G = n.gcd j)
    (hpos : 0 < n) (h0 : cpart n ∣ j) (h3 : 3 ∣ N) : ¬3 ∣ j := by
  have hp : 0 < G := Nat.pos_of_mul_pos_right (hn ▸ hpos)
  obtain ⟨b,u,ho,hu⟩ := Nat.exists_eq_two_pow_mul_odd hp.ne'
  have huv : 3*u ∣ n := by
    rw [hn,hu,mul_comm 3,mul_comm (2^b)]
    exact Nat.mul_dvd_mul (dvd_mul_right _ _) h3
  have hodd : Odd (3*u) := (by decide : Odd (3:ℕ)).mul ho
  rcases Cover.odd_divisor_split hpos huv hodd h0 with h|⟨_,_,h⟩
  · rw [← hg,hu,mul_comm 3,mul_comm (2^b)] at h
    have hu0 : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ hp)
    have h3' := Nat.dvd_of_mul_dvd_mul_left hu0 h
    exact False.elim ((by decide : ¬3 ∣ (2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow h3'))
  exact h

private theorem split {d N h : ℕ}
    (hd : d = 1 ∧ ¬(3 : ℤ) ∣ N ∨ d = 3 ∧ (3 : ℤ) ∣ N) (hs : N ∣ 3*2^h) :
    (d=1 ∨ d=3) ∧ ∃ a : ℕ, N=d*2^a := by
  rcases hd with ⟨rfl,h3⟩|⟨rfl,h3⟩
  · have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr
      (show ¬3 ∣ N by exact_mod_cast h3)).symm
    obtain ⟨a,-,ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hc.dvd_of_dvd_mul_left hs)
    exact ⟨Or.inl rfl,a,by simpa using ha⟩
  · obtain ⟨T,hT⟩ := (show 3 ∣ N by exact_mod_cast h3)
    have hTd : T ∣ 2^h := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) (hT ▸ hs)
    obtain ⟨a,-,ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hTd
    exact ⟨Or.inr rfl,a,by rw [hT,ha]⟩

private theorem residues {e d C G : ℕ} (hd : d = 1 ∨ d = 3) (hc : d^4*e=C)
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

private theorem size {n G N C X q : ℕ} (d : Cover.Data G N X C q)
    (hn : n = G*N) (hl : 10^15 < n) : 3*2^35 < N := by
  have hg : G^3 < 4*N := (Nat.le_mul_of_pos_left _ d.cpos).trans_lt d.size
  have hh : n^3 < 4*N^4 := by
    rw [hn,mul_pow]
    nlinarith only [Nat.mul_lt_mul_of_pos_right hg (pow_pos d.npos 3)]
  by_contra! h
  have := Nat.pow_le_pow_left h 4
  have := Nat.pow_le_pow_left hl.le 3
  omega

theorem associate {n j C : ℕ} (m : Form.Model n j)
    (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (D : Cover.Data m.G m.N m.X C m.q) :
    ∃ (a d e : ℕ) (f : Binary), (d=1 ∨ d=3) ∧ m.N=d*2^a ∧ 36 ≤ a ∧
      d^4*e=C ∧ f.disc=e ∧ f.Nonzero ∧ Odd f.c ∧ f.d = -(2^a:ℤ) ∧
      Witness e ∧ 229 ≤ e ∧ (Odd m.G → 568 ≤ e) := by
  have h0 : cpart n ∣ j := by
    simpa using cpart_dvd_prod (k := 0) (by norm_num) (by omega) (show j ≤ n by omega) hg
  have h3j : (3:ℤ) ∣ m.N → ¬(3:ℤ) ∣ (m.G:ℤ)*m.J := by
    intro h
    rw [show (m.G:ℤ)*m.J=j by exact_mod_cast m.col.symm]
    exact_mod_cast unit_col m.row m.gcd (by omega) h0 (by exact_mod_cast h)
  have h3x : (3:ℤ) ∣ m.N → (3:ℤ) ∣ m.X := by
    intro h
    exact_mod_cast (D.three (by exact_mod_cast h)).2
  have hlarge := size D m.row (i3_large_row hj hjn hg).2
  have h8 := Cover.eight m.support (by omega)
  have hN : (m.N:ℤ) ≠ 0 := by omega
  have hm : (m.N:ℤ)^2 ∣ 3*(m.J:ℤ)^3-3*m.X*m.J+m.q := by
    simpa [Form.Model.form] using Form.lattice m 1 0
  obtain ⟨d,f,hd,hc,ht,hf⟩ := raw hN (by exact_mod_cast h8) (by exact_mod_cast m.odd)
    m.left m.right hm (by exact_mod_cast Form.three_dvd_q m hj hjn hg) h3j h3x
  obtain ⟨hds,a,ha⟩ := split hd m.support
  have hd0 : (d : ℤ) ≠ 0 := by omega
  have hdsc : (d:ℤ)^4*f.disc = C := binary_disc hN (by exact_mod_cast D.eqn) hf
  have hfp : 0 < f.disc := pos_of_mul_pos_right
    (show 0 < (d:ℤ)^4*f.disc by rw [hdsc]; exact_mod_cast D.cpos) (by positivity)
  let e := f.disc.toNat
  have he : f.disc = e := (Int.toNat_of_nonneg hfp.le).symm
  have he0 : 0 < e := by omega
  have heq : d^4*e = C := by rw [he] at hdsc; exact_mod_cast hdsc
  have hne : f.Nonzero := by
    apply binary_nonzero hN hf
    intro r u hu
    exact Form.nonzero m hj hjn hg r u hu
  have hw := f.witness he0 he hc ht hne
  have hres := residues hds heq (D.mod_eight h8 m.oddX)
  obtain ⟨h229,h568⟩ := hw.bounds hres.1
  refine ⟨a,d,e,f,hds,ha,?_,heq,he,hne,hc,?_,hw,h229,fun h => h568 (hres.2 h)⟩
  · apply Nat.succ_le_of_lt
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rcases hds with rfl|rfl <;> omega
  · have htail := congrArg Binary.d hf
    simp only [Binary.change,Binary.scale,Binary.eval,original] at htail
    have ha' : (m.N:ℤ) = d*(2:ℤ)^a := by exact_mod_cast ha
    apply mul_left_cancel₀ (show 3*(d:ℤ)*(m.N:ℤ)^2 ≠ 0 by positivity)
    linear_combination -htail - 3*(m.N:ℤ)^2*ha'

private theorem odd_size {a n H e : ℕ} (hn : n = H*2^a) (hp : 0 < H)
    (he : 229 ≤ e) (h1 : Odd H → 568 ≤ e) (hz : 16*e*H^4 < 27*n)
    (u : ℕ) (hu : u ∣ n) (ho : Odd u) : 9088*u^4 < 27*n := by
  have hd : u ∣ H := ((Nat.coprime_two_right.mpr ho).pow_right a).dvd_of_dvd_mul_right
    (hn ▸ hu)
  rcases Nat.even_or_odd H with h|h
  · have h2u := (Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd
      (even_iff_two_dvd.mp h) hd
    have hh := Nat.mul_le_mul he (Nat.pow_le_pow_left (Nat.le_of_dvd hp h2u) 4)
    nlinarith only [hh,hz,Nat.zero_le (u^4)]
  · have hh := Nat.mul_le_mul (h1 h) (Nat.pow_le_pow_left (Nat.le_of_dvd hp hd) 4)
    nlinarith only [hh,hz]

end Hessian

/-- The discriminant e comes from an integral binary cubic without any
rational projective root and with a prescribed value at (0,1). -/
theorem i3_hessian_profile {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ (a d e : ℕ) (f : Hessian.Binary),
      (d=1 ∨ d=3) ∧ n=n.gcd j*d*2^a ∧ 36 ≤ a ∧ f.disc=e ∧ f.Nonzero ∧ Odd f.c ∧
      f.d = -(2^a:ℤ) ∧ Hessian.Witness e ∧ 229 ≤ e ∧ (Odd (n.gcd j) → 568 ≤ e) ∧
      16*e*(n.gcd j*d)^4 < 27*n ∧
      ∀ u : ℕ, u ∣ n → Odd u → 9088*u^4 < 27*n := by
  obtain ⟨m,C,_,D⟩ := Form.exists_data hj hjn hg
  obtain ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,hw,hl,hu⟩ := Hessian.associate m hj hjn hg D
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
  rw [← m.gcd]
  exact ⟨a,d,e,f,hd,hrow,ha,hnd,hc,ho,hf,hw,hl,hu,hsz,
    Hessian.odd_size hrow hpos hl (fun h => hu (Nat.odd_mul.mp h).1) hsz⟩

theorem i3_hessian_odd {n j u : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hu : u ∣ n) (ho : Odd u) : 9088*u^4 < 27*n := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := i3_hessian_profile hj hjn hg
  exact h u hu ho


end Erdos699I3
