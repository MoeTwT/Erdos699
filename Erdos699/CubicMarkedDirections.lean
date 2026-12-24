module

public import Erdos699.CubicHessianInert

/-!
# Simultaneous modular roots in a shortest direction

A single reduced norm solution must account for every positive divisor
of 27 times the original last coefficient. A polynomial identity supplies
a root of the depressed cubic without inverting a leading coefficient.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Binary

private theorem coprime_coord {p : ℕ} (hp : p.Prime) {y : ℤ} (hy : ¬(p:ℤ) ∣ y) :
    IsCoprime (p:ℤ) y := by
  rw [Int.isCoprime_iff_nat_coprime]
  apply hp.coprime_iff_not_dvd.mpr
  exact fun h => hy (Int.natAbs_dvd_natAbs.mp h)

set_option maxHeartbeats 2500000 in
/-- The marked coordinate gives an integral point on the depressed cubic
modulo the full marked value times 27, including its repeated prime factors. -/
theorem marked_identity (f : Binary) (u v s t : ℤ) :
    let g := f.change u v s t
    let z := (f.b*u+2*f.c*v)*(u*t-v*s)
    z^3-3*g.A*z+g.P =
      27*f.d*(u*t-v*s)^3*(u*(f.a*u+f.b*v)^2+f.c*v^2*(f.a*u+f.b*v)-f.a*f.d*v^3) := by
  simp only [A,P,change,eval]
  ring

private theorem nat_residue {p : ℕ} (hp : 0 < p) (x : ℤ) :
    ∃ z : ℕ, z < p ∧ (z:ℤ) ≡ x [ZMOD (p:ℤ)] := by
  have hp0 : (0:ℤ) < p := by exact_mod_cast hp
  have hz := Int.emod_nonneg x hp0.ne'
  have hl := Int.emod_lt_of_pos x hp0
  exact ⟨(x%p).toNat,by omega,by rw [Int.toNat_of_nonneg hz]; exact Int.mod_modEq _ _⟩

/-- A modular root exists for each divisor of the marked value times 27. -/
private theorem short_root_nat (f : Binary) {p : ℕ} (hp : 0 < p) (hd : (p:ℤ) ∣ 27*f.d)
    {u v s t : ℤ} (hk : 0 < (f.change u v s t).A) :
    let g := f.change u v s t
    ∃ z : ℕ, z < p ∧ (z^3+g.P.natAbs)%p=(3*g.A.toNat*z)%p := by
  let g := f.change u v s t
  change 0 < g.A at hk
  let x := (f.b*u+2*f.c*v)*(u*t-v*s)
  have hx : (p:ℤ) ∣ x^3-3*g.A*x+g.P := by
    rw [show x^3-3*g.A*x+g.P=_ from f.marked_identity u v s t]
    exact (hd.mul_right _).mul_right _
  have hx' : ∃ y : ℤ, (p:ℤ) ∣ y^3-3*g.A*y+|g.P| := by
    rcases le_total 0 g.P with h|h
    · exact ⟨x,by rwa [abs_of_nonneg h]⟩
    · refine ⟨-x,?_⟩
      rw [abs_of_nonpos h,show (-x)^3-3*g.A*(-x)+ -g.P = -(x^3-3*g.A*x+g.P) by ring]
      exact dvd_neg.mpr hx
  obtain ⟨y,hy⟩ := hx'
  obtain ⟨z,hz,hzy⟩ := nat_residue hp y
  refine ⟨z,hz,?_⟩
  change z^3+g.P.natAbs ≡ 3*g.A.toNat*z [MOD p]
  apply Int.natCast_modEq_iff.mp
  push_cast
  rw [Int.toNat_of_nonneg hk.le]
  have hy' : y^3+|g.P| ≡ 3*g.A*y [ZMOD (p:ℤ)] := by
    symm
    rw [Int.modEq_iff_dvd,show y^3+|g.P|-3*g.A*y=y^3-3*g.A*y+|g.P| by ring]
    exact hy
  exact ((hzy.pow 3).add (Int.ModEq.refl _)).trans (hy'.trans (hzy.symm.mul_left _))

/-- The quadratic test needs only a single residue, independently of the
size or factorization of the discriminant. -/
def inertCheck (p E : ℕ) : Bool :=
  (List.range p).all fun z => decide ((z^2+3*E)%p ≠ 0)

theorem inertCheck_sound {p E : ℕ} (hp : p.Prime) (h : inertCheck p E = true) :
    Inert p E := by
  intro x y hxy
  by_contra hy
  obtain ⟨a,b,hab⟩ := coprime_coord hp hy
  obtain ⟨z,hz,hzx⟩ := nat_residue hp.pos (b*x)
  have hzy : (z:ℤ)*y ≡ x [ZMOD (p:ℤ)] := by
    apply (hzx.mul_right _).trans
    apply Int.modEq_iff_dvd.mpr
    exact ⟨a*x,by linear_combination -x*hab⟩
  have hdiv : (p:ℤ) ∣ (z:ℤ)^2+3*E := by
    apply (coprime_coord hp hy).pow_right (n:=2) |>.dvd_of_dvd_mul_right
    apply Int.modEq_zero_iff_dvd.mp
    rw [add_mul,← mul_pow]
    exact ((hzy.pow 2).add (Int.ModEq.refl _)).trans (Int.modEq_zero_iff_dvd.mpr hxy)
  have hn : p ∣ z^2+3*E := by exact_mod_cast hdiv
  exact (of_decide_eq_true (List.all_eq_true.mp h z (List.mem_range.mpr hz))) (Nat.mod_eq_zero_of_dvd hn)

/-- A shortest direction has positive leading coefficient in absolute
value, and a positive absolute depressed constant. The last two tests
check irreducibility over the integers and simultaneous local roots. -/
def directionCheck (E : ℕ) (ps : List ℕ) : Bool :=
  (List.range (E.sqrt+1)).any fun k =>
    (List.range ((4*k/27).sqrt+1)).any fun a =>
      let r := (4*k^3-27*E*a^2).sqrt
      decide (0 < a ∧ 0 < r ∧ 4*k^3=r^2+27*E*a^2 ∧
        (3 ∣ k → 27 ∣ r) ∧ (E%8=1 → 2 ∣ a)) &&
      ((List.range ((4*k).sqrt+1)).all fun z =>
         decide (z^3+r ≠ 3*k*z ∧ z^3 ≠ 3*k*z+r)) &&
      (ps.all fun p => (List.range p).any fun z => decide ((z^3+r)%p=(3*k*z)%p))

theorem directionCheck_sound (f : Binary) {E : ℕ} {ps : List ℕ} (hv : f.Valid)
    (hE : 0 < E) (hd : f.disc=E)
    (hp : ∀ p ∈ ps, 0 < p ∧ (p:ℤ) ∣ 27*f.d) :
    directionCheck E ps = true := by
  obtain ⟨u,v,s,t,hu,hk,hk2⟩ := f.reduce hE hd
  let g := f.change u v s t
  have hgi : g.Nonzero := f.change_nonzero hv.2.2 hu
  have hgd : g.disc=E := by simp [g,change_disc,hu,hd]
  have hga : g.a ≠ 0 := by simpa [eval] using hgi 1 0 (Or.inl one_ne_zero)
  have hgp : g.P ≠ 0 := by simpa using g.depressed hgi 0
  have heq := g.norm
  rw [hgd] at heq
  change 0 < g.A at hk
  change g.A^2 ≤ (E:ℤ) at hk2
  have hkN : g.A.toNat^2 ≤ E := by zify; rwa [Int.toNat_of_nonneg hk.le]
  have hn : 4*g.A.toNat^3=g.P.natAbs^2+27*E*g.a.natAbs^2 := by
    zify
    rw [Int.toNat_of_nonneg hk.le,sq_abs,sq_abs]
    exact heq
  have hpp := Int.natAbs_pos.mpr hgp
  have hal : 27*g.a.natAbs^2 < 4*g.A.toNat := by
    apply Nat.lt_of_mul_lt_mul_left (a:=E)
    nlinarith only [Nat.mul_le_mul_left g.A.toNat hkN,hn,pow_pos hpp 2]
  have hr : 4*g.A.toNat^3-27*E*g.a.natAbs^2=g.P.natAbs^2 := by omega
  apply List.any_eq_true.mpr
  refine ⟨g.A.toNat,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr (by rwa [← sq]))),?_⟩
  apply List.any_eq_true.mpr
  refine ⟨g.a.natAbs,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr ?_)),?_⟩
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 27)).mpr
    rw [← sq]
    omega
  dsimp only
  rw [hr,Nat.sqrt_eq',Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨decide_eq_true ⟨Int.natAbs_pos.mpr hga,hpp,hn,?_,?_⟩,?_⟩,?_⟩
  · intro h
    exact Int.natAbs_dvd_natAbs.mpr (g.three (by omega))
  · intro h
    exact Int.natAbs_dvd_natAbs.mpr (f.even_eval hd hv.1 hv.2.1 h u v)
  · apply List.all_eq_true.mpr
    intro z _
    apply decide_eq_true
    have hz := g.depressed hgi z
    have hm := g.depressed hgi (-z)
    rw [show (-(z:ℤ))^3 = -(z:ℤ)^3 by ring] at hm
    constructor <;> intro h <;> zify at h <;>
      rw [Int.toNat_of_nonneg hk.le] at h <;>
      rcases le_total 0 g.P with hs|hs <;>
      first | (rw [abs_of_nonneg hs] at h; first | exact hz (by linarith only [h]) | exact hm (by linarith only [h]))
            | (rw [abs_of_nonpos hs] at h; first | exact hz (by linarith only [h]) | exact hm (by linarith only [h]))
  · apply List.all_eq_true.mpr
    intro p hm
    obtain ⟨hpr,hpd⟩ := hp p hm
    obtain ⟨z,hz,hz'⟩ := f.short_root_nat hpr hpd hk
    exact List.any_eq_true.mpr ⟨z,List.mem_range.mpr hz,decide_eq_true hz'⟩

end Erdos699I3.Hessian.Binary
