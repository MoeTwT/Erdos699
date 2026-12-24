module

public import Erdos699.CubicHessianLow
public import Erdos699.CubicDyadicLower
public import Erdos699.CubicSplitSquare
public import Erdos699.CubicFiveTwist
public import Erdos699.CubicU837Exclude
public import Erdos699.CubicU961Exclude
public import Erdos699.CubicNoSmooth
public import Erdos699.CubicU1016Exclude
public import Erdos699.CubicU1304Exclude
public import Erdos699.CubicU1384Exclude
public import Erdos699.CubicMarkedFamilies
public import Erdos699.CubicFloor1264
import all Erdos699.CubicHessianMinimum568

/-!
# Bounds on the normalized discriminant and all its dyadic reductions

All inequalities here apply to the same binary form. The stronger
unconditional lower bound 1509 uses both square tests for the original
form. The estimates after dyadic descent keep the extra power of four.
-/

@[expose] public section
namespace Erdos699I3
namespace Hessian

def OddFloor (e : ℕ) : Prop :=
  ∀ v h : ℕ, Odd v → e=2^h*v →
    127 ≤ v ∧ (Even h → 223 ≤ v ∧ (v%4=1 → 621 ≤ v) ∧ (v%8=1 → 1849 ≤ v))

/-- The same normalized discriminant avoids every listed family. -/
def AvoidsFamilies (e : ℕ) : Prop :=
  ∀ E p k r u : ℕ, (E,p) ∈ Binary.primeFamilies → 0 < r →
    Odd u → ¬ 3 ∣ u → e ≠ E*4^k*p^r*u^6

def ByParity (G e : ℕ) : Prop :=
  (Odd G → 8 ∣ e) ∧ (Even G → 1509 ≤ e) ∧ (G%4=2 → 3969 ≤ e)

private theorem parity_floor {G e : ℕ} (f : Binary) (hv : f.Valid) (hd : f.disc=e)
    (hl : 1016 ≤ e) (hr : (e+3)%8=(3*G^2)%8) (hne : e%16 ≠ 13)
    (hsplit : e%8=1 → 3969 ≤ e) : ByParity G e := by
  have hcases : (G%4=0 → e%16=5) ∧ (G%4=2 → e%8=1) ∧ (G%2=1 → 8 ∣ e) := by
    rw [Nat.mul_mod, Nat.pow_mod G] at hr
    have hh := Nat.mod_lt G (by decide : 0 < 8)
    generalize hx : G%8=r at *
    interval_cases r <;> norm_num at hr <;> omega
  have h2 (h : G%4=2) : 3969 ≤ e := hsplit (hcases.2.1 h)
  refine ⟨fun ho => hcases.2.2 (Nat.odd_iff.mp ho),?_,h2⟩
  intro hev
  rw [Nat.even_iff] at hev
  by_cases h : G%4=0
  · exact f.odd_gap hv hd hl (hcases.1 h)
  have := h2 (by omega)
  omega

theorem associate_floor {n j C : ℕ} (m : Form.Model n j)
    (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (D : Cover.Data m.G m.N m.X C m.q) :
    ∃ (a d e : ℕ) (f : Binary), (d=1 ∨ d=3) ∧ m.N=d*2^a ∧ 36 ≤ a ∧
      d^4*e=C ∧ f.disc=e ∧ f.Nonzero ∧ Odd f.c ∧ f.d = -(2^a:ℤ) ∧
      Witness e ∧ 1509 ≤ e ∧ DyadicLower e ∧ OddFloor e ∧ ByParity m.G e ∧
      (∀ k r : ℕ, e ≠ 229*4^k*5^r) ∧
      (∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ e) ∧
      AvoidsFamilies e ∧ (d:ℤ)^2*f.C=3*m.X := by
  obtain ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,hw,-,hl,hlist,-,hz⟩ :=
    associate_low m hj hjn hg D
  have h8 : (8:ℤ) ∣ f.d := by
    rw [hf]
    exact dvd_neg.mpr (pow_dvd_pow 2 (show 3 ≤ a by omega))
  have hv : f.Valid := ⟨ho,h8,hc⟩
  obtain ⟨hC,hq,hp⟩ := f.square_conditions D hd hN ha he ho hf hz
  have hdya := f.all_dyadic hv (by omega : 0 < e) hnd ha hf hC hq hp
  have hm : e%4=0 ∨ e%4=1 := by
    obtain ⟨q,hq⟩ := hq
    have := Binary.square_classes hC hq
    omega
  have hbound : 1016 ≤ e := by
    by_contra! hu
    rcases hlist hu with rfl|rfl
    · exact f.not_837 hv (by simpa using hnd) ha hf hC hq hp
    · exact f.not_961 hv (by simpa using hnd) ha hf hC hq hp
  have hN8 : 8 ∣ m.N := by
    rw [hN]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (show 3 ≤ a by omega)) _
  have hr : (e+3)%8=(3*m.G^2)%8 := by
    have := D.mod_eight hN8 m.oddX
    rcases hd with rfl|rfl <;> norm_num at he <;> omega
  have hfive (k r : ℕ) : e ≠ 229*4^k*5^r :=
    f.exclude_229_all_five hv hnd ha hf D hd he hz hC hq hp
  have hsplit := f.original_split hv hnd (by omega : 0 < e) ha hf hC hq hp
  have hne : e ≠ 1016 := by
    rintro rfl
    exact f.not_1016 hv (by simpa using hnd) ha hf hC hq hp
  have h1304 : e ≠ 1304 := by
    rintro rfl
    exact f.not_1304 hv (by simpa using hnd) ha hf hC hq hp
  have h1384 : e ≠ 1384 := by
    rintro rfl
    exact f.not_1384 hv (by simpa using hnd) ha hf hC hq hp
  have hfamilies : AvoidsFamilies e := by
    intro E p k r u hmem hpos hu hu3
    exact f.exclude_listed_families hv hnd hf D hd he hz hu hu3 hpos hmem
  obtain ⟨q,hq⟩ := hq
  have hcases := after_1016_frontier hw hbound hne (not_thirteen hC hq)
    (Binary.square_classes hC hq) hsplit hdya (f.odd_gap hv hnd hbound)
  exact ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,hw,by omega,hdya,fun _ _ => hdya.odd_part hm,
    parity_floor f hv hnd hbound hr (not_thirteen hC hq) hsplit,hfive,
    f.exists_large_prime hv hnd (by omega : 8 ≤ a) hf (by omega),hfamilies,hz⟩

end Hessian

/-- One profile for the original pair of binomial coefficients, retaining
the distinguished coefficient and the normalization factor. -/
theorem i3_hessian_floor {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ (a d e : ℕ) (f : Hessian.Binary),
      (d=1 ∨ d=3) ∧ n=n.gcd j*d*2^a ∧ 36 ≤ a ∧ f.disc=e ∧ f.Nonzero ∧ Odd f.c ∧
      f.d = -(2^a:ℤ) ∧ Hessian.Witness e ∧ 1509 ≤ e ∧
      Hessian.DyadicLower e ∧ Hessian.OddFloor e ∧ Hessian.ByParity (n.gcd j) e ∧
      (∀ k r : ℕ, e ≠ 229*4^k*5^r) ∧
      (∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ e) ∧
      Hessian.AvoidsFamilies e ∧
      16*e*(n.gcd j*d)^4 < 27*n ∧ 24144*(n.gcd j*d)^4 < 27*n ∧
      24144*(n.gcd j)^4 < 27*n ∧ ∀ u : ℕ, u ∣ n → Odd u → 24144*u^4 < 27*n := by
  obtain ⟨m,C,_,D⟩ := Form.exists_data hj hjn hg
  obtain ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,hw,hl,hdy,hop,hpar,hfive,hprime,hfamilies,-⟩ :=
    Hessian.associate_floor m hj hjn hg D
  have hn := m.row
  have hJ : m.J ≤ m.N := by
    apply Nat.le_of_mul_le_mul_left _ D.gpos
    rw [← hn,← m.col]
    omega
  have hX : 3*(m.J*(m.N-m.J)) = (n-1)*m.X := by
    have hh := m.left
    rw [show (m.G:ℤ)*m.N = n by exact_mod_cast hn.symm] at hh
    zify [hJ,show 1 ≤ n by omega]
    linarith only [hh]
  have hz := Cover.sharp D m.even hn (by omega) (Nat.add_sub_of_le hJ).symm hX
  have hsz : 16*e*(m.G*d)^4 < 27*n := by rw [← he] at hz; linarith only [hz]
  have hrow : n=m.G*d*2^a := hn.trans (by rw [hN,mul_assoc])
  have hgd : m.G ≤ m.G*d := Nat.le_mul_of_pos_right _ (by omega)
  have hfull : 24144*(m.G*d)^4 < 27*n := by
    linarith only [hsz,Nat.mul_le_mul_right ((m.G*d)^4) hl]
  have small (u : ℕ) (hu : u ∣ m.G*d) : 24144*u^4 < 27*n := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.le_of_dvd (D.gpos.trans_le hgd) hu) 4)) hfull
  rw [← m.gcd]
  refine ⟨a,d,e,f,hd,hrow,ha,hnd,hc,ho,hf,hw,hl,hdy,hop,hpar,hfive,hprime,hfamilies,hsz,hfull,
    small _ (dvd_mul_right _ _),?_⟩
  intro u hu huo
  apply small
  exact ((Nat.coprime_two_right.mpr huo).pow_right a).dvd_of_dvd_mul_right (hrow ▸ hu)

/-- The original discriminant has stronger bounds when the column is even. -/
theorem i3_by_parity {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    (Even (n.gcd j) → 24144*(n.gcd j)^4 < 27*n) ∧
    (n.gcd j%4=2 → 63504*(n.gcd j)^4 < 27*n) := by
  obtain ⟨a,d,e,f,hd,-,-,-,-,-,-,-,-,-,-,hpar,-,-,-,hl,-⟩ := i3_hessian_floor hj hjn hg
  have hg' := Nat.pow_le_pow_left
    (Nat.le_mul_of_pos_right (n.gcd j) (show 0 < d by omega)) 4
  have hb := lt_of_le_of_lt (Nat.mul_le_mul_left (16*e) hg') hl
  constructor
  · intro h
    linarith only [hb,Nat.mul_le_mul_right ((n.gcd j)^4) (hpar.2.1 h)]
  · intro h
    linarith only [hb,Nat.mul_le_mul_right ((n.gcd j)^4) (hpar.2.2 h)]

end Erdos699I3
