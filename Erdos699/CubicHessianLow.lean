module

public import Erdos699.CubicHessianNext
public import Erdos699.CubicU568Family
public import Erdos699.CubicDyadicClasses
import all Erdos699.CubicHessian

/-!
# A uniform lower bound and the possible discriminants below 1016

Odd divisors are constrained more strongly than arbitrary divisors.
When the row gcd is odd the discriminant is a multiple of eight. When it
is even we retain a factor of two in the size comparison.
-/

@[expose] public section
namespace Erdos699I3
namespace Hessian

def Low (e : ℕ) : Prop :=
  e=837 ∨ e=961

/-- If e is 13 modulo 16 and z is 1 modulo 8, the second square
would be congruent to 8 modulo 16. -/
theorem not_thirteen {e : ℕ} {z q : ℤ} (hz : z%8=1)
    (hq : (64:ℤ) ∣ z*(z^2+3*(e:ℤ))-q^2) : e%16 ≠ 13 := by
  intro he
  obtain ⟨t,ht⟩ : (8:ℤ) ∣ z-1 := by omega
  obtain ⟨r,hr⟩ : (16:ℤ) ∣ (e:ℤ)-13 := by omega
  have h16 : (16:ℤ) ∣ z*(z^2+3*(e:ℤ))-8 := by
    rw [show z=1+8*t by omega,show (e:ℤ)=13+16*r by omega]
    exact ⟨32*t^3+12*t^2+21*t+24*r*t+3*r+2,by ring⟩
  have hne : q^2%16 ≠ 8 := by
    rw [sq,Int.mul_emod]
    have := Int.emod_nonneg q (by decide : (16:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos q (by decide : (0:ℤ) < 16)
    interval_cases q%16 <;> decide
  omega

/-- A restriction on all dyadic multiples, including those beyond the
bounded list of reduced discriminants. -/
def OddParts (e : ℕ) : Prop :=
  (∀ k : ℕ, e ≠ 568*4^k) ∧
  ∀ v h : ℕ, Odd v → e=2^h*v → 127 ≤ v ∨ (v=79 ∧ ∃ k : ℕ, e=316*4^k)

private theorem odd_bound {a n G d e : ℕ} (hn : n=G*d*2^a) (hp : 0 < G*d)
    (he : 837 ≤ e) (h1 : Odd G → 1016 ≤ e) (hz : 16*e*(G*d)^4 < 27*n)
    (u : ℕ) (hu : u ∣ n) (ho : Odd u) : 16256*u^4 < 27*n := by
  have hd : u ∣ G*d := ((Nat.coprime_two_right.mpr ho).pow_right a).dvd_of_dvd_mul_right
    (hn ▸ hu)
  rcases Nat.even_or_odd G with h|h
  · have h2u := (Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd
      ((even_iff_two_dvd.mp h).mul_right d) hd
    have hh := Nat.mul_le_mul he (Nat.pow_le_pow_left (Nat.le_of_dvd hp h2u) 4)
    linarith only [hh,hz,Nat.zero_le (u^4)]
  · have hh := Nat.mul_le_mul (h1 h) (Nat.pow_le_pow_left (Nat.le_of_dvd hp hd) 4)
    linarith only [hh,hz]

theorem associate_low {n j C : ℕ} (m : Form.Model n j)
    (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (D : Cover.Data m.G m.N m.X C m.q) :
    ∃ (a d e : ℕ) (f : Binary), (d=1 ∨ d=3) ∧ m.N=d*2^a ∧ 36 ≤ a ∧
      d^4*e=C ∧ f.disc=e ∧ f.Nonzero ∧ Odd f.c ∧ f.d = -(2^a:ℤ) ∧
      Witness e ∧ OddParts e ∧ 837 ≤ e ∧ (e < 1016 → Low e) ∧ (Odd m.G → 1016 ≤ e) ∧
      (d:ℤ)^2*f.C=3*m.X := by
  obtain ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,hw,hl,hz⟩ :=
    associate_568 m hj hjn hg D
  have h8 : (8:ℤ) ∣ f.d := by
    rw [hf]
    exact dvd_neg.mpr (pow_dvd_pow 2 (show 3 ≤ a by omega))
  have hN8 : 8 ∣ m.N := by
    rw [hN]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (show 3 ≤ a by omega)) _
  obtain ⟨hm,hg8⟩ := residues hd he (D.mod_eight hN8 m.oddX)
  obtain ⟨hC,hq,hp⟩ := f.square_conditions D hd hN ha he ho hf hz
  have hv : f.Valid := ⟨ho,h8,hc⟩
  have hfamily : ∀ k : ℕ, e ≠ 568*4^k := fun _ =>
    f.exclude_568_family hv hnd ha hf hC hq hp
  have hparts : OddParts e := by
    refine ⟨hfamily,?_⟩
    intro v h hv' he'
    rcases le_or_gt 127 v with h'|h'
    · exact Or.inl h'
    rcases f.small_odd_part hv hnd hf (by omega) hC hq hp hv' he' h' with h''|⟨-,k,hk⟩
    · exact Or.inr h''
    exact (hfamily k hk).elim
  have hlow : e < 1016 → Low e := by
    intro hu
    rcases f.next_list hv hf hnd hw hl hu hm hC with h|h
    · subst e
      exact (f.not_568 hv (by simpa using hnd) ha hf hC hq hp).elim
    obtain ⟨q,hq⟩ := hq
    have := not_thirteen hC hq
    unfold Low
    omega
  refine ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,hw,hparts,?_,hlow,?_,hz⟩
  · unfold Low at hlow
    omega
  · intro h
    have := hg8 h
    unfold Low at hlow
    omega

end Hessian

theorem i3_hessian_low {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ (a d e : ℕ) (f : Hessian.Binary),
      (d=1 ∨ d=3) ∧ n=n.gcd j*d*2^a ∧ 36 ≤ a ∧ f.disc=e ∧ f.Nonzero ∧ Odd f.c ∧
      f.d = -(2^a:ℤ) ∧ Hessian.Witness e ∧ Hessian.OddParts e ∧ 837 ≤ e ∧ (e < 1016 → Hessian.Low e) ∧
      (Odd (n.gcd j) → 1016 ≤ e) ∧ 16*e*(n.gcd j*d)^4 < 27*n ∧
      13392*(n.gcd j)^4 < 27*n ∧ ∀ u : ℕ, u ∣ n → Odd u → 16256*u^4 < 27*n := by
  obtain ⟨m,C,_,D⟩ := Form.exists_data hj hjn hg
  obtain ⟨a,d,e,f,hd,hN,ha,he,hnd,hc,ho,hf,hw,hparts,hl,hlist,hodd,-⟩ := Hessian.associate_low m hj hjn hg D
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
  have hgb : 13392*m.G^4 < 27*n := by
    linarith only [hsz,Nat.mul_le_mul hl (Nat.pow_le_pow_left hgd 4)]
  rw [← m.gcd]
  exact ⟨a,d,e,f,hd,hrow,ha,hnd,hc,ho,hf,hw,hparts,hl,hlist,hodd,hsz,hgb,
    Hessian.odd_bound hrow (lt_of_lt_of_le D.gpos hgd) hl hodd hsz⟩

end Erdos699I3
