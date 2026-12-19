module

public import Erdos699.CubicTwist

/-!
# A stronger lower bound for the cubic parameter

The reduced norm bounds the search by k² ≤ 4e and 27d² ≤ 4k.
The proof of the parameter bound uses only e below 98.
-/
@[expose] public section
namespace Erdos699I3
namespace Lattice

def strongTest (e : ℕ) : Bool :=
  (List.range ((4*e).sqrt+1)).any fun k =>
    decide (0 < k ∧ (e%4 = 1 → k%4 ≠ 2) ∧ (e%8 = 5 → k%8 ≠ 4)) &&
    (List.range ((4*k/27).sqrt+1)).any fun d =>
      let r := k^3 - 27*e*d^2
      decide (0 < d ∧ 0 < r ∧ r.sqrt^2 = r)

/-- This search is exhaustive for the necessary auxiliary equation. -/
theorem StrongWitness.passes {e : ℕ} (h : StrongWitness e) : strongTest e = true := by
  obtain ⟨k,p,d,hk,hke,hp,hd,he,h4,h8⟩ := h
  have he0 : 0 < e := by have := pow_pos hk 2; omega
  have hp' := pow_pos hp 2
  have hl : 27*d^2 ≤ 4*k := by
    apply Nat.le_of_mul_le_mul_left _ he0
    have hh := Nat.mul_le_mul_right k hke
    nlinarith only [hh,he,hp']
  have hd' : d ≤ (4*k/27).sqrt := Nat.le_sqrt'.mpr (by omega)
  apply List.any_eq_true.mpr
  refine ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt'.mpr hke)),?_⟩
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true ⟨hk,h4,h8⟩, List.any_eq_true.mpr ?_⟩
  refine ⟨d,List.mem_range.mpr (Nat.lt_succ_of_le hd'),?_⟩
  apply decide_eq_true
  rw [show k^3-27*e*d^2 = p^2 by omega,Nat.sqrt_eq']
  exact ⟨hd,hp',rfl⟩

theorem small_strong {e : ℕ} (h : StrongWitness e) (he : e < 77) :
    e = 24 ∨ e = 52 ∨ e = 68 := by
  have ht : (List.range 77).filter strongTest = [24,52,68] := by decide +kernel
  have hm : e ∈ (List.range 77).filter strongTest :=
    List.mem_filter.mpr ⟨List.mem_range.mpr he,h.passes⟩
  rw [ht] at hm
  simpa using hm

def Eligible (C : ℕ) : Prop :=
  27 ∣ C ∨ ∀ e a : ℕ, C = e*(2^a)^2 → StrongWitness e

theorem Eligible.bound {C G : ℕ} (h : Eligible C) (hC : 0 < C)
    (hm : (C+3)%8 = (3*G^2)%8) : 77 ≤ C ∧ (Odd G → 216 ≤ C) := by
  have hs : G^2%8 = 0 ∨ G^2%8 = 1 ∨ G^2%8 = 4 := by
    have ht : G^2%8 = (G%8)^2%8 := by rw [sq,Nat.mul_mod, sq]
    rw [ht]
    have hh := Nat.mod_lt G (by decide : 0 < 8)
    interval_cases G%8 <;> decide
  have h8 : C%8 = 0 ∨ C%8 = 1 ∨ C%8 = 5 := by omega
  have low : 8 ∣ C → 216 ≤ C := by
    intro hc
    by_contra! ht
    rcases h with h|h
    · omega
    have h1 := small_strong (h (C/4) 1 (by norm_num; omega)) (by omega)
    have h2 := small_strong (h (C/16) 2 (by norm_num; omega)) (by omega)
    omega
  constructor
  · by_contra! ht
    have hnot : ¬ 8 ∣ C := by omega
    rcases h with h|h
    · omega
    have := small_strong (h C 0 (by simp)) ht
    omega
  · intro ho
    have := Cover.odd_square ho
    apply low
    omega

private theorem small98 {e : ℕ} (h : StrongWitness e) (he : e < 98) :
    e = 24 ∨ e = 52 ∨ e = 68 ∨ e = 77 ∨ e = 79 ∨ e = 80 := by
  have ht : (List.range 98).filter strongTest = [24,52,68,77,79,80] := by decide +kernel
  have hm : e ∈ (List.range 98).filter strongTest :=
    List.mem_filter.mpr ⟨List.mem_range.mpr he,h.passes⟩
  rw [ht] at hm
  simpa using hm

theorem large_odd {C G : ℕ}
    (h : (27 ∣ C ∧ C ≠ 216) ∨ ∀ e a : ℕ, C = e*(2^a)^2 → StrongWitness e)
    (hC : 0 < C) (hm : (C+3)%8 = (3*G^2)%8) (ho : Odd G) : 392 ≤ C := by
  have h8 := Cover.odd_square ho
  have hc : 8 ∣ C := by omega
  by_contra! ht
  rcases h with h|h
  · omega
  have h1 := small98 (h (C/4) 1 (by norm_num; omega)) (by omega)
  have h2 := small_strong (h (C/16) 2 (by norm_num; omega)) (by omega)
  have h3 := small_strong (h (C/64) 3 (by norm_num; omega)) (by omega)
  omega

end Lattice

namespace Cover
variable {G C : ℕ}

private theorem scaled_strong {u b : ℕ} (hg : 0 < G) (hb : 0 < b) (ho : Odd u)
    (hd : u ∣ b*G) (hc : 77*b^4 ≤ C) (hc' : Odd G → 392*b^4 ≤ C) :
    392*u^4 ≤ C*G^4 := by
  rcases Nat.even_or_odd G with h|h
  · have h2 : 2 ∣ b*G := dvd_mul_of_dvd_right (even_iff_two_dvd.mp h) _
    have hd' := (Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd h2 hd
    have hu := Nat.le_of_dvd (Nat.mul_pos hb hg) hd'
    have ht := Nat.pow_le_pow_left hu 4
    have h' := Nat.mul_le_mul_right (G^4) hc
    nlinarith only [ht,h',Nat.zero_le (u^4)]
  · have hu := Nat.le_of_dvd (Nat.mul_pos hb hg) hd
    have ht := Nat.pow_le_pow_left hu 4
    have h' := Nat.mul_le_mul_right (G^4) (hc' h)
    nlinarith only [ht,h']

end Cover


/-- The normalized cubic and the strengthened restrictions hold simultaneously. -/
theorem i3_strong_profile {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ N X C q : ℕ, n = n.gcd j*N ∧ N ∣ 3*2^n.factorization 2 ∧
      Odd X ∧ Cover.Data (n.gcd j) N X C q ∧ 3 ∣ q ∧
      16*C*(n.gcd j)^4 < 27*n ∧ 77 ≤ C ∧ (Odd (n.gcd j) → 392 ≤ C) ∧
      (∀ u : ℕ, u ∣ n → Odd u → 392*u^4 ≤ C*(n.gcd j)^4) ∧
      (∀ e w : ℕ, C = e*w^2 → X.Coprime w → Lattice.Witness e ∧ Lattice.test e = true) ∧
      (¬3 ∣ X → ∀ e w : ℕ, C = e*w^2 → X.Coprime w → Lattice.StrongWitness e) ∧
      (3 ∣ N → ∀ e w : ℕ, C = 81*e*w^2 → X.Coprime w → Lattice.StrongWitness e) := by
  obtain ⟨m,C,he,d⟩ := Form.exists_data hj hjn hg
  have hn := m.row
  have hc := m.col
  have hp := d.gpos
  have hl := (i3_large_row hj hjn hg).2
  have hnp := d.npos
  have hcp := d.cpos
  have hL : 12 < m.N := by
    by_contra! h
    have hn' := d.size
    have h1 : m.G ≤ m.G^3 := by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 3)
    have ht := Nat.le_mul_of_pos_left (m.G^3) hcp
    have := Nat.mul_le_mul (show m.G ≤ 48 by omega) h
    omega
  have hsmall : m.X < m.N := by
    apply Nat.lt_of_mul_lt_mul_left (a := m.G)
    have h1 : m.G ≤ m.G^2 := by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 2)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right m.X h1) (m.top.trans_eq hn)
  have hJ : m.J ≤ m.N := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [← hn,← hc]
    omega
  have hX : 3*(m.J*(m.N-m.J)) = (n-1)*m.X := by
    have hh := m.left
    rw [show (m.G:ℤ)*m.N = n by exact_mod_cast hn.symm] at hh
    zify [hJ,show 1 ≤ n by omega]
    nlinarith only [hh]

  have hq := Form.three_dvd_q m hj hjn hg
  have hco (a : ℕ) := (Nat.coprime_two_right.mpr m.oddX).pow_right a
  have hmain : Lattice.Eligible C := by
    by_cases hx : 3 ∣ m.X
    · exact Or.inl (d.factor27 hq hx)
    exact Or.inr fun _ a h => Lattice.strong m hj hjn hg he d h (hco a) hx
  have hmod := d.mod_eight (Cover.eight m.support hL) m.oddX
  have hb1 := (hmain.bound hcp hmod).1
  have hb2 : Odd m.G → 392 ≤ C := by
    apply Lattice.large_odd _ hcp hmod
    rcases hmain with h|h
    · exact Or.inl ⟨h,Lattice.Twist.not_dyadic m hj hjn hg he d 3⟩
    · exact Or.inr h
  have hK := (Nat.add_sub_of_le hJ).symm
  rw [← m.gcd]
  refine ⟨m.N,m.X,C,m.q,hn,m.support,m.oddX,d,hq,
    Cover.sharp d m.even hn (by omega) hK hX,hb1,hb2,?_,?_,?_,?_⟩
  · intro u hu ho
    have h0 : cpart n ∣ j := by
      simpa using cpart_dvd_prod (k := 0) (by norm_num) (by omega) (show j ≤ n by omega) hg
    have hdiv := Cover.odd_divisor_split (by omega) hu ho h0
    rw [← m.gcd] at hdiv
    rcases hdiv with h|⟨h,h3,hj3⟩
    · exact Cover.scaled_strong hp (by decide : 0 < 1) ho (by simpa) (by simpa) (by simpa)
    have hG3 : ¬ 3 ∣ m.G :=
      fun h => hj3 ((dvd_mul_of_dvd_left h m.J).trans (dvd_of_eq hc.symm))
    have hN3 : 3 ∣ m.N := (Nat.prime_three.coprime_iff_not_dvd.mpr hG3).dvd_of_dvd_mul_left
      (h3.trans (dvd_of_eq hn))
    obtain ⟨h81,-,-,-⟩ := d.large_factor m.support hL m.oddX hsmall hn hc hK hX h3 hj3
    obtain ⟨c,hc'⟩ := h81
    have hmain' : Lattice.Eligible c := by
      right
      intro e a hea
      apply Lattice.strong_scaled m hj hjn hg he d _ (hco a) hN3
      rw [hc',hea,mul_assoc]
    have hm' : (c+3)%8 = (3*m.G^2)%8 := by omega
    have h1 := (hmain'.bound (by omega) hm').1
    have h2 : Odd m.G → 392 ≤ c := by
      apply Lattice.large_odd _ (by omega) hm'
      right
      intro e a hea
      apply Lattice.strong_scaled m hj hjn hg he d _ (hco a) hN3
      rw [hc',hea,mul_assoc]
    exact Cover.scaled_strong hp (by decide : 0 < 3) ho h (by norm_num; omega)
      (fun hodd => by have := h2 hodd; norm_num; omega)
  · intro e w h hw
    have hh := Lattice.witness m hj hjn hg he d h hw
    exact ⟨hh,hh.passes⟩
  · exact fun hx _ _ h hw => Lattice.strong m hj hjn hg he d h hw hx
  · exact fun h3 _ _ h hw => Lattice.strong_scaled m hj hjn hg he d h hw h3

theorem i3_twist_bounds {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    1232*(n.gcd j)^4 < 27*n ∧ (∀ u : ℕ, u ∣ n → Odd u → 6272*u^4 < 27*n) := by
  obtain ⟨_,_,C,_,-,-,-,-,-,hb,hc,-,hu,-⟩ := i3_strong_profile hj hjn hg
  constructor
  · have := Nat.mul_le_mul_right ((n.gcd j)^4) hc
    nlinarith only [hb,this]
  · intro u hd ho
    nlinarith only [hb,hu u hd ho]

theorem i3_strong_bounds {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    1232*(n.gcd j)^4 < 27*n ∧ (∀ u : ℕ, u ∣ n → Odd u → 128*u^4 < n) := by
  obtain ⟨h,h'⟩ := i3_twist_bounds hj hjn hg
  exact ⟨h,fun u hd ho => by have := h' u hd ho; omega⟩

end Erdos699I3
