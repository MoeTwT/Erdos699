module

public import Erdos699.CubicDescent

/-!
# An exact filter independent of the row number

The auxiliary equation bounds both k and d in terms of e alone. Excluding
one e excludes every C=e*w² with the required coprimality, for all rows.
-/

@[expose] public section
namespace Erdos699I3
namespace Lattice

def test (e : ℕ) : Bool :=
  (List.range ((4*e).sqrt+1)).any fun k =>
    decide (0 < k ∧ (e%4 = 1 → k%4 ≠ 2) ∧ (e%8 = 5 → k%8 ≠ 4)) &&
    (List.range (k+1)).any fun d =>
      let r := k^3 - 3*e*d^2
      decide (0 < d ∧ 0 < r ∧ r.sqrt^2 = r)

/-- This search is exhaustive for the necessary auxiliary equation. -/
theorem Witness.passes {e : ℕ} (h : Witness e) : test e = true := by
  obtain ⟨k,p,d,hk,hke,hp,hd,he,h4,h8⟩ := h
  have he0 : 0 < e := by have := pow_pos hk 2; omega
  have hp' := pow_pos hp 2
  have hl : 3*d^2 ≤ 4*k := by
    apply Nat.le_of_mul_le_mul_left _ he0
    have hh := Nat.mul_le_mul_right k hke
    nlinarith only [hh,he,hp']
  have hd' : d ≤ k := by
    by_contra! h
    have := Nat.pow_le_pow_left (Nat.succ_le_iff.mpr h) 2
    nlinarith only [hl,this,Nat.zero_le (k^2),hk]
  apply List.any_eq_true.mpr
  refine ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt'.mpr hke)),?_⟩
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true ⟨hk,h4,h8⟩, List.any_eq_true.mpr ?_⟩
  refine ⟨d,List.mem_range.mpr (Nat.lt_succ_of_le hd'),?_⟩
  apply decide_eq_true
  rw [show k^3-3*e*d^2 = p^2 by omega,Nat.sqrt_eq']
  exact ⟨hd,hp',rfl⟩

/-- Only nine values of e from 1 through 32 pass the necessary test. -/
theorem small {e : ℕ} (h : Witness e) (he : e ≤ 32) :
    e = 4 ∨ e = 6 ∨ e = 15 ∨ e = 16 ∨ e = 18 ∨ e = 20 ∨ e = 24 ∨ e = 27 ∨ e = 29 := by
  have ht : (List.range 33).filter test = [4,6,15,16,18,20,24,27,29] := by decide +kernel
  have hm : e ∈ (List.range 33).filter test :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),h.passes⟩
  rw [ht] at hm
  simpa using hm

end Lattice

private theorem four_squares (G : ℕ) :
    G^2%8 = 0 ∨ G^2%8 = 1 ∨ G^2%8 = 4 := by
  have h : G^2%8 = (G%8)^2%8 := by rw [sq,Nat.mul_mod, sq]
  rw [h]
  have hh := Nat.mod_lt G (by decide : 0 < 8)
  interval_cases G%8 <;> decide

/-- The auxiliary equation and its computable test apply to all square
factors coprime to the original cubic coordinate X. -/
theorem i3_lattice_profile {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ N X C q : ℕ, n = n.gcd j*N ∧ N ∣ 3*2^n.factorization 2 ∧
      Odd X ∧ Cover.Data (n.gcd j) N X C q ∧
      16*C*(n.gcd j)^4 < 27*n ∧ 24 ≤ C ∧ (Even (n.gcd j) → 29 ≤ C) ∧
      (∀ e w : ℕ, C = e*w^2 → X.Coprime w → Lattice.Witness e ∧ Lattice.test e = true) := by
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
  have ht (e w : ℕ) (heq : C = e*w^2) (hw : m.X.Coprime w) :=
    Lattice.witness m hj hjn hg he d heq hw
  have h24 : 24 ≤ C ∧ (Even m.G → 29 ≤ C) := by
    by_cases h32 : 32 < C
    · exact ⟨by omega,by omega⟩
    have hlist := Lattice.small (ht C 1 (by simp) (Nat.coprime_one_right _)) (by omega)
    have hmod := d.mod_eight (Cover.eight m.support hL) m.oddX
    have hs := four_squares m.G
    have hne := d.not_power_two ⟨_,m.support⟩ (by omega) he m.oddX hsmall
    have h1 := hne 2
    have h2 := hne 4
    norm_num at h1 h2
    refine ⟨by omega,?_⟩
    intro h
    obtain ⟨a,ha⟩ := h
    have hf : 4 ∣ m.G^2 := ⟨a^2,by rw [ha]; ring⟩
    omega
  have hJ : m.J ≤ m.N := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [← hn,← hc]
    omega
  have hX : 3*(m.J*(m.N-m.J)) = (n-1)*m.X := by
    have hh := m.left
    rw [show (m.G:ℤ)*m.N = n by exact_mod_cast hn.symm] at hh
    zify [hJ,show 1 ≤ n by omega]
    nlinarith only [hh]
  rw [← m.gcd]
  refine ⟨m.N,m.X,C,m.q,hn,m.support,m.oddX,d,?_,h24.1,h24.2,?_⟩
  · exact Cover.sharp d m.even hn (by omega) (Nat.add_sub_of_le hJ).symm hX
  · intro e w heq hw
    have hh := ht e w heq hw
    exact ⟨hh,hh.passes⟩

theorem i3_gcd_sharp {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    128*(n.gcd j)^4 < 9*n ∧ (Even (n.gcd j) → 464*(n.gcd j)^4 < 27*n) := by
  obtain ⟨_,_,C,_,-,-,-,-,hb,hc,he,-⟩ := i3_lattice_profile hj hjn hg
  constructor
  · have := Nat.mul_le_mul_right ((n.gcd j)^4) hc
    nlinarith only [hb,this]
  · intro h
    have := Nat.mul_le_mul_right ((n.gcd j)^4) (he h)
    nlinarith only [hb,this]

end Erdos699I3
