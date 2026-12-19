module

public import Erdos699.CubicCover

/-! # A second square attached to the cubic cover -/

@[expose] public section

namespace Erdos699I3.Cover

/-- Eliminate the row multiplier G from the cover's quadratic equation. -/
theorem Data.second_square {G N X C q : ℕ} (d : Data G N X C q) :
    ∃ T : ℕ, T^2 = 4*C*X+9*q^2 ∧ 2*X*T=3*q^2*G+2*C*N := by
  have hs : (3*q^2*G+2*C*N)^2=(2*X)^2*(4*C*X+9*q^2) := by
    have he := d.eqn
    have hm := d.mono
    zify at he hm ⊢
    linear_combination 3*q^2*hm - 4*C*he
  have hd : 2*X ∣ 3*q^2*G+2*C*N := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    exact ⟨_,hs⟩
  obtain ⟨T,hT⟩ := hd
  refine ⟨T, ?_, hT.symm⟩
  rw [hT, mul_pow] at hs
  have hx := d.xpos
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2*X)^2) hs


/-- A short positive residue of 2*G*X^2 modulo N divided by gcd(N,2*X). -/
theorem Data.short_square_residue {G N X C q : ℕ} (d : Data G N X C q)
    (hx : X*G ≤ N) (hq : q*G < 2*X) :
    ∃ T : ℕ, 0 < T ∧ T*G^2 < 8*N ∧
      2*X*T + C*N*(G*N) = 4*G*X^3+2*C*N := by
  obtain ⟨T,ht,he⟩ := d.second_square
  have hn := d.npos
  have hc := d.cpos
  have hp := d.xpos
  have hg := d.gpos
  refine ⟨T, ?_, ?_, ?_⟩
  · by_contra! h
    have : T=0 := by omega
    rw [this] at ht
    have : 0 < 4*C*X := by positivity
    nlinarith
  · have hu := Nat.mul_le_mul d.size.le hx
    have hv : q*G^2 ≤ 2*N := by
      nlinarith only [Nat.mul_le_mul_right G hq.le,hx]
    by_contra! h
    nlinarith only [Nat.pow_le_pow_left h 2, Nat.pow_le_pow_left hv 2,
      hu, congrArg (fun a : ℕ => a*G^4) ht, show 0 < N^2 by positivity]
  · have hd := d.eqn
    zify at hd he ⊢
    linear_combination he - G*hd

end Erdos699I3.Cover
