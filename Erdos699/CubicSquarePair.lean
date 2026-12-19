module

public import Erdos699.CubicForm

/-!
# Two simultaneous squares on a cubic row

Completing the square in G produces a second square in X at fixed C and N.
The positive factors of CX recover both the difference and the sum D ± 3t.
-/

@[expose] public section
namespace Erdos699I3

theorem Cover.Data.square_pair {G N X C q : ℕ} (d : Cover.Data G N X C q)
    (h : 2 ∣ N) (hn : 2 < G*N) :
    ∃ H t D : ℕ, N=2*H ∧ q=2*t ∧ 3*t<D ∧
      X^3=C*H^2+3*t^2 ∧ D^2=C*X+9*t^2 ∧
      X*D=3*t^2*G+C*H ∧ (D-3*t)*(D+3*t)=C*X ∧
      X^2 < D*H := by
  obtain ⟨H,hH⟩ := h
  have he := d.eqn
  rw [hH,mul_pow] at he
  rw [← mul_assoc C, mul_comm C, mul_assoc] at he
  have hq : 2 ∣ q := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ q^2 by omega)
  obtain ⟨t,ht⟩ := hq
  have hm := d.mono
  rw [ht,mul_pow] at he
  rw [ht,hH] at hm
  have he' : X^3=C*H^2+3*t^2 := by linarith only [he]
  have hm' : 3*t^2*G^2+2*C*H*G=C+3*X^2 := by linarith only [hm]
  have hs : (3*t^2*G+C*H)^2=X^2*(C*X+9*t^2) := by
    linear_combination 3*t^2*hm' - C*he'
  have hd : X ∣ 3*t^2*G+C*H :=
    (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨_,hs⟩
  obtain ⟨D,hD⟩ := hd
  rw [hD,mul_pow] at hs
  have hsq := Nat.eq_of_mul_eq_mul_left (pow_pos d.xpos 2) hs
  have hgt : 3*t < D := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    linarith only [hsq,Nat.mul_pos d.cpos d.xpos]
  refine ⟨H,t,D,hH,ht,hgt,he',hsq,hD.symm,?_,?_⟩
  · zify [hgt.le] at hsq ⊢
    linarith only [hsq]
  have h2 : 1 < H*G := by
    rw [hH] at hn
    linarith only [hn]
  apply Nat.lt_of_mul_lt_mul_left (a := X)
  have ht0 : 0 < t := by have := d.qpos; omega
  linarith only [congrArg (fun v : ℕ => v*H) hD,he',
    Nat.mul_lt_mul_of_pos_left h2 (pow_pos ht0 2)]

/-- All variables in the two squares belong to the same counterexample. -/
theorem i3_square_pair {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ H X C t D : ℕ, n=n.gcd j*(2*H) ∧ 0 < C ∧ 0 < t ∧ 3*t<D ∧
      X^3=C*H^2+3*t^2 ∧ D^2=C*X+9*t^2 ∧
      X*D=3*t^2*n.gcd j+C*H ∧ (D-3*t)*(D+3*t)=C*X ∧ X^2 < D*H := by
  obtain ⟨m,C,hN,d⟩ := Form.exists_data hj hjn hg
  obtain ⟨H,t,D,hH,ht,hgt,he,hs,hD,hf,hl⟩ := d.square_pair hN (by rw [← m.row]; omega)
  rw [← m.gcd]
  refine ⟨H,m.X,C,t,D,m.row.trans (by rw [hH]),d.cpos,?_,hgt,he,hs,hD,hf,hl⟩
  have := d.qpos
  omega

end Erdos699I3
