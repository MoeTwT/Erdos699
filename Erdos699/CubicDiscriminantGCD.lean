module

public import Erdos699.CubicInertColumns
public import Erdos699.CubicMiddleGroup

/-!
# The common part of the cubic discriminant and the column coordinate

A square dividing the discriminant and supported on odd prime factors of X
away from three has its square root dividing X. The exact gcd is dictated
by the residual quotient r of the full middle group.
-/

@[expose] public section
namespace Erdos699I3.Hessian.ColumnData

/-- Retain the two row identities for any choice of normalized coordinates. -/
theorem of_model {n j C a d e : ℕ} (m : Form.Model n j)
    (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (D : Cover.Data m.G m.N m.X C m.q) (hd : d=1 ∨ d=3) (hN : m.N=d*2^a)
    (he : d^4*e=C) : ColumnData n j m.G a d e m.X := by
  have hn' : (n:ℤ)=(m.G:ℤ)*m.N := by exact_mod_cast m.row
  have hj' : (j:ℤ)=(m.G:ℤ)*m.J := by exact_mod_cast m.col
  have htr := (i3_constraints hj hjn hg).2.2.2
  have he0 : 0 < e := Nat.pos_of_mul_pos_left (show 0 < d^4*e by rw [he]; exact D.cpos)
  refine ⟨hj,hjn,hd,m.row.trans (by rw [hN,mul_assoc]),he0,?_,?_,(dvd_mul_left _ _).trans htr⟩
  · zify [show j ≤ n by omega,show 1 ≤ n by omega]
    rw [hn',hj']
    linear_combination (m.G:ℤ)^2*m.left
  · rw [he]
    have hh := D.eqn
    have hm := D.mono
    zify [show 2 ≤ n by omega] at hh hm ⊢
    rw [hn']
    linear_combination (m.G:ℤ)^2*hh+hm

variable {n j G a d e X u : ℕ}

private theorem diff (h : ColumnData n j G a d e X) :
    ∃ Q : ℕ, G^2*X=3+Q ∧ 4*X^2*Q=d^4*e*(n-2)^2 := by
  have hj := h.col
  have hjn := h.half
  have hX : 0 < X := Nat.pos_of_mul_pos_left (show 0 < (n-1)*G^2*X by
    rw [← h.left]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
  have hle : 3 ≤ G^2*X := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*X^2 by positivity)
    linarith only [h.right,Nat.zero_le (d^4*e*(n-2)^2)]
  obtain ⟨Q,hQ⟩ := Nat.exists_eq_add_of_le hle
  exact ⟨Q,hQ,by linear_combination h.right - 4*X^2*hQ⟩

/-- Exact divisibility at any collection of primes shared with X. -/
theorem square_dvd (h : ColumnData n j G a d e X) (hu : Odd u) (hu3 : ¬ 3 ∣ u)
    (heu : u^2 ∣ e) (hs : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ X) : u ∣ X := by
  obtain ⟨Q,hQ,he⟩ := h.diff
  have hco : u.Coprime Q := by
    apply Nat.coprime_of_dvd
    intro p hp hpu hpQ
    have hp3 : p ∣ 3 := by
      apply (Nat.dvd_add_left hpQ).mp
      rw [← hQ]
      exact dvd_mul_of_dvd_right (hs p hp hpu) _
    exact hu3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3 ▸ hpu)
  have h2 : u.Coprime 4 := (Nat.coprime_two_right.mpr hu).pow_right 2
  apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
  apply (h2.pow_left 2).dvd_of_dvd_mul_left
  apply (hco.pow_left 2).dvd_of_dvd_mul_right
  rw [he]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right heu _) _

/-- All of u³ divides X, even when u has repeated prime factors. -/
theorem cube_dvd (h : ColumnData n j G a d e X) (hu : Odd u) (hu3 : ¬ 3 ∣ u)
    (heu : u^6 ∣ e) (hs : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ X) : u^3 ∣ X := by
  apply h.square_dvd hu.pow (fun hd => hu3 (Nat.prime_three.dvd_of_dvd_pow hd))
  · rwa [← pow_mul]
  · exact fun p hp hd => hs p hp (hp.dvd_of_dvd_pow hd)

end Erdos699I3.Hessian.ColumnData
