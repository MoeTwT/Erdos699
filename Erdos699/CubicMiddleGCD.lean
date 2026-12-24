module

public import Erdos699.CubicDiscriminantGCD
import all Erdos699.CubicDiscriminantGCD

/-!
# Exact common factor of the discriminant and the square of X

Write (n−2)/2 = AB and X = Ar, with B the full middle group.
The normalized discriminant satisfies gcd(d⁴e,X²) = r² gcd(3,A).
The possible extra factor of three comes from the endpoint group A.
-/

@[expose] public section
namespace Erdos699I3.Hessian.ColumnData

variable {n j G a d e X A B r V u : ℕ}

private theorem factors (h : ColumnData n j G a d e X)
    (hAB : n-2=2*(A*B)) (hB : B ∣ j-1) (hx : X=A*r) :
    ∃ V : ℕ, G^2*X=3+B^2*V ∧ d^4*e=r^2*V ∧
      (n-1)*(B^2*V)=3*((j-1)*(n-j-1)) := by
  have hj := h.col
  have hjn := h.half
  obtain ⟨Q,hQ,hq⟩ := h.diff
  have hleft : (n-1)*Q=3*((j-1)*(n-j-1)) := by
    have h₁ := h.left
    rw [mul_assoc (n-1),hQ] at h₁
    zify [show 1 ≤ n by omega,show 1 ≤ j by omega,show j ≤ n by omega,
      show 1 ≤ n-j by omega] at h₁ ⊢
    linear_combination -h₁
  have hBn : B ∣ n-2 := by rw [hAB]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hBc : B ∣ n-j-1 := by rw [show n-j-1=n-2-(j-1) by omega]; exact Nat.dvd_sub hBn hB
  have hco : B.Coprime (n-1) := by
    apply Nat.Coprime.of_dvd_left hBn
    rw [show n-1=n-2+1 by omega,Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hb2 : B^2 ∣ Q := by
    apply (hco.pow_left 2).dvd_of_dvd_mul_left
    rw [hleft,sq]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hB hBc) _
  obtain ⟨V,hV⟩ := hb2
  rw [hV] at hQ hq hleft
  refine ⟨V,hQ,?_,hleft⟩
  apply Nat.eq_of_mul_eq_mul_right (pow_pos (show 0 < n-2 by omega) 2)
  rw [← hq,hx,hAB]
  ring

/-- After the square r² is taken out, a common factor with A²
is either one or exactly three. -/
private theorem common (h : ColumnData n j G a d e X)
    (hAB : n-2=2*(A*B)) (hB : B ∣ j-1) (hc : A ∣ j*(n-j)) (hx : X=A*r)
    (hV : G^2*X=3+B^2*V) : V.gcd (A^2)=Nat.gcd 3 A := by
  have hj := h.col
  have hjn := h.half
  have hA : A ∣ G^2*X := by rw [hx]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hlim : V.gcd (A^2) ∣ 9 := by
    have h₁ : V.gcd (A^2) ∣ (G^2*X)^2 :=
      (Nat.gcd_dvd_right _ _).trans (pow_dvd_pow_of_dvd hA 2)
    rw [show (G^2*X)^2=9+V*(B^2*(G^2*X+3)) by linear_combination (G^2*X+3)*hV] at h₁
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)).mp h₁
  obtain ⟨k,hk,hk'⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (show V.gcd (A^2) ∣ 3^2 from hlim)
  by_cases h3 : 3 ∣ A
  · rw [Nat.gcd_eq_left h3]
    have hAn : 3 ∣ n-2 := by rw [hAB]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h3 _) _
    have h9 : 9 ∣ G^2*X := by
      have hco : Nat.Coprime 9 (n-1) :=
        (Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬ 3 ∣ n-1 by omega)).pow_left 2
      apply hco.dvd_of_dvd_mul_left
      rw [← mul_assoc,← h.left,mul_assoc]
      exact Nat.mul_dvd_mul (dvd_refl 3) (h3.trans hc)
    have hb3 : ¬ 3 ∣ B := by
      intro hb
      have := hb.trans hB
      rcases Nat.prime_three.dvd_mul.mp (h3.trans hc) with h|h <;> omega
    have hv : 3 ∣ V := (Nat.prime_three.dvd_mul.mp
      (show 3 ∣ B^2*V by omega)).resolve_left (fun h0 => hb3 (Nat.prime_three.dvd_of_dvd_pow h0))
    have hv9 : ¬ 9 ∣ V := by
      intro hv9
      have := dvd_mul_of_dvd_right hv9 (B^2)
      omega
    have h3g := Nat.dvd_gcd hv (dvd_pow h3 (by decide : 2 ≠ 0))
    have h9g : ¬ 9 ∣ V.gcd (A^2) := fun hd => hv9 (hd.trans (Nat.gcd_dvd_left _ _))
    rw [hk'] at h3g h9g ⊢
    interval_cases k
    · exact ((by decide : ¬ 3 ∣ 3^0) h3g).elim
    · rfl
    · exact (h9g (by decide)).elim
  · rw [(Nat.prime_three.coprime_iff_not_dvd.mpr h3).gcd_eq_one]
    have h3g : ¬ 3 ∣ V.gcd (A^2) := fun hd =>
      h3 (Nat.prime_three.dvd_of_dvd_pow (hd.trans (Nat.gcd_dvd_right _ _)))
    rw [hk'] at h3g ⊢
    interval_cases k
    · rfl
    · exact (h3g (by decide)).elim
    · exact (h3g (by decide)).elim

/-- Exact factorization and common part, with no square-class restrictions. -/
theorem exact_gcd (h : ColumnData n j G a d e X)
    (hAB : n-2=2*(A*B)) (hB : B ∣ j-1) (hc : A ∣ j*(n-j)) (hx : X=A*r) :
    (d^4*e).gcd (X^2)=r^2*Nat.gcd 3 A ∧
      ∃ V : ℕ, G^2*X=3+B^2*V ∧ d^4*e=r^2*V ∧ V.gcd (A^2)=Nat.gcd 3 A := by
  obtain ⟨V,hV,he,-⟩ := h.factors hAB hB hx
  have hcommon := h.common hAB hB hc hx hV
  refine ⟨?_,V,hV,he,hcommon⟩
  rw [he,hx,mul_comm A r,mul_pow,Nat.gcd_mul_left,hcommon]

/-- The entire cube is already present in the short quotient r. -/
theorem cube_dvd_residual (h : ColumnData n j G a d e X)
    (hAB : n-2=2*(A*B)) (hB : B ∣ j-1) (hc : A ∣ j*(n-j)) (hx : X=A*r)
    (hu : Odd u) (hu3 : ¬ 3 ∣ u) (heu : u^6 ∣ e)
    (hs : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ X) : u^3 ∣ r := by
  have hX := h.cube_dvd hu hu3 heu hs
  have hg : (u^3)^2 ∣ (d^4*e).gcd (X^2) := by
    apply Nat.dvd_gcd _ (pow_dvd_pow_of_dvd hX 2)
    rw [← pow_mul]
    exact dvd_mul_of_dvd_right heu _
  rw [(h.exact_gcd hAB hB hc hx).1] at hg
  have hco : u.Coprime (Nat.gcd 3 A) :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr hu3).symm.of_dvd_right (Nat.gcd_dvd_left _ _)
  exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (((hco.pow_left 3).pow_left 2).dvd_of_dvd_mul_right hg)

end Erdos699I3.Hessian.ColumnData

namespace Erdos699I3

/-- The common part is pinned down by the full middle group of the
original column, with no hypotheses on prime support. -/
theorem i3_middle_discriminant_gcd {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    let B := ((n-2)/2).gcd (j-1)
    ∃ a d e X A r V : ℕ, Hessian.ColumnData n j (n.gcd j) a d e X ∧
      n-2=2*(A*B) ∧ X=A*r ∧ (n.gcd j)^2*X=3+B^2*V ∧ d^4*e=r^2*V ∧
      (d^4*e).gcd (X^2)=r^2*Nat.gcd 3 A ∧ V.gcd (A^2)=Nat.gcd 3 A ∧
      ∀ u : ℕ, Odd u → ¬ 3 ∣ u → u^6 ∣ e →
        (∀ p : ℕ, p.Prime → p ∣ u → p ∣ X) → u^3 ∣ r := by
  obtain ⟨a,d,e,X,h,-⟩ := i3_inert_columns hj hjn hg
  obtain ⟨h4,-⟩ := i3_constraints hj hjn hg
  let B := ((n-2)/2).gcd (j-1)
  obtain ⟨-,A,r,-,-,hAB,hac,heq,-⟩ := i3_middle_group hj hjn hg
  change (n-2)/2=A*B at hAB
  have hAB' : n-2=2*(A*B) := by omega
  have hB : B ∣ j-1 := Nat.gcd_dvd_right _ _
  have hx : X=A*r := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (show 0 < n-1 by omega)
      (pow_pos (Nat.gcd_pos_of_pos_right n (show 0 < j by omega)) 2))
    linear_combination heq - h.left
  obtain ⟨hgc,V,hv,he,hcommon⟩ := h.exact_gcd hAB' hB hac hx
  exact ⟨a,d,e,X,A,r,V,h,hAB',hx,hv,he,hgc,hcommon,
    fun _ hu hu3 heu hs => h.cube_dvd_residual hAB' hB hac hx hu hu3 heu hs⟩

end Erdos699I3
