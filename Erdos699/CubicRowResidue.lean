module

public import Erdos699.CubicSharpResidue
public import Erdos699.CubicFrontier

/-!
# A residue modulo the square of half the row

The second root D on the cover can be recovered from n and j alone.
The remainder of a quartic modulo (n/2)² lies in a short interval of
length less than 9n/8. Reducing again modulo 2n gives a second test
whose input is just 9j⁴.
-/

@[expose] public section
namespace Erdos699I3
namespace Cover

private theorem polynomial {m j A R b : ℤ}
    (hA : A - 3*j^2 = 2*m*(A-3*j))
    (hb : b + R = 3*A) (hr : R+m*b=A^2) :
    R ≡ 9*j^4+9*m*j^2*(j-1)*(5*j+1) [ZMOD m^2] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨b-6*(A-3*j)*(A+5*j^2-2*j-1),?_⟩
  linear_combination -(A+3*j^2+3*m*(A+5*j^2-2*j-1))*hA + m*hb - (m+1)*hr

theorem SharpResidue.row_remainder {G H X C t D a n j : ℕ} (d : SharpResidue G H X C t D a)
    (hj : 3 < j) (hn : 16 ≤ n) (h8 : 8 ∣ n) (hr : n = G*(2*H))
    (hc : 3*(j*(n-j)) = (n-1)*(G^2*X)) (hjn : j ≤ n) :
    let m := n/2
    let R := G^3*D
    (9*j^4+9*m*j^2*(j-1)*(5*j+1)) % (m^2) = R ∧
    (9*j^4) % (2*n) = R ∧ 0 < R ∧ 8*R < 9*n ∧ 2*(G^2*X)^2 < n*R := by
  let m := n/2
  have hm : n = 2*m := by unfold m; omega
  have h0 : m = G*H := by linarith only [hm,hr]
  have ha : G^2*a + G^3*D = 3*(G^2*X) := by linear_combination G^2*d.linear
  have hb : G^3*D + m*(G^2*a) = (G^2*X)^2 := by
    rw [h0]
    linear_combination G^3*d.quotient
  have hp : 0 < G^3*D := Nat.mul_pos (pow_pos d.gpos _) (by have := d.dlarge; omega)
  have hu : 8*(G^3*D) < 9*n := by
    linarith only [Nat.mul_lt_mul_of_pos_left d.upper d.gpos,hr]
  have hl : 2*(G^2*X)^2 < n*(G^3*D) := by
    rw [hr]
    linarith only [Nat.mul_lt_mul_of_pos_left d.lower (pow_pos d.gpos 4)]
  have he : G^3*D ≡ 9*j^4+9*m*j^2*(j-1)*(5*j+1) [MOD m^2] := by
    rw [← Int.natCast_modEq_iff]
    push_cast [Nat.cast_sub (show 1 ≤ j by omega)]
    zify [hjn,show 1 ≤ n by omega] at hc ha hb hm
    apply polynomial _ ha hb
    rw [hm] at hc
    linarith only [hc]
  have hsmall : G^3*D < m^2 := by nlinarith
  have hr' : G^3*D ≡ 9*j^4 [MOD 2*n] := by
    have h4 : 4 ∣ m := by omega
    have hdiv : 2*n ∣ m^2 := by rw [hm,← mul_assoc,sq]; exact Nat.mul_dvd_mul_right h4 _
    have hd : 4 ∣ j^2*(j-1)*(5*j+1) := by
      rcases Nat.even_or_odd j with ⟨k,hk⟩|⟨k,hk⟩
      · rw [hk,show (k+k)^2=4*k^2 by ring]
        exact ((dvd_mul_right _ _).mul_right _).mul_right _
      · rw [show j-1=2*k by omega,show 5*j+1=2*(5*k+3) by omega]
        exact ⟨j^2*k*(5*k+3),by ring⟩
    have hmul : 2*n ∣ 9*m*j^2*(j-1)*(5*j+1) := by
      rw [hm,show 9*m*j^2*(j-1)*(5*j+1)=9*(m*(j^2*(j-1)*(5*j+1))) by ring,
          show 2*(2*m)=m*4 by ring]
      exact (Nat.mul_dvd_mul_left _ hd).mul_left _
    exact (he.of_dvd hdiv).trans ((Nat.ModEq.refl _).add (Nat.modEq_zero_iff_dvd.mpr hmul))
  exact ⟨Eq.trans he.symm (Nat.mod_eq_of_lt hsmall),
    Eq.trans hr'.symm (Nat.mod_eq_of_lt (show G^3*D < 2*n by omega)),hp,hu,hl⟩

end Cover

/-- In particular the two residues are determined without choosing a model
or finding the roots on the cover. -/
theorem i3_row_residue {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    let m := n/2
    let R := 9*j^4 % (2*n)
    (9*j^4+9*m*j^2*(j-1)*(5*j+1)) % (m^2) = R ∧
      0 < R ∧ 8*R < 9*n ∧ (n.gcd j)^3 ∣ R ∧ 18*(j*(n-j))^2 < n*(n-1)^2*R := by
  obtain ⟨H,X,C,t,D,a,hr,hc,d⟩ := i3_sharp_residue hj hjn hg
  obtain ⟨h54,h20⟩ := i3_frontier hj hjn hg
  have h8 : 8 ∣ n := (pow_dvd_pow 2 (by decide : 3 ≤ 54)).trans h54
  obtain ⟨hp,he,hpos,hu,hl⟩ := d.row_remainder hj (by omega) h8 hr hc (by omega)
  dsimp only
  rw [he]
  refine ⟨hp,hpos,hu,dvd_mul_right _ _,?_⟩
  have h' := Nat.mul_lt_mul_of_pos_left hl (pow_pos (show 0 < n-1 by omega) 2)
  have hsq := congrArg (fun y : ℕ => y^2) hc
  linarith only [h',hsq]

end Erdos699I3
