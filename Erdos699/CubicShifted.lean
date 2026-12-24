module

public import Erdos699.CubicLabelGCD

/-!
# The shifted middle quotient and its two integer coefficients

We use the shifted cubic in T-Julsgaard/Erdos699, research/cubic-quotients.md,
equation (25), in a form before taking out powers of two. Here L is the
reduced denominator of j(n-j)/(n-1), K its numerator divided by A,
V is the shifted quotient, and Y = K + LB. The argument below works
without a bound on the odd part of the row beyond the proved Hessian bound.
-/

@[expose] public section
namespace Erdos699I3.Shifted

structure Data (n j B L K Y V : ℕ) : Prop where
  bpos : 0 < B
  bodd : Odd B
  lval : L = 1 ∨ L = 3
  kpos : 0 < K
  vpos : 0 < V
  third : L = 3 → 3 ∣ n-1 ∧ ¬3 ∣ K
  left : 2*L*B*(j*(n-j))=(n-1)*(n-2)*K
  right : L*((j-1)*(n-j-1))=(n-1)*(V*B^2)
  sum : Y=K+L*B
  row : n*K=2*(V*B^3+Y)
  small : 2*K<L*B
  size : 4*V*B^2<L*n

private theorem make {n j B A L K : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hB : 0 < B) (ho : Odd B) (hM : n-2=2*(A*B)) (hJ : B ∣ j-1)
    (hl : L=1 ∨ L=3) (hk : 0 < K)
    (ht : L=3 → 3 ∣ n-1 ∧ ¬3 ∣ K)
    (he : L*(j*(n-j))=(n-1)*K*A) (hb : 2*K<L*B) :
    ∃ Y V, Data n j B L K Y V := by
  have hd : B ∣ n-2 := by rw [hM]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hco : B.Coprime (n-1) := by
    apply Nat.Coprime.of_dvd_left hd
    rw [show n-1=n-2+1 by omega,Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hc : B ∣ n-j-1 := by
    rw [show n-j-1=n-2-(j-1) by omega]
    exact Nat.dvd_sub hd hJ
  have hev : (n-1)*(K*A) = L*((j-1)*(n-j-1))+(n-1)*L := by
    zify [show 1 ≤ j by omega,show 1 ≤ n-j by omega,show j ≤ n by omega,show 1 ≤ n by omega] at he ⊢
    linear_combination -he
  have hl0 : 0 < L := by omega
  have hp : 0 < L*((j-1)*(n-j-1)) := Nat.mul_pos hl0 (Nat.mul_pos (by omega) (by omega))
  have ha : L < K*A := Nat.lt_of_mul_lt_mul_left (a := n-1) (by omega)
  have h0 : B^2 ∣ K*A-L := by
    apply (Nat.modEq_iff_dvd' ha.le).mp
    apply Nat.ModEq.cancel_left_of_coprime (hco.pow_left 2)
    rw [hev]
    have hh : B^2 ∣ L*((j-1)*(n-j-1)) := by
      rw [sq]; exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hJ hc) _
    simpa using ((Nat.modEq_zero_iff_dvd.mpr hh).add_right ((n-1)*L)).symm
  obtain ⟨V,hV⟩ := h0
  have hv : 0 < V := Nat.pos_of_mul_pos_left (show 0 < B^2*V by omega)
  have hv' : K*A=V*B^2+L := by rw [mul_comm V]; omega
  have hv'' : L*((j-1)*(n-j-1))=(n-1)*(V*B^2) := by
    rw [hv',mul_add] at hev
    omega
  refine ⟨K+L*B,V,hB,ho,hl,hk,hv,ht,?_,hv'',rfl,?_,hb,?_⟩
  · rw [hM]; linear_combination 2*B*he
  · rw [show n = 2*(A*B)+2 by omega]
    linear_combination 2*B*hv'
  · have hlt : 4*((j-1)*(n-j-1)) < n*(n-1) := by
      zify [show 1 ≤ j by omega,show 1 ≤ n-j by omega,show j ≤ n by omega,show 1 ≤ n by omega]
      linarith only [sq_nonneg ((n:ℤ)-2*j),show (8:ℤ) ≤ n by omega]
    apply Nat.lt_of_mul_lt_mul_left (a := n-1)
    linarith only [hv'',Nat.mul_lt_mul_of_pos_left hlt hl0]

theorem extract {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ L K Y V, Data n j (((n-2)/2).gcd (j-1)) L K Y V := by
  let B := ((n-2)/2).gcd (j-1)
  obtain ⟨hB,A,r,_,hr,hA,-,he,hb,_,h3,-⟩ := i3_middle_group hj hjn hg
  have h4 := (i3_constraints hj hjn hg).1
  have hm : n-2=2*(A*B) := by unfold B; omega
  have hbo : Odd B := Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega : (n-2)/2%2=1)) (Nat.gcd_dvd_left _ _)
  have hp : 0 < B := by unfold B; omega
  let R := (n.gcd j)^2*r
  have hR : 0 < R := Nat.mul_pos (pow_pos (Nat.gcd_pos_of_pos_right n (by omega)) _) hr
  change 3*(j*(n-j))=(n-1)*R*A at he
  change 2*R<3*B at hb
  change 3 ∣ (n-1)*R at h3
  by_cases h : 3 ∣ R
  · obtain ⟨k,hk⟩ := h
    refine ⟨1,k,make hj hjn hp hbo hm (Nat.gcd_dvd_right _ _) (Or.inl rfl) (by omega)
      (by omega) ?_ (by omega)⟩
    rw [hk] at he
    linarith only [he]
  · exact ⟨3,R,make hj hjn hp hbo hm (Nat.gcd_dvd_right _ _) (Or.inr rfl) hR
      (fun _ => ⟨(Nat.prime_three.dvd_mul.mp h3).resolve_right h,h⟩) he hb⟩

theorem dyadic {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ h : ℕ, 2^h ∣ n ∧ 100000*n^2 < (2^h)^3 := by
  obtain ⟨h,u,ho,hn⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hd : u ∣ n := hn ▸ dvd_mul_left _ _
  have hu := i3_hessian_odd hj hjn hg hd ho
  have h20 := (i3_frontier hj hjn hg).2
  have huv : 100000*u^3 < n := by
    rcases lt_or_ge u 10000 with h|h
    · have := Nat.pow_le_pow_left h.le 3
      omega
    · linarith only [hu,Nat.mul_le_mul_right (u^3) h,Nat.zero_le (u^3)]
  have up : 0 < u := Nat.pos_of_mul_pos_left (show 0 < 2^h*u by omega)
  refine ⟨h,⟨u,hn⟩,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a := u^3)
  rw [← mul_pow,← hn]
  linarith only [Nat.mul_lt_mul_of_pos_left huv (pow_pos (show 0 < n by omega) 2)]

end Erdos699I3.Shifted
