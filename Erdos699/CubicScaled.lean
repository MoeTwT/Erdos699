module

public import Erdos699.CubicOddSharp

/-!
# One integral cube approximation for every odd divisor

Let n = H*u, u odd. For each hypothetical bad pair at index 3, there
are positive integers W,F,y with W³ = 54 F H² + y² and u*y < 3W.
The scale does not have to distinguish the two possible odd parts of
the reduced row N. This is valid at arbitrary height.
-/

@[expose] public section
namespace Erdos699I3
namespace Cover

variable {G N X C q : ℕ}

private theorem Data.scale {n j J K u H : ℕ} (d : Data G N X C q)
    (h0 : cpart n ∣ j) (hG : G = n.gcd j) (hn : n = G*N) (hj : j = G*J)
    (hN : N = J+K) (hs : N ∣ 3*2^n.factorization 2)
    (ho : Odd X) (hx : 3*(J*K) = (n-1)*X) (hu : G^2*X < n) (hl : 10^15 < n)
    (hrow : n = H*u) (huo : Odd u) :
    ∃ L W F : ℕ, 0 < L ∧ u*L = 3*G ∧ L*N = 3*H ∧
      L^2*X = 3*W ∧ C*L^4 = 648*F := by
  have hp := d.gpos
  have hc := d.cpos
  have hL : 12 < N := by
    by_contra! h
    have hn' := d.size
    have h1 : G ≤ G^3 := by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 3)
    have ht := Nat.le_mul_of_pos_left (G^3) hc
    have := Nat.mul_le_mul (show G ≤ 48 by omega) h
    omega
  have hsmall : X < N := by
    apply Nat.lt_of_mul_lt_mul_left (a := G)
    have h1 : G ≤ G^2 := by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 2)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right X h1) (hu.trans_eq hn)
  have hd := odd_divisor_split (by omega) (hrow ▸ Nat.dvd_mul_left u H : u ∣ n) huo h0
  rw [← hG] at hd
  have hmul : u ∣ 3*G := hd.elim (fun h => dvd_mul_of_dvd_right h _) And.left
  obtain ⟨L,hLu⟩ := hmul
  have hLp : 0 < L := Nat.pos_of_mul_pos_left (by omega : 0 < u*L)
  have hLN : L*N = 3*H := by
    apply Nat.eq_of_mul_eq_mul_left huo.pos
    rw [← mul_assoc,← hLu,mul_assoc,← hn,hrow]
    ring
  have h8 : 8 ∣ C*L^4 := by
    rcases Nat.even_or_odd G with h|h
    · have he : 2 ∣ u*L := hLu ▸ dvd_mul_of_dvd_right (even_iff_two_dvd.mp h) _
      have ht := (Nat.coprime_two_left.mpr huo).dvd_of_dvd_mul_left he
      exact dvd_mul_of_dvd_right ((show 8 ∣ 2^4 by decide).trans (pow_dvd_pow_of_dvd ht 4)) _
    · have hm := d.mod_eight (eight hs hL) ho
      have := odd_square h
      exact dvd_mul_of_dvd_left (by omega : 8 ∣ C) _
  have h3 : 81 ∣ C*L^4 ∧ 3 ∣ L^2*X := by
    rcases hd with h|⟨-,h3,hj3⟩
    · obtain ⟨b,hb⟩ := h
      have ht : L = 3*b := by
        apply Nat.eq_of_mul_eq_mul_left huo.pos
        rw [← hLu,hb]; ring
      have hf : 3 ∣ L := ⟨b,ht⟩
      exact ⟨dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hf 4) _,
        dvd_mul_of_dvd_left (dvd_pow hf (by decide : 2 ≠ 0)) _⟩
    · obtain ⟨h81,hX,-⟩ := d.large_factor hs hL ho hsmall hn hj hN hx h3 hj3
      exact ⟨dvd_mul_of_dvd_left h81 _,dvd_mul_of_dvd_right hX _⟩
  obtain ⟨W,hW⟩ := h3.2
  obtain ⟨F,hF⟩ := (by decide : Nat.Coprime 8 81).mul_dvd_of_dvd_of_dvd h8 h3.1
  exact ⟨L,W,F,hLp,hLu.symm,hLN,hW,hF⟩

private theorem Data.scaled_eq {u H W L F : ℕ} (d : Data G N X C q)
    (hN : 2 ≤ N) (hl : 0 < L) (hu : u*L = 3*G) (hn : L*N = 3*H)
    (hx : L^2*X = 3*W) (hc : C*L^4 = 648*F) :
    ∃ y : ℕ, 0 < y ∧ W^3 = 54*F*H^2 + y^2 ∧ y*u < 3*W := by
  have hq := d.qpos
  have he : 4*(3*W)^3 = 648*F*(3*H)^2 + 3*(L^3*q)^2 := by
    rw [← hx,← hn,← hc]
    linear_combination L^6*d.eqn
  have hh : (L^3*q)^2 + 1944*F*H^2 = 36*W^3 := by nlinarith only [he]
  have hd : 6 ∣ L^3*q := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    have hm : 36 ∣ 1944*F*H^2 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 36 ∣ 1944) _) _
    change 36 ∣ (L^3*q)^2
    omega
  obtain ⟨y,hy⟩ := hd
  rw [hy] at he
  refine ⟨y,?_,by nlinarith only [he],?_⟩
  · have : 0 < L^3*q := by positivity
    omega
  · apply Nat.lt_of_mul_lt_mul_left (a := 6)
    calc
      _ = 3*L^2*(q*G) := by rw [← mul_assoc,← hy]; linear_combination L^2*q*hu
      _ < 3*L^2*(2*X) := Nat.mul_lt_mul_of_pos_left (d.short hN) (by positivity)
      _ = 6*(3*W) := by rw [← hx]; ring

end Cover

/-- A common scale for the two possible reduced odd parts. -/
theorem i3_scaled_mordell {n j H u : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hrow : n = H*u) (ho : Odd u) :
    ∃ F W y : ℕ, 0 < F ∧ 0 < W ∧ 0 < y ∧ 128*F*u^3 < 27*H ∧
      W^3 = 54*F*H^2+y^2 ∧ y*u < 3*W := by
  obtain ⟨G,N,J,K,X,C,q,hG,hn,hcol,hN,-,hs,he,hodd,hx,hu,-,d⟩ :=
    i3_cover_coordinates hj hjn hg
  have hl := (i3_large_row hj hjn hg).2
  have h0 : cpart n ∣ j := by
    simpa using cpart_dvd_prod (k := 0) (by norm_num) (by omega) (show j ≤ n by omega) hg
  obtain ⟨L,W,F,hLp,hLu,hLN,hW,hF⟩ := d.scale h0 hG hn hcol hN hs hodd hx hu hl hrow ho
  obtain ⟨y,hy,heq,hsmall⟩ := d.scaled_eq (Nat.le_of_dvd d.npos he) hLp hLu hLN hW hF
  have hc := d.cpos
  have hfp : 0 < F := by have : 0 < C*L^4 := by positivity
                         omega
  have hp := d.xpos
  have hwp : 0 < W := by have : 0 < L^2*X := by positivity
                         omega
  refine ⟨F,W,y,hfp,hwp,hy,?_,heq,hsmall⟩
  have hsharp := Cover.sharp d (i3_constraints hj hjn hg).1 hn (by omega) hN hx
  have hcomp : 16*C*G^4 = 128*F*u^4 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 81)
    calc
      _ = 16*C*(3*G)^4 := by ring
      _ = 16*(C*L^4)*u^4 := by rw [← hLu]; ring
      _ = _ := by rw [hF]; ring
  rw [hcomp,hrow] at hsharp
  apply Nat.lt_of_mul_lt_mul_right (a := u)
  linear_combination hsharp

end Erdos699I3
