module

public import Erdos699.CubicNorm
public import Erdos699.CubicGap
public import Erdos699.CubicLarge

/-!
# Exclusions for the normalized cubic parameter

The odd support of N is contained in 3. If C is a square or twice a
square with root coprime to X, the cubic norm equation would force
an impossible lower bound on X. This excludes every power of two.
-/

@[expose] public section
namespace Erdos699I3
namespace Cover

variable {G N X C q : ℕ}

private theorem Data.three (d : Data G N X C q) (h3 : 3 ∣ N) : 3 ∣ C ∧ 3 ∣ X := by
  have hm := d.mono
  have he := d.eqn
  obtain ⟨a,ha⟩ := h3
  rw [mul_assoc 3 (q^2), ha,show 4*C*(3*a)*G = 3*(4*C*a*G) by ring] at hm
  rw [ha,show C*(3*a)^2 = 9*(C*a^2) by ring] at he
  exact ⟨by omega, Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ X^3 by omega)⟩

private theorem Data.half (d : Data G N X C q) {D : ℕ} (he : N = 2*D) :
    ∃ B : ℕ, X^3 = C*D^2 + 3*B^2 := by
  have h := d.eqn
  rw [he,show C*(2*D)^2 = 4*(C*D^2) by ring] at h
  obtain ⟨B,hB⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ q^2 by omega)
  rw [hB, mul_pow] at h
  exact ⟨B,by nlinarith only [h]⟩

theorem Data.not_primitive_square (d : Data G N X C q)
    (hs : ∃ h, N ∣ 3*2^h) (hn : 4 ≤ N) (he : 2 ∣ N) (ho : Odd X) (hx : X < N)
    {e T : ℕ} (he' : e = 1 ∨ e = 2) (ht : X.Coprime T) : C ≠ e*T^2 := by
  intro hC
  have h3 : ¬ 3 ∣ N := by
    intro h
    obtain ⟨hc,hy⟩ := d.three h
    rw [hC] at hc
    have ht' : 3 ∣ T := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ T^2 by
      rcases he' with rfl|rfl <;> omega)
    exact Nat.prime_three.not_dvd_one (ht ▸ Nat.dvd_gcd hy ht' : 3 ∣ 1)
  obtain ⟨a,ha⟩ := hs
  have h2 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.dvd_of_dvd_mul_left ha
  obtain ⟨D,hD⟩ := he
  obtain ⟨k,-,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    ((show D ∣ N from ⟨2,by omega⟩).trans h2)
  obtain ⟨B,hB⟩ := d.half hD
  have hcp : X.Coprime D := by rw [hk]; exact (Nat.coprime_two_right.mpr ho).pow_right _
  have hT : 0 < T := Nat.pos_of_mul_pos_right (by
    have := d.cpos
    rw [hC,pow_two] at this
    exact Nat.pos_of_mul_pos_left this : 0 < T*T)
  have hA : 0 < T*D := Nat.mul_pos hT (by omega)
  have hq := Norm.dyadic he' ho hA (ht.mul_right hcp) (B := B)
    (by rw [hB,hC]; ring) (show 2^k ∣ T*D by rw [hk]; exact dvd_mul_left _ _)
  rw [← hk] at hq
  nlinarith only [hq,show 2 ≤ D by omega,show X < 2*D by omega]

theorem Data.not_power_two (d : Data G N X C q)
    (hs : ∃ h, N ∣ 3*2^h) (hn : 4 ≤ N) (he : 2 ∣ N) (ho : Odd X) (hx : X < N)
    (a : ℕ) : C ≠ 2^a := by
  have ht := (Nat.coprime_two_right.mpr ho).pow_right (a/2)
  rcases Nat.even_or_odd a with ⟨k,hk⟩|⟨k,hk⟩
  · rw [show a/2 = k by omega] at ht
    rw [hk,show (2:ℕ)^(k+k) = 1*(2^k)^2 by rw [pow_add, one_mul, sq]]
    exact d.not_primitive_square hs hn he ho hx (Or.inl rfl) ht
  · rw [show a/2 = k by omega] at ht
    rw [hk,show (2:ℕ)^(2*k+1) = 2*(2^k)^2 by rw [pow_succ, mul_comm 2 k,pow_mul,mul_comm]]
    exact d.not_primitive_square hs hn he ho hx (Or.inr rfl) ht

private theorem odd_square {a : ℕ} (ha : Odd a) : a^2 % 8 = 1 := by
  obtain ⟨b,rfl⟩ := ha
  obtain ⟨t,ht⟩ : 2 ∣ b*(b+1) := by
    rcases Nat.even_or_odd b with h|h
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
    · exact dvd_mul_of_dvd_right (by have := Nat.odd_iff.mp h; omega) _
  rw [show (2*b+1)^2 = 4*(b*(b+1))+1 by ring,ht]
  omega

private theorem eight {a : ℕ} (hs : N ∣ 3*2^a) (hn : 12 < N) : 8 ∣ N := by
  obtain ⟨k,u,ho,hu⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : N ≠ 0)
  have hud : u ∣ N := hu ▸ Nat.dvd_mul_left _ _
  have h3 := ((Nat.coprime_two_right.mpr ho).pow_right _).dvd_of_dvd_mul_right (hud.trans hs)
  have hle := Nat.le_of_dvd (by decide : 0 < 3) h3
  have hk : 3 ≤ k := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 2 by omega)) hle
    omega
  rw [hu]
  exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hk) _

theorem Data.mod_eight (d : Data G N X C q) (h8 : 8 ∣ N) (ho : Odd X) :
    (C+3)%8 = (3*G^2)%8 := by
  obtain ⟨a,ha⟩ := h8
  obtain ⟨b,hb⟩ := d.half (D := 4*a) (by omega)
  have hq : q^2 = 4*b^2 := by
    have he := d.eqn
    rw [ha] at he
    nlinarith only [he,hb]
  have hb' : Odd b := by
    have hX := Nat.odd_iff.mp (ho.pow (n := 3))
    rw [show C*(4*a)^2 = 16*(C*a^2) by ring] at hb
    have h : Odd (b^2) := Nat.odd_iff.mpr (by omega)
    exact (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp h
  obtain ⟨u,hu⟩ : ∃ u, X^2 = 8*u+1 := ⟨X^2/8,by have := odd_square ho; omega⟩
  obtain ⟨v,hv⟩ : ∃ v, b^2 = 8*v+1 := ⟨b^2/8,by have := odd_square hb'; omega⟩
  have hm := d.mono
  rw [hq,ha,hu,hv,show 3*(4*(8*v+1))*G^2 = 96*(v*G^2)+12*G^2 by ring,
      show 4*C*(8*a)*G = 32*(C*a*G) by ring] at hm
  omega

theorem Data.minimum (d : Data G N X C q) {a : ℕ} (hs : N ∣ 3*2^a)
    (hn : 12 < N) (ho : Odd X) (hx : X < N) :
    5 ≤ C ∧ (Odd G → 24 ≤ C) := by
  have h8 := eight hs hn
  have hmod := d.mod_eight h8 ho
  have hne := d.not_power_two ⟨a,hs⟩ (by omega) (by omega) ho hx
  have hc := d.cpos
  have h1 := hne 0
  have h8' := hne 3
  have h16 := hne 4
  norm_num at h1 h8' h16
  have ha : Odd G → 24 ≤ C := by
    intro hg
    have := odd_square hg
    omega
  refine ⟨?_,ha⟩
  rcases Nat.even_or_odd G with ⟨g,hg⟩|hg
  · rw [hg,show (g+g)^2 = 4*g^2 by ring] at hmod
    omega
  · have := ha hg
    omega

private theorem sharp {n J K : ℕ} (d : Data G N X C q) (h4 : 4 ∣ n)
    (hn : n = G*N) (hn' : 4 < n) (hN : N = J+K) (hx : 3*(J*K) = (n-1)*X) :
    16*C*G^4 < 27*n := by
  have ht : 4*G^2*X ≤ 3*n := by
    have h : 4*(n-1)*X ≤ 3*N^2 := by
      rw [mul_assoc,← hx,hN]
      zify; nlinarith only [sq_nonneg ((J:ℤ)-K)]
    have h1 := Nat.mul_le_mul_left (G^2) h
    have h2 : (4*G^2*X)*(n-1) ≤ 3*n^2 := by
      calc
        _ = G^2*(4*(n-1)*X) := by ring
        _ ≤ G^2*(3*N^2) := h1
        _ = _ := by rw [hn]; ring
    have hh : 4*G^2*X < 3*n+4 := by
      apply Nat.lt_of_mul_lt_mul_right (a := n-1)
      apply h2.trans_lt
      zify [show 1 ≤ n by omega]
      nlinarith
    rw [mul_assoc] at hh ⊢
    omega
  have hc := Nat.pow_le_pow_left ht 3
  have he : C*N^2 < 4*X^3 := by have hq := pow_pos d.qpos 2; have := d.eqn; omega
  have hg := d.gpos
  have hi := Nat.mul_lt_mul_of_pos_left he (by positivity : 0 < 16*G^6)
  apply Nat.lt_of_mul_lt_mul_right (a := n^2)
  calc
    _ = 16*G^6*(C*N^2) := by rw [hn]; ring
    _ < 16*G^6*(4*X^3) := hi
    _ ≤ 27*n*n^2 := by nlinarith only [hc]

end Cover

/-- An unconditional restriction on the Mordell parameter and on the size
of the actual common divisor of the row and column numbers. -/
theorem i3_norm_profile {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    ∃ N X C q : ℕ, n = n.gcd j * N ∧ N ∣ 3*2^n.factorization 2 ∧ 8 ∣ N ∧
      Odd X ∧ Cover.Data (n.gcd j) N X C q ∧
      (∀ a : ℕ, C ≠ 2^a) ∧
      (∀ e T : ℕ, e = 1 ∨ e = 2 → X.Coprime T → C ≠ e*T^2) ∧
      (∀ a w : ℕ, 0 < w → w^3*C*N^2 ≠ 4*a^3) ∧
      5 ≤ C ∧ (Odd (n.gcd j) → 24 ≤ C) ∧ 16*C*(n.gcd j)^4 < 27*n := by
  obtain ⟨G,N,J,K,X,C,q,hgcd,hn,-,hN,-,hs,he,ho,hx,hu,-,d⟩ :=
    i3_cover_coordinates hj hjn hg
  have hl := (i3_large_row hj hjn hg).2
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
  obtain ⟨hmin,hodd⟩ := d.minimum hs hL ho hsmall
  rw [← hgcd]
  exact ⟨N,X,C,q,hn,hs,Cover.eight hs hL,ho,d,
    d.not_power_two ⟨_,hs⟩ (by omega) he ho hsmall,
    fun _ _ => d.not_primitive_square ⟨_,hs⟩ (by omega) he ho hsmall,
    d.non_cube (by omega) he,hmin,hodd,
    Cover.sharp d (i3_constraints hj hjn hg).1 hn (by omega) hN hx⟩

theorem i3_gcd_ratio {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    80*(n.gcd j)^4 < 27*n ∧ (Odd (n.gcd j) → 128*(n.gcd j)^4 < 9*n) := by
  obtain ⟨_,_,C,_,-,-,-,-,-,-,-,-,hc,ho,hi⟩ := i3_norm_profile hj hjn hg
  constructor
  · have := Nat.mul_le_mul_right ((n.gcd j)^4) hc
    nlinarith only [this,hi]
  · intro h
    have := Nat.mul_le_mul_right ((n.gcd j)^4) (ho h)
    nlinarith only [this,hi]

end Erdos699I3
