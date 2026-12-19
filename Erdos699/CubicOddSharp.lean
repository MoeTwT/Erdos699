module

public import Erdos699.CubicExclusion

/-!
# An odd divisor bound using both norm forms

When an odd divisor of n does not divide gcd(n,j), the reduced row contains
exactly one factor of three. The parameter C is then a multiple of 81.
The complementary norm form excludes 81 times every power of two.
-/

@[expose] public section
namespace Erdos699I3
namespace Cover

variable {G N X C q : ℕ}

private theorem mult_three (a b : ℕ) (ha : a%3 = 1) (hb : b%3 = 1) :
    (a*b)%3 = 1 := by rw [Nat.mul_mod,ha,hb]

private theorem unit_sq {a : ℕ} (ha : ¬ 3 ∣ a) : a^2%3 = 1 := by
  rw [sq,Nat.mul_mod]
  rcases (show a%3 = 1 ∨ a%3 = 2 by omega) with h|h <;> rw [h]

private theorem third_residue {n J K x : ℕ}
    (hn : 3 ∣ n) (hn0 : 1 ≤ n) (hj : ¬ 3 ∣ J) (hjk : 3 ∣ J+K)
    (he : 3*(J*K) = (n-1)*(3*x)) : x%3 = 1 := by
  have h : J*K = (n-1)*x := by nlinarith only [he]
  have h1 : (J*K)%3 = 2 := by
    rw [Nat.mul_mod]
    rcases (show J%3 = 1 ∧ K%3 = 2 ∨ J%3 = 2 ∧ K%3 = 1 by omega) with hh|hh <;>
      rw [hh.1,hh.2]
  rw [h,Nat.mul_mod,show (n-1)%3 = 2 by omega] at h1
  omega

private theorem Data.factor81 (d : Data G N X C q) {x : ℕ}
    (hN : 3 ∣ N) (hg : ¬ 3 ∣ G) (hx : X = 3*x) (hx3 : x%3 = 1) : 81 ∣ C := by
  have hs := mult_three _ _ (unit_sq hg) hx3
  obtain ⟨k,hk⟩ : ∃ k, G^2*x = 3*k+1 := ⟨G^2*x/3,by omega⟩
  have h3 : 3 ∣ G*N := dvd_mul_of_dvd_right hN _
  have hp := Nat.mul_pos d.gpos d.npos
  obtain ⟨M,hM⟩ : ∃ M, G*N = M+2 := ⟨G*N-2,by omega⟩
  have hco : Nat.Coprime 81 (M^2) :=
    ((Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬ 3 ∣ M by omega)).pow_left 4).pow_right 2
  apply hco.dvd_of_dvd_mul_right
  have he : C*M^2 + 108*x^2 = 108*x^2*(G^2*x) := by
    have h := d.eqn
    have h' := d.mono
    rw [hx] at h h'
    have hc : C*(G*N)^2 + 4*C + 108*x^2 = 108*x^2*(G^2*x) + 4*C*(G*N) := by
      symm
      linear_combination G^2*h + h'
    rw [hM] at hc
    nlinarith only [hc]
  rw [hk] at he
  exact ⟨4*x^2*k, by nlinarith only [he]⟩

private theorem dyadic_decomp (a : ℕ) :
    ∃ e b : ℕ, (e = 1 ∨ e = 2) ∧ 2^a = e*(2^b)^2 := by
  rcases Nat.even_or_odd a with ⟨k,hk⟩|⟨k,hk⟩
  · exact ⟨1,k,Or.inl rfl,by rw [hk,pow_add,one_mul,sq]⟩
  · exact ⟨2,k,Or.inr rfl,by rw [hk,pow_succ,mul_comm 2 k,pow_mul,mul_comm]⟩

theorem Data.not_81_power (d : Data G N X C q) {x h : ℕ}
    (hs : N ∣ 3*2^h) (hn : 12 < N) (hn3 : 3 ∣ N)
    (ho : Odd X) (hx : X = 3*x) (hx3 : x%3 = 1) (hu : X < N) :
    ∀ a : ℕ, C ≠ 81*2^a := by
  have he := eight hs hn
  obtain ⟨D,hD⟩ : 6 ∣ N := by omega
  have hd : D ∣ 2^h := by
    have hh : 3*D ∣ N := ⟨2,by omega⟩
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) (hh.trans hs)
  obtain ⟨k,-,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hxodd : Odd x := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ho; omega)
  intro a ha
  obtain ⟨e,b,he',hb⟩ := dyadic_decomp a
  obtain ⟨B,hB⟩ := d.half (D := 3*D) (by omega)
  rw [hx,ha,show (3*x)^3 = 27*x^3 by ring,show 81*2^a*(3*D)^2 = 729*(2^a*D^2) by ring] at hB
  obtain ⟨Y,hY⟩ := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ B^2 by omega)
  rw [hY,hb] at hB
  let A := 3*2^b*D
  have heq : x^3 = (3*e)*A^2+Y^2 := by unfold A; nlinarith only [hB]
  have hcp : x.Coprime A := by
    have hc := Nat.coprime_two_right.mpr hxodd
    have h3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬ 3 ∣ x by omega)).symm
    unfold A
    rw [hk]
    exact (h3.mul_right (hc.pow_right _)).mul_right (hc.pow_right _)
  have hD' : 2 ≤ D := by omega
  have ha' : 0 < A := by unfold A; positivity
  have hd' : 2^k ∣ A := by rw [← hk]; exact dvd_mul_left _ _
  have hl := Norm.dyadic_swapped (by omega : 3*e = 3 ∨ 3*e = 6) hxodd hx3 ha' hcp heq hd'
  rw [← hk] at hl
  nlinarith only [hl,hD',show x < 2*D by omega]

private theorem odd_divisor_split {n j u : ℕ}
    (hn : 0 < n) (hu : u ∣ n) (ho : Odd u) (h0 : cpart n ∣ j) :
    u ∣ n.gcd j ∨ (u ∣ 3*n.gcd j ∧ 3 ∣ n ∧ ¬ 3 ∣ j) := by
  have hc : cpart n ∣ n.gcd j := Nat.dvd_gcd (cpart_dvd n) h0
  have hd : u ∣ 3 ^ e3 n * cpart n := by
    apply ((Nat.coprime_two_right.mpr ho).pow_right (n.factorization 2)).dvd_of_dvd_mul_left
    rwa [← mul_assoc,decomp]
  rcases e3_cases n with he|he
  · rw [he,pow_zero,one_mul] at hd
    exact Or.inl (hd.trans hc)
  rw [he,pow_one] at hd
  have h3 := three_dvd_of_e3 he
  by_cases hj : 3 ∣ j
  · have hco : ¬ 3 ∣ cpart n :=
      fun h => not_nine_dvd_of_e3 hn.ne' he (nine_dvd_of_three_dvd_cpart hn.ne' h)
    exact Or.inl (hd.trans ((Nat.prime_three.coprime_iff_not_dvd.mpr hco).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_gcd h3 hj) hc))
  exact Or.inr ⟨hd.trans (Nat.mul_dvd_mul_left 3 hc),h3,hj⟩

private theorem lower243 (hc : 0 < C) (hd : 81 ∣ C)
    (h1 : C ≠ 81) (h2 : C ≠ 162) : 243 ≤ C := by omega

private theorem lower1944 (hc : 0 < C) (hd : 648 ∣ C)
    (h1 : C ≠ 648) (h2 : C ≠ 1296) : 1944 ≤ C := by omega

private theorem Data.large_factor {n j J K a : ℕ} (d : Data G N X C q)
    (hs : N ∣ 3*2^a) (hn : 12 < N) (ho : Odd X) (hu : X < N)
    (hrow : n = G*N) (hcol : j = G*J) (hjk : N = J+K)
    (hX : 3*(J*K) = (n-1)*X) (h3 : 3 ∣ n) (hj3 : ¬ 3 ∣ j) :
    243 ≤ C ∧ (Odd G → 1944 ≤ C) := by
  have hg : ¬ 3 ∣ G := fun h => hj3 (hcol ▸ dvd_mul_of_dvd_left h J)
  have hj : ¬ 3 ∣ J := fun h => hj3 (hcol ▸ dvd_mul_of_dvd_right h G)
  have hN : 3 ∣ N := (Nat.prime_three.coprime_iff_not_dvd.mpr hg).dvd_of_dvd_mul_left
    (hrow ▸ h3)
  obtain ⟨x,hx⟩ := (d.three hN).2
  have hpos := Nat.mul_pos d.gpos d.npos
  have hx3 := third_residue h3 (by omega) hj (by rwa [← hjk]) (hX.trans (by rw [hx]))
  have h81 := d.factor81 hN hg hx hx3
  have hn' := d.not_81_power hs hn hN ho hx hx3 hu
  have hc := d.cpos
  constructor
  · exact lower243 hc h81 (hn' 0) (hn' 1)
  · intro hodd
    have hm := d.mod_eight (eight hs hn) ho
    have hg8 : G^2 % 8 = 1 := by
      obtain ⟨b,hb⟩ := hodd
      obtain ⟨t,ht⟩ : 2 ∣ b*(b+1) := by
        rcases Nat.even_or_odd b with h|h
        · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
        · exact dvd_mul_of_dvd_right (by have := Nat.odd_iff.mp h; omega) _
      rw [hb,show (2*b+1)^2 = 4*(b*(b+1))+1 by ring,ht]
      omega
    have h8 : 8 ∣ C := by omega
    have hd := (by decide : Nat.Coprime 8 81).mul_dvd_of_dvd_of_dvd h8 h81
    exact lower1944 hc hd (hn' 3) (hn' 4)

private theorem scaled {u b : ℕ} (hg : 0 < G) (hb : 0 < b) (ho : Odd u)
    (hd : u ∣ b*G) (hc : 3*b^4 ≤ C) (hc' : Odd G → 24*b^4 ≤ C) :
    24*u^4 ≤ C*G^4 := by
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

/-- The same fourth-power bound holds for every odd divisor of the row,
even when a factor of three is missing from the column. -/
theorem i3_odd_sharp {n j u : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hu : u ∣ n) (ho : Odd u) : 128*u^4 < 9*n := by
  obtain ⟨G,N,J,K,X,C,q,hgcd,hn,hcol,hN,-,hs,-,hodd,hx,hu',-,d⟩ :=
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
    exact lt_of_le_of_lt (Nat.mul_le_mul_right X h1) (hu'.trans_eq hn)
  have h0 : cpart n ∣ j := by
    simpa using cpart_dvd_prod (k := 0) (by norm_num) (by omega) (show j ≤ n by omega) hg
  have hdiv := Cover.odd_divisor_split (by omega) hu ho h0
  rw [← hgcd] at hdiv
  have hbound : 24*u^4 ≤ C*G^4 := by
    rcases hdiv with h|⟨h,h3,hj3⟩
    · obtain ⟨hc1,hc2⟩ := d.minimum hs hL hodd hsmall
      exact Cover.scaled hp (by decide : 0 < 1) ho (by simpa) (by omega) (by simpa)
    · obtain ⟨hc1,hc2⟩ := d.large_factor hs hL hodd hsmall hn hcol hN hx h3 hj3
      exact Cover.scaled hp (by decide : 0 < 3) ho h hc1 hc2
  have hb := Cover.sharp d (i3_constraints hj hjn hg).1 hn (by omega) hN hx
  nlinarith only [hbound,hb]

end Erdos699I3
