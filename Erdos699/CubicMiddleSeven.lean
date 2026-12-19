module
public import Erdos699.CubicMiddleLift

@[expose] public section
namespace Erdos699I3.Label

private theorem period_mod {a b p : ℕ} (_hb : 0 < b) (h : a^b ≡ 1 [MOD p]) (k : ℕ) :
    a^k ≡ a^(k%b) [MOD p] := by
  have ht := (h.pow (k/b)).mul_left (a^(k%b))
  rw [← pow_mul,← pow_add,Nat.mod_add_div,one_pow,mul_one] at ht
  exact ht

private theorem square_block {x r : ℕ} (hx : x^2 ≡ r [MOD 271657])
    (hr : ¬271657 ∣ r) (ht : r^135828 ≡ 271656 [MOD 271657]) : False := by
  have hp : Nat.Prime 271657 := Sieve.trial_sound (by decide +kernel)
  have hco : x.Coprime 271657 := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    apply hr
    exact Nat.modEq_zero_iff_dvd.mp (hx.symm.trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_pow h (by decide : 2 ≠ 0))))
  have hf := Nat.ModEq.pow_totient hco
  rw [Nat.totient_prime hp,show 271657-1=2*135828 by decide,pow_mul] at hf
  exact (by decide : ¬ 1 ≡ 271656 [MOD 271657]) (hf.symm.trans ((hx.pow 135828).trans ht))

set_option maxRecDepth 10000 in
private theorem residue_7 {k : ℕ} (h : 2^k ≡ 702 [MOD 2401]) :
    2^k ≡ 97870 [MOD 271657] ∨ 2^k ≡ 50917 [MOD 271657] ∨ 2^k ≡ 122870 [MOD 271657] := by
  have ht := period_mod (by decide : 0 < 1029)
    (by decide +kernel : 2^1029 ≡ 1 [MOD 2401]) k
  have h1 := ht.symm.trans h
  have hk : k%1029 = 151 := by
    have hl : (List.range 1029).filter (fun i => decide (2^i % 2401 = 702)) = [151] := by
      decide +kernel
    have hm : k%1029 ∈ (List.range 1029).filter (fun i => decide (2^i % 2401 = 702)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),decide_eq_true h1⟩
    rw [hl] at hm
    simpa using hm
  have hd := period_mod (by decide : 0 < 3087)
    (by decide +kernel : 2^3087 ≡ 1 [MOD 271657]) k
  rcases (show k%3087 = 151 ∨ k%3087 = 1180 ∨ k%3087 = 2209 by omega) with h'|h'|h'
  · rw [h'] at hd
    exact Or.inl (hd.trans (by decide +kernel))
  · rw [h'] at hd
    exact Or.inr (Or.inl (hd.trans (by decide +kernel)))
  · rw [h'] at hd
    exact Or.inr (Or.inr (hd.trans (by decide +kernel)))

private theorem no_square {k x : ℕ} (h : 2^k ≡ 702 [MOD 2401])
    (hx : x^2+28 = 35*(2^k)^2+42*2^k) : False := by
  have aux (n : ℕ) (hn : 2^k ≡ n [MOD 271657]) :
      x^2+28 ≡ 35*n^2+42*n [MOD 271657] := by
    rw [hx]
    exact ((hn.pow 2).mul_left 35).add (hn.mul_left 42)
  rcases residue_7 h with h1|h1|h1
  · have hh := (aux _ h1).trans (by decide +kernel : 35*97870^2+42*97870 ≡ 183341+28 [MOD 271657])
    exact square_block (Nat.ModEq.add_right_cancel' 28 hh) (by decide) (by decide +kernel)
  · have hh := (aux _ h1).trans (by decide +kernel : 35*50917^2+42*50917 ≡ 25205+28 [MOD 271657])
    exact square_block (Nat.ModEq.add_right_cancel' 28 hh) (by decide) (by decide +kernel)
  · have hh := (aux _ h1).trans (by decide +kernel : 35*122870^2+42*122870 ≡ 63027+28 [MOD 271657])
    exact square_block (Nat.ModEq.add_right_cancel' 28 hh) (by decide) (by decide +kernel)

private theorem dyadic {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hg1 : n.gcd j=1) (h7 : 7 ∣ n-2) : ∃ k, n=2^k := by
  have hc : cpart n ∣ j := by
    simpa using cpart_dvd_prod (k := 0) (by norm_num) (by omega) (show j ≤ n by omega) hg
  have hc1 : cpart n = 1 := Nat.eq_one_of_dvd_one (hg1 ▸ Nat.dvd_gcd (cpart_dvd n) hc)
  have hd := decomp n
  rw [hc1,mul_one] at hd
  rcases e3_cases n with h|h
  · exact ⟨n.factorization 2, by simpa [h] using hd.symm⟩
  rw [h,pow_one] at hd
  have hm := (period_mod (by decide : 0 < 3) (by decide : 2^3 ≡ 1 [MOD 7]) (n.factorization 2)).mul_right 3
  rw [hd] at hm
  have ht := Nat.mod_lt (n.factorization 2) (by decide : 0 < 3)
  unfold Nat.ModEq at hm
  interval_cases n.factorization 2%3 <;> norm_num at hm <;> omega

private theorem seven_impossible {n j A : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hg1 : n.gcd j=1) (ha : (n-2)/2=A*7) (hb : 7 ∣ j-1)
    (he : 3*(j*(n-j))=(n-1)*(1^2*3)*A) : False := by
  have h4 := (i3_constraints hj hjn hg).1
  have hl := (i3_frontier hj hjn hg).2
  have h7 : 7 ∣ n-2 := by omega
  have hact := prime_dvd_choose_three (by decide : Nat.Prime 7) (by decide : 2 ≤ 2)
    (by omega) h7 (Or.inl (by decide))
  have hnd : ¬7 ∣ n.choose j :=
    fun h => (by decide : (7:ℕ) ≠ 2) (hg 7 (by decide) (Nat.dvd_gcd hact h))
  have hm : n-2 = 14*A := by omega
  have hc : 2*7*(j*(n-j))=(n-1)*(n-2) := by rw [hm]; nlinarith only [he]
  have h := (lift_middle (by decide : Nat.Prime 7) (by decide : 7=7^1)
    (by decide) hj hjn (by omega) hnd h7 hb hc).1
  obtain ⟨k,hk⟩ := dyadic hj hjn hg hg1 h7
  have hs : (7*(n-2*j))^2+28=35*n^2+42*n := by
    zify [hjn,show 1 ≤ n by omega,show 2 ≤ n by omega,show j ≤ n by omega] at hc ⊢
    linear_combination -14*hc
  rw [hk] at h hs
  exact no_square h hs

private theorem nine_impossible {n G r : ℕ} (hG : 0 < G) (hr : 0 < r)
    (hb : 2*(G^2*r) < 3*9) (hm : 8 ∣ r+3*9) (h3 : 3 ∣ (n-1)*(G^2*r))
    (h9 : 9 ∣ (n-2)/2) (h4 : 4 ∣ n) (hn : 3 < n) : False := by
  have h1 := Nat.le_mul_of_pos_left r (pow_pos hG 2)
  have hr' : r=5 ∨ r=13 := by omega
  have hg1 : G=1 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ G by omega) 2)
      (show 5 ≤ r by omega)
    omega
  rw [hg1,one_pow,one_mul] at h3
  rcases Nat.prime_three.dvd_mul.mp h3 with h|h <;> omega

end Erdos699I3.Label

namespace Erdos699I3

/-- The entire middle group, including any single factor of three,
has size at least eleven. This excludes infinitely many rows and columns. -/
theorem i3_middle_eleven {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    11 ≤ ((n-2)/2).gcd (j-1) := by
  obtain ⟨h7,A,r,-,hr,hA,-,he,hb,hm,h3,h7'⟩ := i3_middle_group hj hjn hg
  let B := ((n-2)/2).gcd (j-1)
  have hM : B ∣ (n-2)/2 := Nat.gcd_dvd_left _ _
  have hJ : B ∣ j-1 := Nat.gcd_dvd_right _ _
  have h4 := (i3_constraints hj hjn hg).1
  have ho := Nat.odd_iff.mp (Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega : (n-2)/2%2=1)) hM)
  change 11 ≤ B
  by_contra! h
  rcases (show B=7 ∨ B=9 by omega) with h'|h'
  · obtain ⟨hr3,hg1⟩ := h7' h'
    unfold B at h' hJ
    rw [h'] at hA hJ
    rw [hr3,hg1] at he
    exact Label.seven_impossible hj hjn hg hg1 hA hJ he
  · unfold B at h' hM
    rw [h'] at hb hm hM
    exact Label.nine_impossible (Nat.gcd_pos_of_pos_left _ (by omega)) hr hb hm h3 hM h4 (by omega)

end Erdos699I3
