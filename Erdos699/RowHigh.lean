module

public import Erdos699.RowSlope
public import Erdos699.NineColumns
public import Erdos699.Rational

/-!
# Large small-prime powers in the row number

If all the small-prime valuations are bounded, the denominator of j/n
divides a fixed power of the primorial. The uniform rational bound then
places n in the range already excluded by the finite certificates.
-/

@[expose] public section
namespace Erdos699.Row

set_option exponentiation.threshold 100000

theorem denominator {n i j Q : ℕ} (hi : 3 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hq : 0 < Q) (h : allowed n i Q) :
    n-i < i.factorial * (Q*i)^Rational.width i := by
  have hd : n ∣ Q*j := by
    simpa [Nat.dist_eq_max_sub_min] using
      support (a:=0) (q:=1) (t:=0) hij hj hbad (by omega) h hq
  obtain ⟨a,q,hcop,hja,hnq⟩ := Nat.exists_coprime j n
  let g := j.gcd n
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have ha : 0 < a := Nat.pos_of_mul_pos_right (hja ▸ (by omega : 0 < j) : 0 < a*g)
  have hlt : a < q := lt_of_not_ge (fun h' => by
    have hle : n ≤ j := hnq.trans_le ((Nat.mul_le_mul_right _ h').trans_eq hja.symm)
    omega)
  have heq : q*j = a*n := by
    calc
      _ = q*(a*g) := congrArg (q*·) hja
      _ = a*(q*g) := mul_left_comm _ _ _
      _ = _ := congrArg (a*·) hnq.symm
  have hdiv : q ∣ Q := by
    have h0 : q*g ∣ Q*a*g := by rw [← hnq,mul_assoc,← hja]; exact hd
    exact hcop.symm.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_right hg).mp h0)
  have hb := Rational.bound hi hij hj hbad (by omega : 2 ≤ q) hlt.le hcop
  rw [heq, Nat.dist_self, zero_add] at hb
  exact hb.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (Nat.le_of_dvd hq hdiv)) _))

private theorem forced {n i j C k : ℕ} (hi : i = 9 ∨ i = 14) (hij : i < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hc : 0 < C) (hp : ∀ p ∈ List.range i, p.Prime → p ∣ C)
    (hb : i.factorial * (C^k*i)^Rational.width i + i ≤ 2^8192) :
    ∃ p : ℕ, p.Prime ∧ p < i ∧ p^(k+1) ∣ n := by
  by_contra! h
  have hn : 2^8192 ≤ n := le_of_not_gt (fun hu => hbad (nine_fourteen_initial hi hij hj hu))
  have hx : allowed n i (C^k) := by
    intro p d hpr hd hs
    by_cases hd0 : d = 0
    · simp [hd0]
    have hle := Nat.le_self_pow hd0 p
    have hne : p ≠ i := by
      rintro rfl
      rcases hi with rfl | rfl
      · exact (by decide : ¬Nat.Prime 9) hpr
      · exact (by decide : ¬Nat.Prime 14) hpr
    have hpi : p < i := by omega
    have hdk : d ≤ k := le_of_not_gt (fun h' => h p hpr hpi ((pow_dvd_pow _ h').trans hd))
    exact (pow_dvd_pow _ hdk).trans (pow_dvd_pow_of_dvd (hp p (List.mem_range.mpr hpi) hpr) _)
  have hu := denominator (by omega) hij hj hbad (pow_pos hc _) hx
  omega

theorem nine {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j)) :
    ∃ p : ℕ, p.Prime ∧ p < 9 ∧ p^133 ∣ n :=
  forced (C:=210) (k:=132) (.inl rfl) hij hj hbad
    (by decide) (by decide +kernel) (by decide +kernel)

theorem fourteen {n j : ℕ} (hij : 14 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 14 ≤ p ∧ p ∣ Nat.gcd (n.choose 14) (n.choose j)) :
    ∃ p : ℕ, p.Prime ∧ p < 14 ∧ p^46 ∣ n :=
  forced (C:=30030) (k:=45) (.inr rfl) hij hj hbad
    (by decide) (by decide +kernel) (by decide +kernel)

end Erdos699.Row
