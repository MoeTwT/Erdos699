module

public import Erdos699.CubicValuation

/-!
# The exceptional cubic at the slope one third

The curve is the one in Plasma AI's note on the cubic label families.
Here the two consecutive divisibility conditions suffice to determine the
row modulo 27, without a parametrization of the curve.
-/

@[expose] public section
namespace Erdos699I3

def thirdCurve (n j : ℤ) : ℤ :=
  -27 * j ^ 3 + 27 * j ^ 2 * n + 27 * j ^ 2 - 9 * j * n ^ 2 - 18 * j +
    n ^ 3 + 5 * n ^ 2 - 22 * n + 16

namespace ThirdCurve

private theorem atThree {n j : ℤ} (hn : 2 < n)
    (h1 : n - 1 ∣ 3 * (j * (j - 1)))
    (h2 : (n - 1) * (n - 2) ∣ j * (j - 1) * (j - 2))
    (hf : thirdCurve n j = 0) : n ≡ 19 [ZMOD 27] := by
  unfold thirdCurve at hf
  obtain ⟨k, hk⟩ := h1
  obtain ⟨s, hs⟩ := h2
  have hn0 : ¬ 3 ∣ n := by
    rintro ⟨v, hv⟩
    have ha : 3 ∣ (16 : ℤ) := by
      refine ⟨9*j^3 - 9*j^2*n - 9*j^2 + 3*j*n^2 + 6*j - v*(n^2+5*n-22), ?_⟩
      linear_combination hf - (n^2+5*n-22)*hv
    exact (by decide : ¬ 3 ∣ (16 : ℤ)) ha
  have hn2 : ¬ 3 ∣ n - 2 := by
    have hq : (n-2)^2 + (11-9*j)*(n-2) + 27*j^2 - 36*j + 10 =
        27*(n-1)*s := by
      apply mul_left_cancel₀ (show n - 2 ≠ 0 by omega)
      linear_combination hf + 27*hs
    rintro ⟨v,hv⟩
    have hx : 3 ∣ (10 : ℤ) := by
      refine ⟨9*(n-1)*s - 9*j^2 + 12*j - v*((n-2)+(11-9*j)), ?_⟩
      linear_combination hq - (n-2+(11-9*j))*hv
    exact (by decide : ¬ 3 ∣ (10 : ℤ)) hx
  have hn1 : 3 ∣ n - 1 := by omega
  have hp : (n-1)*(n+7-9*j) + 9*(3*j+1-k)*(j-1) = 0 := by
    apply mul_left_cancel₀ (show n - 1 ≠ 0 by omega)
    linear_combination hf + 9*(j-1)*hk
  have hr : j*(n+7-9*j) + 3*k*(3*j+1-k) = 0 := by
    apply mul_left_cancel₀ (show n - 1 ≠ 0 by omega)
    linear_combination j*hp - 3*(3*j+1-k)*hk
  have hj : 3 ∣ j := by
    obtain ⟨t, ht⟩ := hn1
    have ht' : 3 ∣ 8*j := by
      refine ⟨-k*(3*j+1-k)-j*t+3*j^2, ?_⟩
      linear_combination hr - j*ht
    omega
  have hks : k*(j-2) = 3*(n-2)*s := by
    apply mul_left_cancel₀ (show n - 1 ≠ 0 by omega)
    linear_combination 3*hs - (j-2)*hk
  have hk3 : 3 ∣ k := by
    obtain ⟨t, ht⟩ := hj
    have ht' : 3 ∣ 2*k := by
      refine ⟨k*t - (n-2)*s, ?_⟩
      linear_combination -hks + k*ht
    omega
  obtain ⟨a, ha⟩ := hn1
  have hd : 9 ∣ n-1 := by
    have hd' : 3 ∣ 8*a := by
      refine ⟨-a^2+3*j*a-(3*j+1-k)*(j-1), ?_⟩
      apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by decide)
      linear_combination hp - (n+7-9*j + 3*a)*ha
    omega
  obtain ⟨d, hd⟩ := hd
  obtain ⟨v, hv⟩ := hj
  obtain ⟨w, hw⟩ := hk3
  have hh : 27 ∣ 8*(n-1)-9 := by
    refine ⟨-3*d^2 + 3*d*j - j*(j-1) - v + w*(j-1), ?_⟩
    linear_combination hp - (n-1 + 9*d - 9*j)*hd - 9*hv + 9*(j-1)*hw
  exact Int.modEq_iff_dvd.mpr (by omega)

private lemma atSeventyThree {n j : ℤ} (hn : n ≡ 8 [ZMOD 73])
    (hf : thirdCurve n j = 0) : False := by
  have ht : ∀ i : Fin 73, ¬ thirdCurve 8 i.val ≡ 0 [ZMOD 73] := by
    unfold thirdCurve
    decide +kernel
  let i : Fin 73 := ⟨(j % 73).toNat, by omega⟩
  have hj : j ≡ (i.val : ℤ) [ZMOD 73] := by
    change j % 73 = ((j % 73).toNat : ℤ) % 73
    omega
  have hm : thirdCurve n j ≡ thirdCurve 8 i.val [ZMOD 73] := by
    unfold thirdCurve
    exact (((((((((hj.pow 3).mul_left (-27)).add (((hj.pow 2).mul_left 27).mul hn)).add
      ((hj.pow 2).mul_left 27)).sub ((hj.mul_left 9).mul (hn.pow 2))).sub
      (hj.mul_left 18)).add (hn.pow 3)).add ((hn.pow 2).mul_left 5)).sub
      (hn.mul_left 22)).add_right 16
  rw [hf] at hm
  exact ht i hm.symm

private lemma power {n : ℕ} (h27 : n ≡ 19 [MOD 27]) (he : ∃ k, n = 2 ^ k) :
    n ≡ 8 [MOD 73] := by
  obtain ⟨k, rfl⟩ := he
  have hh : ∀ r : Fin 18, 2 ^ r.val ≡ 19 [MOD 27] → 2 ^ r.val ≡ 8 [MOD 73] := by
    decide +kernel
  have hper (m : ℕ) (hm : 2 ^ 18 ≡ 1 [MOD m]) : 2 ^ k ≡ 2 ^ (k % 18) [MOD m] := by
    calc
      2 ^ k = 2 ^ (k % 18 + 18 * (k / 18)) := by rw [Nat.mod_add_div]
      _ = 2 ^ (k % 18) * (2 ^ 18) ^ (k / 18) := by rw [pow_add, pow_mul]
      _ ≡ 2 ^ (k % 18) * 1 ^ (k / 18) [MOD m] := (hm.pow _).mul_left _
      _ = _ := by simp
  exact (hper 73 (by decide)).trans (hh ⟨k % 18, by omega⟩
    ((hper _ (by decide)).symm.trans h27))

end ThirdCurve

/-- The exceptional cubic parametrized by
`n=(r³-9r+16)/8` and `j=r(r-1)(r+5)/24` contains no bad pair. -/
theorem i3_not_third_curve {n j : ℕ} (hj : 3 < j) (hjn : 2 * j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    thirdCurve n j ≠ 0 := by
  intro hf
  obtain ⟨_, _, h1, h2⟩ := i3_constraints hj hjn hg
  zify [show 2 ≤ n by omega, show 1 ≤ n by omega, show 2 ≤ j by omega,
    show 1 ≤ j by omega] at h1 h2
  have hh := ThirdCurve.atThree (by omega : 2 < (n : ℤ)) h1 h2 hf
  have h27 : n ≡ 19 [MOD 27] := by
    unfold Nat.ModEq
    unfold Int.ModEq at hh
    omega
  have h0 : cpart n ∣ j := by
    simpa using cpart_dvd_prod (k := 0) (by norm_num) (by omega) (show j ≤ n by omega) hg
  have hd : cpart n ∣ 16 := by
    have hn := cpart_dvd n
    zify at h0 hn ⊢
    obtain ⟨x, hx⟩ := hn
    obtain ⟨y, hy⟩ := h0
    unfold thirdCurve at hf
    refine ⟨y*(27*j^2 - 27*j*n - 27*j + 9*n^2 + 18) - x*(n^2+5*n-22), ?_⟩
    linear_combination hf + (27*j^2-27*j*n-27*j+9*n^2+18)*hy - (n^2+5*n-22)*hx
  have hc : cpart n = 1 := by
    have hc' := cpart_odd (show n ≠ 0 by omega)
    have hco := Nat.prime_two.coprime_iff_not_dvd.mpr hc'
    exact Nat.eq_one_of_dvd_one ((hco.symm.pow_right 4).dvd_of_dvd_mul_left
      (by simpa using hd : cpart n ∣ 2 ^ 4 * 1))
  have hn2 : ∃ k, n = 2 ^ k := by
    have he := decomp n
    unfold Nat.ModEq at h27
    rw [hc, e3_eq_zero_of_not_dvd (by omega : ¬ 3 ∣ n), pow_zero, mul_one, mul_one] at he
    exact ⟨_, he.symm⟩
  have h73 := ThirdCurve.power h27 hn2
  exact ThirdCurve.atSeventyThree (by unfold Int.ModEq; unfold Nat.ModEq at h73; omega) hf

end Erdos699I3
