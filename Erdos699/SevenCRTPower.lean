module

public import Erdos699.SevenCRTBridge
public import Mathlib.Data.Nat.Log

/-!
# Lifting the three lower bounds for peak powers
-/

@[expose] public section
namespace Erdos699.Seven.LargeCRT
set_option exponentiation.threshold 10000

private theorem from_level {n a p k v j : ℕ} (hp : 1 < p) (ha : 2^a ≤ n)
    (hl : v < Nat.clog n ((p^j)^2400)) (hx : (p^k)^2400 ≤ (2^a)^v) :
    p^k ∣ p^j := by
  have bound : (p^k)^2400 ≤ n^v := hx.trans (Nat.pow_le_pow_left ha _)
  have hlt : p^k < p^j :=
    (Nat.pow_lt_pow_iff_left (by decide : (2400:ℕ) ≠ 0)).mp
      (bound.trans_lt (Nat.pow_lt_of_lt_clog hl))
  exact pow_dvd_pow p ((Nat.pow_lt_pow_iff_right hp).mp hlt).le

theorem Rise021.from_clogs {n a b d₂ d₃ d₅ : ℕ} (hc : Rise021 a b)
    (ha : 2^a ≤ n) (ha2 : 2 ≤ a)
    (hs₂ : 2^d₂ ∣ n) (hs₃ : 3^d₃ ∣ n-2) (hs₅ : 5^d₅ ∣ n-1)
    (hl₂ : 1534 ≤ Nat.clog n ((2^d₂)^2400))
    (hl₃ : 1250 ≤ Nat.clog n ((3^d₃)^2400))
    (heven : n % 2 = 0 →
      1603 ≤ Nat.clog n ((2^d₂)^2400) ∧ 1217 ≤ Nat.clog n ((5^d₅)^2400)) :
    2^b ≤ n := by
  obtain ⟨e,f,g,q,he,hf,hg,hq⟩ := hc
  have hn : 2 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ a by omega)).trans ha
  have hdiv : 2^1 ∣ 2^d₂ := by
    apply from_level (v:=1533) (by decide) ha (by omega)
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hn0 : n % 2 = 0 := Nat.mod_eq_zero_of_dvd (hdiv.trans hs₂)
  obtain ⟨hl₂',hl₅⟩ := heven hn0
  have h₂ : 2^e ∣ 2^d₂ := by
    apply from_level (v:=1602) (by decide) ha (by omega)
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₅ : 5^f ∣ 5^d₅ := by
    apply from_level (v:=1216) (by decide) ha (by omega)
    calc
      _ = (5^3)^(f*800) := by rw [← pow_mul, ← pow_mul]; congr 1; omega
      _ ≤ (2^7)^(f*800) := Nat.pow_le_pow_left (by decide) _
      _ ≤ (2^a)^1216 := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : 3^g ∣ 3^d₃ := by
    apply from_level (v:=1249) (by decide) ha (by omega)
    calc
      _ = (3^5)^(g*480) := by rw [← pow_mul, ← pow_mul]; congr 1; omega
      _ ≤ (2^8)^(g*480) := Nat.pow_le_pow_left (by decide) _
      _ ≤ (2^a)^1249 := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  exact quotient_lower hq hn (h₂.trans hs₂) (h₃.trans hs₃) (h₅.trans hs₅)

end Erdos699.Seven.LargeCRT
