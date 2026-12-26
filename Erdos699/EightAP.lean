module

public import Erdos699.EightAPSmall
public import Erdos699.NineJoint

/-!
# An arithmetic progression restriction on the peaks of 2, 3 and 7

If the peak of 2 is the midpoint of those of 3 and 7, the three
simultaneous lower exponents are bounded by a four-point Padé comparison.
Either orientation of the arithmetic progression is allowed.
-/

@[expose] public section

namespace Erdos699.Peaks.Eight.AP
open Slots Nine
set_option exponentiation.threshold 1000000000

private theorem supply {n p e L a r : ℕ} (hp : 0 < p) (hb : p^1000 ≤ 2^L)
    (hn : 2^(296*(r-1)) ≤ n) (ha : a < low 8 1000000 n p)
    (he : L*(e*r*1000) ≤ 296*(r-1)*a) :
    p^(e*r) ∣ top n 8 p := by
  have h : (p^(e*r))^1000000 ≤ n^a := by
    calc
      _ = (p^1000)^(e*r*1000) := by rw [← pow_mul,← pow_mul]; congr 1; ring
      _ ≤ (2^L)^(e*r*1000) := Nat.pow_le_pow_left hb _
      _ = 2^(L*(e*r*1000)) := (pow_mul ..).symm
      _ ≤ 2^(296*(r-1)*a) := Nat.pow_le_pow_right (by decide) he
      _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left hn _
  apply pow_dvd_pow
  by_contra! ht
  have hl : levelAt 8 1000000 n p ≤ a := Nat.clog_le_of_le_pow
    ((Nat.pow_le_pow_left (Nat.pow_le_pow_right hp ht.le) 1000000).trans h)
  unfold low at ha
  omega

private theorem product {p q c d : ℤ} {r : ℕ}
    (h2 : (2:ℤ)^(190*r) ∣ q)
    (h3 : (3:ℤ)^(120*r) ∣ p+q)
    (h7 : (7:ℤ)^(60*r) ∣ p-q)
    (t2 : (2:ℤ)^(190*r) ∣ c)
    (t3 : (3:ℤ)^(120*r) ∣ c+d)
    (t7 : (7:ℤ)^(60*r) ∣ c-d) :
    mass^r ∣ (d*q-c*p).natAbs := by
  have e2 : (2:ℤ)^(190*r) ∣ d*q-c*p :=
    dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_left t2 _)
  have e3 : (3:ℤ)^(120*r) ∣ d*q-c*p := by
    rw [show d*q-c*p = d*(p+q)-(c+d)*p by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h3 _) (dvd_mul_of_dvd_left t3 _)
  have e7 : (7:ℤ)^(60*r) ∣ d*q-c*p := by
    rw [show d*q-c*p = (-d)*(p-q)-(c-d)*p by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h7 _) (dvd_mul_of_dvd_left t7 _)
  have r2 : 2^(190*r) ∣ (d*q-c*p).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr e2
  have r3 : 3^(120*r) ∣ (d*q-c*p).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr e3
  have r7 : 7^(60*r) ∣ (d*q-c*p).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr e7
  have h23 := (by decide : Nat.Coprime 2 3).pow (190*r) (120*r)
  have h27 := (by decide : Nat.Coprime 2 7).pow (190*r) (60*r)
  have h37 := (by decide : Nat.Coprime 3 7).pow (120*r) (60*r)
  rw [mass,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul]
  exact (h27.mul_left h37).mul_dvd_of_dvd_of_dvd
    (h23.mul_dvd_of_dvd_of_dvd r2 r3) r7

private theorem of_log {n s₂ s₃ s₇ : ℕ} (hn8 : 8 ≤ n) (hlog : 100000000 ≤ Nat.log 2 n)
    (h₂ : s₂ < 8) (h₃ : s₃ < 8) (h₇ : s₇ < 8)
    (d₂ : top n 8 2 ∣ n-s₂) (d₃ : top n 8 3 ∣ n-s₃) (d₇ : top n 8 7 ∣ n-s₇)
    (hap : s₃+s₇ = 2*s₂) (hne : s₃ ≠ s₇) :
    low 8 1000000 n 2 ≤ 642000 ∨ low 8 1000000 n 3 ≤ 643000 ∨
      low 8 1000000 n 7 ≤ 570000 := by
  let r := Nat.log 2 n / 296 + 1
  have hr : 10000 ≤ r := by unfold r; omega
  have hnr : n < 2^(296*r) := by
    refine (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le ?_
    exact Nat.pow_le_pow_right (by decide) (by unfold r; omega)
  have hlow : 2^(296*(r-1)) ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by unfold r; omega : 296*(r-1) ≤ Nat.log 2 n)).trans
      (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  by_contra! h
  obtain ⟨l₂,l₃,l₇⟩ := h
  let c : ℤ := (n:ℤ)-s₂
  let d : ℤ := (s₇:ℤ)-s₂
  obtain ⟨p,q,hpq,h2,h3,h7,hz⟩ := small_form (c:=c) (d:=d) (by omega) hnr
    (by unfold c; omega) (by unfold d; omega) (by unfold d; omega)
  have t₂ : (2:ℤ)^(190*r) ∣ c := by
    unfold c
    rw [← Nat.cast_sub (by omega : s₂ ≤ n)]
    exact_mod_cast (supply (e:=190) (L:=1000) (by decide) le_rfl hlow l₂ (by omega)).trans d₂
  have t₃ : (3:ℤ)^(120*r) ∣ c+d := by
    rw [show c+d = ((n-s₃ : ℕ):ℤ) by unfold c d; omega]
    exact_mod_cast (supply (e:=120) (L:=1585) (by decide) (by decide +kernel) hlow l₃ (by omega)).trans d₃
  have t₇ : (7:ℤ)^(60*r) ∣ c-d := by
    rw [show c-d = ((n-s₇ : ℕ):ℤ) by unfold c d; omega]
    exact_mod_cast (supply (e:=60) (L:=2808) (by decide) (by decide +kernel) hlow l₇ (by omega)).trans d₇
  exact (not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hpq) (product h2 h3 h7 t₂ t₃ t₇))) hz

private theorem base {n t : ℕ} (ht : 3 ≤ t) (hn : 2^t ≤ n) :
    8 ≤ n ∧ t ≤ Nat.log 2 n := by
  exact ⟨(Nat.pow_le_pow_right (by decide : 0 < 2) ht).trans hn,
    Nat.le_log_of_pow_le (by decide) hn⟩

theorem restrict {n s₂ s₃ s₇ : ℕ} (hn : 2^100000000 ≤ n)
    (h₂ : s₂ < 8) (h₃ : s₃ < 8) (h₇ : s₇ < 8)
    (d₂ : top n 8 2 ∣ n-s₂) (d₃ : top n 8 3 ∣ n-s₃) (d₇ : top n 8 7 ∣ n-s₇)
    (hap : s₃+s₇ = 2*s₂) (hne : s₃ ≠ s₇) :
    low 8 1000000 n 2 ≤ 642000 ∨ low 8 1000000 n 3 ≤ 643000 ∨
      low 8 1000000 n 7 ≤ 570000 := by
  obtain ⟨hn8,hlog⟩ := base (t:=100000000) (by decide) hn
  exact of_log hn8 hlog h₂ h₃ h₇ d₂ d₃ d₇ hap hne

end Erdos699.Peaks.Eight.AP
