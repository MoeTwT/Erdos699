module

public import Erdos699.EightRowClasses
public import Erdos699.EightRowSmooth
public import Erdos699.EightMidCharacter

/-!
# A period test for a smooth member of the length-eight interval

The small-prime powers pin down all four residues. For a smooth term
with just one large prime power, the other factors are determined by
the residue of the row modulo 210 cubed. Checking one period modulo
12600 and 16 forces a nearby position at a prescribed distance.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots

set_option maxHeartbeats 32000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 1000000000

private def adj (r t p c : ℕ) : Prop :=
  ∃ q ∈ [2,3,5,7], p ≠ q ∧ ∃ u ∈ [0,1,2],
    r % q^3 = t+c*p^u ∨ t = r % q^3+c*p^u

private instance (r t p c : ℕ) : Decidable (adj r t p c) := by
  unfold adj
  infer_instance

private def test (r p : ℕ) : Prop :=
  let t := r % p^3
  let c := Nat.gcd (r+9261000-t) 9261000 / p^3
  (t = 1 ∧ r = 7745626) ∨
    ((∀ q ∈ [2,3,5,7], q ≠ p → r % q^3 ≠ t) ∧
      (adj r t p c ∨ ∀ b ∈ List.range 60,
        (c*p^(4+b)+t) % 12600 ≠ r % 12600 ∨ (c*p^(4+b)+t) % 16 ≠ r % 8))

private instance (r p : ℕ) : Decidable (test r p) := by
  unfold test
  dsimp only
  infer_instance

private theorem verified : ∀ r ∈ rowClasses, ∀ p ∈ [2,3,5,7], test r p := by
  decide +kernel

private theorem reduce_exp {p : ℕ} (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) (e : ℕ) :
    ∃ b < 60, p^(4+e) ≡ p^(4+b) [MOD 25200] := by
  have h0 : p^(4+60) ≡ p^4 [MOD 25200] := by
    rcases hp with rfl|rfl|rfl|rfl <;> decide
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    by_cases h : e < 60
    · exact ⟨e,h,Nat.ModEq.refl _⟩
    obtain ⟨b,hb,he⟩ := ih (e-60) (by omega)
    have h1 := h0.mul_right (p^(e-60))
    rw [← pow_add,← pow_add,show 4+60+(e-60) = 4+e by omega] at h1
    exact ⟨b,hb,h1.trans he⟩

theorem stable_small {n j q : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hq : q ∈ indices 8) : n % q^3 ≤ 7 ∧ top n 8 q ∣ n - n % q^3 := by
  obtain ⟨s,hs,hd⟩ := locate (by decide : 1 ≤ 8) n q
  have he : n % q^3 = s := stable_residue hij hj hbad hq hs hd
    (Nat.pow_le_pow_left (Finset.mem_filter.mp hq).2.two_le 3)
    (by
      have hu : q ≤ 2^3 := (Finset.mem_range.mp (Finset.mem_filter.mp hq).1).le
      refine (Nat.pow_le_pow_left hu 3).trans ?_
      rw [← pow_mul]
      rcases four_cases hq with rfl|rfl|rfl|rfl <;> exact Nat.pow_le_pow_right (by decide) (by decide))
  rw [he]
  exact ⟨by omega,hd⟩

private theorem smooth_peak {m : ℕ} (hb : 9261000 < m)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → p < 8) :
    ∃ p ∈ [2,3,5,7], p^3 ∣ m := by
  by_contra he
  have hd : m ∣ 9261000 := by
    apply (Nat.factorization_le_iff_dvd (by omega : m ≠ 0) (by decide : (9261000:ℕ) ≠ 0)).mp
    intro p
    by_cases hp : p.Prime
    · by_cases hm : p ∣ m
      · have hl := hs p hp hm
        have h₁ : p ∈ [2,3,5,7] := by
          interval_cases p <;> first | decide | exact absurd hp (by decide)
        have h₂ : p^3 ∣ 9261000 := by
          interval_cases p <;> first | decide | exact absurd hp (by decide)
        have h₃ := (hp.pow_dvd_iff_le_factorization (by decide : (9261000:ℕ) ≠ 0)).mp h₂
        by_contra! hf
        exact he ⟨p,h₁,(hp.pow_dvd_iff_le_factorization (by omega : m ≠ 0)).mpr (by omega)⟩
      · rw [Nat.factorization_eq_zero_of_not_dvd hm]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime m hp]
      exact Nat.zero_le _
  exact hb.not_ge (Nat.le_of_dvd (by decide) hd)


private theorem small_mem {p : ℕ} (hp : p ∈ [2,3,5,7]) : p ∈ indices 8 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> decide

private theorem small_reduce {n p : ℕ} (hp : p ∈ [2,3,5,7]) :
    n % 9261000 % p^3 = n % p^3 := by
  apply Nat.mod_mod_of_dvd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> decide

private theorem mod16 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    n % 16 = n % 8 := by
  have h := stable_small (q:=2) hij hj hbad (by decide)
  exact stable_residue (r:=4) hij hj hbad (by decide) (Nat.lt_succ_of_le h.1) h.2 (by decide)
    (Nat.pow_le_pow_right (by decide) (by decide))

private theorem adj_of_form {n j p t c d : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) (he : n = c*p^(4+d)+t)
    (ha : adj (n%9261000) t p c ∨ ∀ b ∈ List.range 60,
        (c*p^(4+b)+t) % 12600 ≠ n%9261000 % 12600 ∨ (c*p^(4+b)+t) % 16 ≠ n%9261000 % 8) :
    adj (n%9261000) t p c := by
  rcases ha with h|h
  · exact h
  obtain ⟨b,hb,hpow⟩ := reduce_exp hp d
  have hmod : n ≡ c*p^(4+b)+t [MOD 25200] :=
    (show n ≡ c*p^(4+d)+t [MOD 25200] by rw [← he]).trans ((hpow.mul_left c).add_right t)
  rcases h b (List.mem_range.mpr hb) with h₁|h₂
  · rw [Nat.mod_mod_of_dvd _ (by decide : 12600 ∣ 9261000)] at h₁
    exact False.elim (h₁ (Nat.ModEq.of_dvd (by decide : 12600 ∣ 25200) hmod.symm))
  · rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 9261000),← mod16 hij hj hbad] at h₂
    exact False.elim (h₂ (Nat.ModEq.of_dvd (by decide : 16 ∣ 25200) hmod.symm))

private theorem big_term {N n t : ℕ} (hN : 24 ≤ N) (hn : 2^N ≤ n) (ht : t < 8) :
    9261000 < n-t := by
  have hx : 2^24 ≤ n := (Nat.pow_le_pow_right (by decide) hN).trans hn
  omega

theorem offset_pattern {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hs : ∀ q : ℕ, q.Prime → q ∣ n-t → q < 8) :
    ∃ p ∈ indices 8, ∃ q ∈ indices 8, ∃ c d u : ℕ, p ≠ q ∧ 0 < c ∧ u ≤ 2 ∧
      n = c*p^d+t ∧ (n%q^3 = t+c*p^u ∨ t = n%q^3+c*p^u) := by
  have hbig := big_term (by decide : 24 ≤ 100000000) (large hij hj hbad) ht
  obtain ⟨p,hp,hpow⟩ := smooth_peak hbig hs
  have hpr := small_mem hp
  have hpp : p.Prime := (Finset.mem_filter.mp hpr).2
  have hres : n%9261000 % p^3 = t := by
    rw [small_reduce hp]
    have hnt := ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hpow).symm
    exact Eq.trans hnt (Nat.mod_eq_of_lt (ht.trans_le (Nat.pow_le_pow_left hpp.two_le 3)))
  have hw := verified _ (class_of_failure hij hj hbad) p hp
  unfold test at hw
  dsimp only at hw
  rw [hres] at hw
  rcases hw with ⟨rfl,hr⟩|⟨huniq,hadj⟩
  · have reduce (q : ℕ) (hq : q ∈ [2,3,5,7]) : n % q^3 = 7745626 % q^3 := by
      rw [← small_reduce hq,hr]
    obtain ⟨q,hq,h8,hd⟩ := mid_large_prime (by omega : 8 < n)
      ((reduce 2 (by decide)).trans (by decide)) ((reduce 3 (by decide)).trans (by decide))
      ((reduce 5 (by decide)).trans (by decide)) ((reduce 7 (by decide)).trans (by decide))
    exact False.elim ((hs _ hq hd).not_ge h8)
  have ho (q : ℕ) (hq : q.Prime) (h8 : q < 8) (hne : q ≠ p) (hd : q^3 ∣ n-t) : False := by
    have hq' : q ∈ [2,3,5,7] := by
      interval_cases q <;> first | decide | exact absurd hq (by decide)
    apply huniq q hq' hne
    rw [small_reduce hq']
    have hnt := ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd).symm
    exact Eq.trans hnt (Nat.mod_eq_of_lt (ht.trans_le (Nat.pow_le_pow_left hq.two_le 3)))
  have hp' : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using hp
  obtain ⟨e,he⟩ := row_smooth_form (by omega : 0 < n-t) hp' hs hpow ho
  have hm : n%9261000+9261000-t ≡ n-t [MOD 9261000] := by
    apply Nat.ModEq.add_right_cancel' t
    rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
    exact (Nat.ModEq.add (Nat.mod_modEq n 9261000) (dvd_refl 9261000).modEq_zero_nat).trans
      (by rw [Nat.add_zero])
  rw [hm.gcd_eq] at hadj
  cases e with
  | zero =>
    have h₁ := Nat.div_mul_le_self (Nat.gcd (n-t) 9261000) (p^3)
    have h₂ := Nat.gcd_le_right (n-t) (by decide : 0 < 9261000)
    rw [Nat.add_zero] at he
    exact False.elim (hbig.not_ge (he.le.trans (h₁.trans h₂)))
  | succ e =>
    let c := Nat.gcd (n-t) 9261000 / p^3
    have he' : n = c*p^(4+e)+t := by
      rw [show 4+e = 3+e.succ by omega,← he,Nat.sub_add_cancel (by omega)]
    have hc : 0 < c := by
      by_contra! hh
      rw [show c = 0 from Nat.eq_zero_of_le_zero hh, zero_mul] at he'
      omega
    obtain ⟨q,hq,hne,u,hu,hs'⟩ := adj_of_form hij hj hbad hp' he' hadj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rw [small_reduce hq] at hs'
    exact ⟨p,hpr,q,small_mem hq,c,4+e,u,hne,hc,by omega,he',hs'⟩

end Erdos699.Peaks.Eight
