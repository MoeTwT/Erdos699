module

public import Erdos699.SevenSpacing
public import Erdos699.SevenOrder201
public import Erdos699.SevenOrder120
public import Erdos699.SevenOrder102

/-!
# Lifting the remaining residue triple

The three offsets remain fixed as the moduli grow. The bound on the
number of residue classes uses injectivity of the Chinese remainder
map. No enumeration of the large modulus is needed.
-/

@[expose] public section
namespace Erdos699.Seven
open Finset Peaks Peaks.Slots

set_option exponentiation.threshold 3000000

/-- The last order after the joint estimates. -/
def survivors : Finset (ℕ × ℕ × ℕ) :=
  {(0,2,1)}

theorem survivor {n : ℕ} (h : Bad n) : tag n ∈ survivors := by
  have ht : ∀ t ∈ tags, t ∈ survivors ∨ t = (2,0,1) ∨ t = (1,2,0) ∨ t = (1,0,2) := by decide +kernel
  rcases ht _ (tag_mem h) with he | he
  · exact he
  · obtain ⟨j,hi,hj,hb⟩ := h
    have hd := (pattern hi hj hb).2
    change AtSlots n (tag n).1 (tag n).2.1 (tag n).2.2 at hd
    rcases he with he | he | he
    · rw [he] at hd
      exact (no201 ⟨j,hi,hj,hb⟩ hd).elim
    · rw [he] at hd
      exact (no120 ⟨j,hi,hj,hb⟩ hd).elim
    · rw [he] at hd
      exact (no102 ⟨j,hi,hj,hb⟩ hd).elim

/-- A convenient small modulus for testing a row. -/
def classes : Finset ℕ :=
  {776}

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
private theorem table : ∀ t : Fin 1800, tag t.val ∈ survivors ↔ t.val ∈ classes := by
  decide +kernel

theorem residue {n : ℕ} (h : Bad n) : n % 1800 ∈ classes := by
  have he : tag (n%1800) = tag n := by
    simp only [tag, Prod.mk.injEq]
    omega
  exact (table ⟨n%1800, Nat.mod_lt _ (by decide)⟩).mp (he.symm ▸ survivor h :
    tag (n%1800) ∈ survivors)

/-- The single class left by the three joint estimates. -/
theorem residue776 {n : ℕ} (h : Bad n) : n % 1800 = 776 :=
  Finset.mem_singleton.mp (residue h)

/-- The earlier parity formulation follows as well. -/
theorem residue_of_parity {n : ℕ} (h : Bad n) :
    n % 1800 = if n % 2 = 0 then 776 else 1377 := by
  have he := residue776 h
  split <;> omega

/-- The three exponents can be chosen independently, up to the square-root cutoff. -/
theorem lift_sqrt {n a b c : ℕ} (h : Bad n) (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (ua : (2^a)^2 ≤ n) (ub : (3^b)^2 ≤ n) (uc : (5^c)^2 ≤ n) :
    (n % 2^a, n % 3^b, n % 5^c) = tag n := by
  have hn := floor_of_bad h
  obtain ⟨h₂,h₃,h₅⟩ := large_powers h
  obtain ⟨j,hij,hj,hbad⟩ := h
  obtain ⟨hp,d₂,d₃,d₅⟩ := pattern hij hj hbad
  have small : ∀ t ∈ tags, t.1 ≤ 2 ∧ t.2.1 ≤ 2 ∧ t.2.2 ≤ 2 := by decide +kernel
  obtain ⟨t₂,t₃,t₅⟩ := small _ hp
  have step {p k t : ℕ} (hp : 2 ≤ p) (hk : 3 ≤ k) (ht : t ≤ 2)
      (hu : (p^k)^2 ≤ n) (hl : n < (top n 7 p)^2) (hd : top n 7 p ∣ n-t) :
      n % p^k = t := by
    have he : k ≤ depth n 7 p := by
      by_contra! hh
      exact (not_le_of_gt hl) ((Nat.pow_le_pow_left (Nat.pow_le_pow_right
        (by omega : 0 < p) hh.le) _).trans hu)
    have hv : p^k ∣ n-t := (pow_dvd_pow _ he).trans hd
    have hw : 8 ≤ p^k := (Nat.pow_le_pow_left hp 3).trans (Nat.pow_le_pow_right (by omega) hk)
    have hr := Nat.add_mod (n-t) t (p^k)
    rw [Nat.sub_add_cancel (by omega : t ≤ n), Nat.mod_eq_zero_of_dvd hv, zero_add,
      Nat.mod_mod, Nat.mod_eq_of_lt (by omega : t < p^k)] at hr
    exact hr
  exact Prod.ext (step (by decide) ha t₂ ua h₂ d₂)
    (Prod.ext (step (by decide) hb t₃ ub h₃ d₃) (step (by decide) hc t₅ uc h₅ d₅))

theorem lift_tag {k n : ℕ} (h : Bad n) (hk : 3 ≤ k) (hu : (5^k)^11 ≤ n^5) :
    (n % 2^k, n % 3^k, n % 5^k) = tag n := by
  have ht := tag_mem h
  have hb : n%8 < 7 ∧ n%9 < 7 ∧ n%25 < 7 := by
    have hl : ∀ t ∈ tags, t.1 < 7 ∧ t.2.1 < 7 ∧ t.2.2 < 7 := by decide +kernel
    exact hl _ ht
  obtain ⟨j,hij,hj,hbad⟩ := h
  have hn := floor_of_bad ⟨j,hij,hj,hbad⟩
  obtain ⟨_,d2,d3,d5⟩ := pattern hij hj hbad
  obtain ⟨h2,h3,h5⟩ := strong_factors hn hij hj hbad
  have hs (p : ℕ) (hp : p ≤ 5) : (p^k)^26400 ≤ n^12057 := by
    have hw := Nat.pow_le_pow_left ((Nat.pow_le_pow_left
      (Nat.pow_le_pow_left hp k) 11).trans hu) 2400
    rw [← pow_mul (p^k) 11 2400, ← pow_mul n 5 2400] at hw
    exact hw.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hw (p : ℕ) (hp : 2 ≤ p) : 7 ≤ p^k :=
    le_trans (by decide : 7 ≤ 2^3) ((Nat.pow_le_pow_right (by decide) hk).trans
      (Nat.pow_le_pow_left hp _))
  simp only [tag, Prod.mk.injEq]
  exact ⟨lock_offset (j:=j) (by omega) Nat.prime_two hb.1 (hw 2 le_rfl) (hs 2 (by decide)) h2 d2,
    lock_offset (j:=j) (by omega) Nat.prime_three hb.2.1 (hw 3 (by decide)) (hs 3 (by decide)) h3 d3,
    lock_offset (j:=j) (by omega) (by decide : Nat.Prime 5) hb.2.2 (hw 5 (by decide))
      (hs 5 le_rfl) h5 d5⟩

private theorem high_bound {n : ℕ} (h : Bad n) : (5^100000)^11 ≤ n^5 := by
  have h₁ : 5^100000 ≤ (2:ℕ)^234000 := by decide +kernel
  refine (Nat.pow_le_pow_left h₁ 11).trans (le_trans ?_ (Nat.pow_le_pow_left (floor_of_bad h) 5))
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by decide)

theorem high_tag {n : ℕ} (h : Bad n) :
    (n % 2^100000, n % 3^100000, n % 5^100000) ∈ survivors := by
  rw [lift_tag h (by decide) (high_bound h)]
  exact survivor h

private theorem same_class {n m k : ℕ}
    (he : (n % 2^k, n % 3^k, n % 5^k) = (m % 2^k, m % 3^k, m % 5^k)) :
    n % 30^k = m % 30^k := by
  simp only [Prod.mk.injEq] at he
  have h (p : ℕ) (hd : n % p^k = m % p^k) : n ≡ m [MOD p^k] := hd
  have h23 := (Nat.modEq_and_modEq_iff_modEq_mul
    ((by decide : Nat.Coprime 2 3).pow k k)).mp ⟨h 2 he.1,h 3 he.2.1⟩
  rw [← mul_pow] at h23
  have hall := (Nat.modEq_and_modEq_iff_modEq_mul
    ((by decide : Nat.Coprime (2*3) 5).pow k k)).mp ⟨h23,h 5 he.2.2⟩
  rw [← mul_pow] at hall
  exact hall

/-- For each admissible k, at most one residue occurs modulo 30^k. -/
theorem class_count {k : ℕ} (hk : 3 ≤ k) (S : Finset ℕ)
    (hS : ∀ r ∈ S, ∃ n : ℕ, Bad n ∧ (5^k)^11 ≤ n^5 ∧ n % 30^k = r) : S.card ≤ 1 := by
  classical
  have hw : ∀ r : ℕ, ∃ n : ℕ, r ∈ S → Bad n ∧ (5^k)^11 ≤ n^5 ∧ n % 30^k = r := by
    intro r
    by_cases hr : r ∈ S
    · obtain ⟨n,hn⟩ := hS r hr
      exact ⟨n,fun _ => hn⟩
    exact ⟨0,fun h => (hr h).elim⟩
  choose f hf using hw
  rw [← show survivors.card = 1 by decide +kernel]
  apply card_le_card_of_injOn (fun r => tag (f r))
  · exact fun r hr => survivor (hf r hr).1
  · intro a ha b hb he
    obtain ⟨h1,h2,h3⟩ := hf a ha
    obtain ⟨h4,h5,h6⟩ := hf b hb
    exact h3.symm.trans ((same_class ((lift_tag h1 hk h2).trans
      (he.trans (lift_tag h4 hk h5).symm))).trans h6)

theorem high_class_count (S : Finset ℕ)
    (hS : ∀ r ∈ S, ∃ n : ℕ, Bad n ∧ n % 30^100000 = r) : S.card ≤ 1 := by
  apply class_count (k:=100000) (by decide)
  intro r hr
  obtain ⟨n,hb,he⟩ := hS r hr
  exact ⟨n,hb,high_bound hb,he⟩

end Erdos699.Seven
