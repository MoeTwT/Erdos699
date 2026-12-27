module

public import Erdos699.EightMixedGap
public import Erdos699.EightProfileCount

/-!
# Counting rows without partitioning by their positions

If the first and last elements of a chain have the same profile, their
normalized depths overlap. The mixed gap excludes a span of 394 powers
of the first row, independently of the four positions in each row.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Finset Nine

set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1000000

namespace MixedAbs

theorem chain_large {s : Finset ℕ} {P Q k : ℕ} (hq : 0 < Q) (hspan : 394*Q^k ≤ P^k)
    (hs : k < s.card) (hp : ∀ n ∈ s, 1 < n)
    (hg : ∀ n ∈ s, ∀ m ∈ s, n < m → n^P ≤ m^Q) :
    ∃ n ∈ s, ∃ m ∈ s, n^394 ≤ m := by
  let f := s.orderEmbOfFin rfl
  let z : Fin s.card := ⟨0,by omega⟩
  have hf (i : Fin s.card) : f i ∈ s := s.orderEmbOfFin_mem rfl i
  have h (i : ℕ) (hi : i < s.card) : (f z)^(P^i) ≤ (f ⟨i,hi⟩)^(Q^i) := by
    induction i with
    | zero => simp [z]
    | succ i ih =>
      have hlt : f ⟨i,by omega⟩ < f ⟨i+1,hi⟩ := f.strictMono (by exact Nat.lt_succ_self i)
      have ht := hg _ (hf _) _ (hf _) hlt
      rw [pow_succ P i, pow_mul, pow_succ Q i, Nat.mul_comm (Q^i), pow_mul]
      refine (Nat.pow_le_pow_left (ih (by omega)) P).trans ?_
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      exact Nat.pow_le_pow_left ht _
  refine ⟨f z,hf _,f ⟨k,hs⟩,hf _,?_⟩
  apply (Nat.pow_le_pow_iff_left (pow_ne_zero k hq.ne')).mp
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (hp _ (hf z))) hspan).trans (h k hs)

theorem chain_small {s : Finset ℕ} {P Q k : ℕ} (hq : 0 < Q) (hspan : 394*Q^k ≤ P^k)
    (hg : ∀ n ∈ s, ∀ m ∈ s, n < m → n^P ≤ m^Q)
    (hoverlap : ∀ n ∈ s, ∀ m ∈ s, let L := Nine.low 9 1000000 n; let M := Nine.low 9 1000000 m
      2350000 ≤ min (L 2) (M 2) + min (L 3) (M 3) + min (L 5) (M 5) + min (L 7) (M 7))
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ k := by
  have hp (n : ℕ) (hn : n ∈ s) : 1 < n := by
    obtain ⟨j,hij,hj,_⟩ := hbad n hn
    omega
  by_contra! hs
  obtain ⟨n,hn,m,hm,h⟩ := chain_large hq hspan hs hp hg
  obtain ⟨j,hij,hj,h₁⟩ := hbad n hn
  obtain ⟨j',hij',hj',h₂⟩ := hbad m hm
  have hb := hp n hn
  have hl := Nat.le_log_of_pow_le hb h
  let r := Nat.log n m + 3 + min 1 (Nat.log n m / 506)
  refine mixed_abs_gap (r:=r) hij hj h₁ hij' hj' h₂ (hoverlap n hn m hm)
    (by unfold r; omega) ?_ ?_
  · rw [show r-(3+min 1 (r/510)) = Nat.log n m by unfold r; omega]
    exact Nat.pow_log_le_self _ (Nat.ne_of_gt (Nat.zero_lt_of_lt (hp _ hm)))
  · rw [show r-(2+min 1 (r/510)) = Nat.log n m + 1 by unfold r; omega]
    exact Nat.lt_pow_succ_log_self hb m

end MixedAbs

theorem mixed_count_of_growth {s : Finset ℕ} {P Q k : ℕ} (hq : 0 < Q) (hspan : 394*Q^k ≤ P^k)
    (hg : ∀ n ∈ s, ∀ m ∈ s, n < m → pairedProfile (levels n) = pairedProfile (levels m) →
      n^P ≤ m^Q)
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ k * 551 := by
  let f := fun n => pairedProfile (levels n)
  have hf (n : ℕ) (hn : n ∈ s) : f n ∈ allowedProfiles := by
    obtain ⟨j,hij,hj,h⟩ := hbad n hn
    exact paired_profile_allowed hij hj h
  rw [← allowedProfiles_card]
  refine card_le_mul_card_image_of_maps_to hf k ?_
  intro b _
  have heq {n m : ℕ} (hn : n ∈ s.filter fun z => f z = b) (hm : m ∈ s.filter fun z => f z = b) :
      f n = f m := (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
  refine MixedAbs.chain_small hq hspan ?_ ?_ (fun n hn => hbad n (mem_filter.mp hn).1)
  · intro n hn m hm hlt
    exact hg _ (mem_filter.mp hn).1 _ (mem_filter.mp hm).1 hlt (heq hn hm)
  · intro n hn m hm
    obtain ⟨j,hij,hj,h⟩ := hbad n (mem_filter.mp hn).1
    obtain ⟨j',hij',hj',h'⟩ := hbad m (mem_filter.mp hm).1
    exact paired_overlap (paired_bounds hij hj h) (paired_bounds hij' hj' h') (heq hn hm)

/-- Thirty-nine rows per allowed profile suffice at growth rate 7/6. -/
theorem mixed_count {s : Finset ℕ}
    (hg : ∀ n ∈ s, ∀ m ∈ s, n < m → pairedProfile (levels n) = pairedProfile (levels m) →
      n^7 ≤ m^6)
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ 21489 :=
  mixed_count_of_growth (by decide : 0 < 6) (by decide : 394*6^39 ≤ 7^39) hg hbad

end Erdos699.Peaks.Eight
