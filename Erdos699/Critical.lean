/-
The final comparison uses the bounds of @sezryo (Open Math Agents,
Apache-2.0), adapted in OmaThirtyFive.lean and ClippedGain.lean.
For the upstream notice see LICENSES/OpenMathAgents-NOTICE.txt.
-/
module

public import Erdos699.ClippedGain
public import Erdos699.PowerSieve
public import Erdos699.ShortColumns

/-!
# Three columns with zero exponent difference

At indices 28, 31 and 34 the triangle estimate and the naive upper bound
on the product of the small prime powers have identical exponents. For
at least five bases among 2, 3, 5, 7, 11, 13 every power causing a carry
is at most n/7. The resulting factor 7^5 is enough to close the comparison.
-/

@[expose] public section

namespace Erdos699.PowerSieve
open Finset E699Whole

private def exceptional (n p : ℕ) : Prop :=
  ∃ u a : ℕ, 1 ≤ u ∧ u ≤ 6 ∧ ¬p ∣ u ∧ n ≤ u*p^a + 33 ∧ u*p^a ≤ n

private theorem exception_of_carry {n i p d : ℕ} (hn : 8192 ≤ n) (hi : i ≤ 34) (hp : p.Prime)
    (hc : p^d ≤ i%p^d + (n-i)%p^d) (hbig : n / 7 < p^d) : exceptional n p := by
  have hh := carry_residue (by omega : i ≤ n) (by omega : 1 < p^d) hc
  have := Nat.mod_lt (n-i) (show 0 < p^d by omega)
  have ht : n % p^d ≤ 33 := by
    have := Nat.mod_le i (p^d)
    omega
  let x := n - n % p^d
  have hx : x ≠ 0 := by unfold x; omega
  have hdiv : p^d ∣ x := Nat.dvd_sub_mod n
  have hd : d ≤ x.factorization p := (hp.pow_dvd_iff_le_factorization hx).mp hdiv
  let u := x / p ^ x.factorization p
  have hu := Nat.ordCompl_pos p hx
  have he : u * p ^ x.factorization p = x := by
    rw [Nat.mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self x p
  have hu6 : u ≤ 6 := by
    by_contra! hu7
    have hl := Nat.mul_le_mul hu7 (Nat.pow_le_pow_right hp.pos hd)
    rw [he] at hl
    unfold x at hl
    omega
  refine ⟨u, x.factorization p, hu, hu6, Nat.not_dvd_ordCompl hp hx, ?_⟩
  rw [he]
  unfold x
  omega

private theorem five_bases {n : ℕ} (hn : 8192 ≤ n) :
    ∃ S : Finset ℕ, S.card = 5 ∧ S ⊆ bases.toFinset ∧ ∀ p ∈ S, ¬ exceptional n p := by
  have hex : ∃ q ∈ bases, ∀ p ∈ bases, exceptional n p → p = q := by
    by_cases he : ∃ q ∈ bases, exceptional n q
    · obtain ⟨q, hq, v, b, hv1, hv6, hqv, hnq, hqn⟩ := he
      refine ⟨q, hq, ?_⟩
      rintro p hp ⟨u, a, hu1, hu6, hpu, hnp, hpn⟩
      exact exclusive (a := a) (b := b) hp hq hu1 hu6 hv1 hv6 hpu hqv (by omega) (by omega) (by omega) (by omega)
    · exact ⟨2, by decide, fun p hp h => (he ⟨p, hp, h⟩).elim⟩
  obtain ⟨q, hq, h⟩ := hex
  have hcard : ∀ r ∈ bases, (bases.toFinset.erase r).card = 5 := by decide +kernel
  refine ⟨_, hcard q hq, erase_subset _ _, ?_⟩
  intro p hp he
  obtain ⟨hne, hmem⟩ := mem_erase.mp hp
  exact hne (h p (List.mem_toFinset.mp hmem) he)

private theorem capped_product {n i : ℕ} (hn : 8192 ≤ n) (hi : 28 ≤ i)
    {S : Finset ℕ} (hs : S.card = 5) (hb : S ⊆ bases.toFinset) :
    let P := (range i).filter Nat.Prime
    let T := fun p => if p ∈ S then n/7 else n
    7^5 * (∏ p ∈ P, p ^ Nat.log p (T p)) ≤ n ^ P.card := by
  intro P T
  have hbase : ∀ p ∈ bases, p < 28 ∧ p.Prime := by decide +kernel
  have hsub : S ⊆ P := by
    intro p hp
    have h := hbase p (List.mem_toFinset.mp (hb hp))
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), h.2⟩
  have hprod : (∏ p ∈ P, if p ∈ S then 7 else 1) = 7^5 := by
    rw [← prod_filter]
    have h : P.filter (· ∈ S) = S := by
      ext p
      exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    rw [h, prod_const, hs]
  rw [← hprod, ← prod_mul_distrib, ← prod_const]
  apply prod_le_prod
  intro p _
  unfold T
  by_cases h : p ∈ S
  · rw [ite_eq_left h, ite_eq_left h]
    have := Nat.pow_log_le_self p (by omega : n / 7 ≠ 0)
    omega
  · rw [ite_eq_right h, ite_eq_right h, one_mul]
    exact Nat.pow_log_le_self _ (by omega)

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem late {n i j : ℕ} (hi : i = 28 ∨ i = 31 ∨ i = 34) (hn : 8192 ≤ n)
    (hij : i < j) (hj : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  obtain ⟨S, hs, hb, hexc⟩ := five_bases hn
  let T := fun p => if p ∈ S then n/7 else n
  have ht (p : ℕ) : T p ≤ n := by unfold T; split <;> omega
  have ht' (p : ℕ) : i ≤ T p := by unfold T; split <;> omega
  have stop (p : ℕ) (hp : p.Prime) (d : ℕ) (_ : 1 ≤ d)
      (hc : p^d ≤ i%p^d + (n-i)%p^d) : p^d ≤ T p := by
    unfold T
    split
    · next h =>
        by_contra! hbig
        exact hexc p h (exception_of_carry hn (by omega : i ≤ 34) hp hc hbig)
    · have h₁ := Nat.mod_le i (p^d)
      have h₂ := Nat.mod_le (n-i) (p^d)
      omega
  let K := 2*i/3 + 1
  let m := 3*K+1-i
  let A := K*(K+1)/2
  let D := i*m-3*A
  let P := (range i).filter Nat.Prime
  let f (q : ℕ) := if i%q = 0 then m else
    min m (K/q*(3*(q-1)-(q-1+i%q)) + (3*(K%q)-(q-1+i%q)))
  let g (p : ℕ) := ((List.range' 1 (Nat.log p (i-1))).map (fun d => f (p^d))).sum
  let B := ∏ p ∈ P, p ^ g p
  let L := ∏ p ∈ P, p ^ Nat.log p (T p)
  let U : ℕ := 16000 ^ m
  have hok : 3*A + P.card*m ≤ i*m ∧
      (8192^i * i.factorial)^m ≤ U * ((8193-i)^i)^m * B * (K.superFactorial^3 * 4^A) ∧
      0 < m ∧ 2*A = K*(K+1) := by
    rcases hi with rfl | rfl | rfl <;> decide +kernel
  obtain ⟨hD, hU, hm, hA⟩ := hok
  have hL : U * L^m < n^D := by
    have hL0 : 0 < L := prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.pos _
    have hc : 7^5 * L ≤ n^P.card := capped_product hn (by omega : 28 ≤ i) hs hb
    calc
      _ = (16000 * L)^m := (mul_pow _ _ _).symm
      _ < (7^5 * L)^m := Nat.pow_lt_pow_left
        (Nat.mul_lt_mul_of_pos_right (by decide : 16000 < 7^5) hL0) hm.ne'
      _ ≤ (n^P.card)^m := Nat.pow_le_pow_left hc _
      _ ≤ n^D := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by unfold D; omega)
  by_contra hbad
  have hf : ∀ q, f q ≤ m := by
    intro q
    unfold f
    split
    · exact le_rfl
    · exact min_le_left _ _
  have hg (p : ℕ) (_ : p.Prime) (_ : p < i) :
      g p ≤ ∑ d ∈ Ico 1 (Nat.log p (T p)+1), f (p^d) := by
    unfold g
    rw [← List.sum_toFinset (fun d => f (p^d)) (List.nodup_range' 1 (by decide)),
      List.toFinset_range'_1]
    have hl : Nat.log p (i-1) ≤ Nat.log p (T p) := Nat.log_mono_right (by have := ht' p; omega)
    apply sum_le_sum_of_subset
    intro d hd
    simp only [mem_Ico] at hd ⊢
    omega
  have hg' := clipped_factorial_gain hij (by omega : 2*j ≤ n) (by unfold K; omega : K < i)
    (by unfold m K; omega : m + i ≤ 3*K+1) hA T ht stop f g hf
    (by intro q _ h; unfold f; rw [ite_eq_right h]; exact min_le_right _ _) hg hbad
  exact small_size (by omega : 8192 ≤ n) (by omega : 1 ≤ i) (by omega)
    (by omega : 3*A ≤ i*m) hU hL hg'

end Erdos699.PowerSieve

namespace Erdos699

/-- Three complete columns whose weighted exponents are exactly critical. -/
theorem critical_columns {n i j : ℕ} (hi : i = 28 ∨ i = 31 ∨ i = 34)
    (hij : i < j) (hj : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  rcases lt_or_ge n 8192 with hn | hn
  · exact PowerSieve.early (by omega) (by omega) hij hj hn
  · exact PowerSieve.late hi hn hij hj

end Erdos699
