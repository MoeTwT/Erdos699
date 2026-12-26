module

public import Erdos699.EightTriple
public import Erdos699.EightPoly80

/-!
# Loss at a small prime

Write e for its largest valuation and t for a position attaining it.
A residue of j at most t modulo p^a lets us keep a of the e levels for
free. The other primes can supply only the three-prime bound.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Finset

set_option exponentiation.threshold 200000000
set_option maxHeartbeats 2000000

def threshold : ℕ → ℕ
  | 2 => 98580
  | 3 => 152580
  | 5 => 45580
  | 7 => 148580
  | _ => 0

def others (n b : ℕ) := ∏ p ∈ (indices 8).filter (· ≠ b), top n 8 p

theorem four_cases {p : ℕ} (hp : p ∈ indices 8) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  rwa [show indices 8 = {2,3,5,7} by decide +kernel, mem_insert, mem_insert,
    mem_insert, mem_singleton] at hp

theorem rest {n b : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n)
    (hp : b ∈ indices 8) :
    (others n b)^1000000 ≤ n^(2470583-threshold b) := by
  have hh := triples_sharp hn hn14
  clear hn
  let L := Nine.low 8 1000000 n
  have hlt (p : ℕ) : top n 8 p ^ 1000000 ≤ n^(L p + 1) :=
    (Nat.le_pow_clog (by omega : 1 < n) _).trans
      (Nat.pow_le_pow_right (by omega : 0 < n)
        (show Nine.levelAt 8 1000000 n p ≤ L p+1 by unfold L Nine.low; omega))
  have ht : (∑ p ∈ (indices 8).filter (· ≠ b), (L p + 1)) ≤ 2470583-threshold b := by
    obtain ⟨h235,h237,h257,h357⟩ := hh
    rcases four_cases hp with rfl|rfl|rfl|rfl
    · rw [show (indices 8).filter (· ≠ 2) = {3,5,7} by decide +kernel]
      simp [threshold, L]
      omega
    · rw [show (indices 8).filter (· ≠ 3) = {2,5,7} by decide +kernel]
      simp [threshold, L]
      omega
    · rw [show (indices 8).filter (· ≠ 5) = {2,3,7} by decide +kernel]
      simp [threshold, L]
      omega
    · rw [show (indices 8).filter (· ≠ 7) = {2,3,5} by decide +kernel]
      simp [threshold, L]
      omega
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < n) ht)
  rw [others, ← prod_pow, ← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun p _ => hlt p)

private theorem scalingCore {n b Q x : ℕ} (hn : x^100000000 ≤ n) (hn14 : 14 ≤ n)
    (hr : (others n b)^1000000 ≤ n^(2470583-threshold b))
    (hp : b ∈ indices 8) (hl : n^168 ≤ x^4800 * (Q * others n b)^68) :
    n^threshold b < Q^1000000 := by
  by_contra! hh
  have ht : threshold b ≤ 2470583 := by rcases four_cases hp with rfl|rfl|rfl|rfl <;> decide
  have hx : (Q * others n b)^1000000 ≤ n^2470583 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul hh hr).trans_eq (by rw [← pow_add, Nat.add_sub_of_le ht])
  have hc : (x^4800)^1000000 ≤ n^48 := by
    rw [show (x^4800)^1000000 = (x^100000000)^48 from
      (show ∀ x : ℕ, (x^4800)^1000000 = (x^100000000)^48 by
        intro x; rw [← pow_mul, ← pow_mul]) x]
    exact Nat.pow_le_pow_left hn _
  clear hn
  have hf := Nat.pow_le_pow_left hl 1000000
  rw [mul_pow, ← pow_mul (Q * others n b), Nat.mul_comm 68 1000000,
    pow_mul (Q * others n b), ← pow_mul n] at hf
  have he := hf.trans (Nat.mul_le_mul hc (Nat.pow_le_pow_left hx 68))
  rw [← pow_mul n, ← pow_add] at he
  exact (Nat.pow_lt_pow_right (lt_of_lt_of_le (by decide : 1 < 14) hn14) (by decide : 48+2470583*68 < 168*1000000)).not_ge he

theorem scaling {n b Q : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n)
    (hp : b ∈ indices 8) (hl : n^168 ≤ 2^4800 * (Q * others n b)^68) :
    n^threshold b < Q^1000000 :=
  scalingCore hn hn14 (rest hn hn14 hp) hp hl

theorem loss {n j b a : ℕ} (hn : 2^100000000 ≤ n)
    (hij : 8 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : b ∈ indices 8) (ha : a ≤ depth n 8 b) (hres : j % b^a ≤ pos b) :
    n^threshold b < (b^(depth n 8 b-a))^1000000 := by
  have hi : 14 ≤ n := by clear hn; omega
  apply scaling hn hi hp
  clear hn
  obtain ⟨F,hF,hb,hv⟩ := P80.witness hij hj
  have hpr : b.Prime := (mem_filter.mp hp).2
  let Q := b^(depth n 8 b-a)
  have hQ : 0 < Q := pow_pos hpr.pos _
  have hv' : Covers j (n-j) (Q^68 * F) P80.m := fun s t q hst hs ht' =>
    dvd_mul_of_dvd_right (hv s t q hst hs ht') _
  have hpos : 0 < Q^68 * F := Nat.mul_pos (pow_pos hQ _) hF
  have hm (p : ℕ) : P80.m (pos p) ≤ 68 := by
    have h : ∀ t : Fin 8, P80.m t ≤ 68 := by decide +kernel
    exact h ⟨pos p,ht p⟩
  have hal : P80.m (pos b) * depth n 8 b ≤ (Q^68 * F).factorization b := by
    apply (hpr.pow_dvd_iff_le_factorization hpos.ne').mp
    let s := j % b^a
    have hst : s + (pos b-s) = pos b := Nat.add_sub_of_le hres
    have hx : s ≡ j [MOD b^a] := Nat.mod_modEq j _
    have hy : pos b-s ≡ n-j [MOD b^a] := by
      apply Nat.ModEq.add_left_cancel hx
      rw [hst, Nat.add_sub_of_le (by omega : j ≤ n)]
      exact (Nat.modEq_iff_dvd' (by have := ht b; omega : pos b ≤ n)).mpr
        ((pow_dvd_pow b ha).trans (hd b))
    have he : (b^a)^P80.m (pos b) ∣ F := by
      simpa only [hst] using hv s (pos b-s) (b^a) (hst.trans_lt (ht b)) hx hy
    have hbq : b^depth n 8 b = Q * b^a := by
      unfold Q
      rw [← pow_add, Nat.sub_add_cancel ha]
    rw [Nat.mul_comm, pow_mul, hbq, mul_pow]
    exact mul_dvd_mul (pow_dvd_pow Q (hm b)) he
  have hb' : Q^68 * F ≤ (Q^68 * 2^320) * n^276 := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ hb
  have hh := weighted (pos := pos) (m := P80.m) (b := b) hij hj ht hd hbad hal
    (by decide +kernel : ∑ s ∈ range 8, P80.m s = 444) (by decide : 168+276=444) hpos hb' hv'
  have hs : (∏ p ∈ (indices 8).filter (· ≠ b), top n 8 p ^ P80.m (pos p)) ≤ (others n b)^68 := by
    rw [others, ← prod_pow]
    apply prod_le_prod
    intro p h
    exact Nat.pow_le_pow_right (pow_pos (mem_filter.mp (mem_filter.mp h).1).2.pos _) (hm p)
  calc
    _ ≤ 840^444 * (Q^68 * 2^320) * (others n b)^68 :=
      hh.trans (Nat.mul_le_mul_left _ hs)
    _ = (840^444 * 2^320) * (Q * others n b)^68 := by
      rw [mul_pow]
      exact (show ∀ a b c d : ℕ, a*(b*c)*d = a*c*(b*d) by intros; ring) _ _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide +kernel)

end Erdos699.Peaks.Eight
