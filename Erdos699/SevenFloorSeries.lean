module

public import Erdos699.SevenFloorSweep
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.ModEq

/-!
# Packed sums of rational floor sequences

For base Q, the coefficient of Q^i is the value at i. Congruences modulo
Q^n suffice for the first n coefficients. The jump sequence of floor(a i / b)
is a union of a arithmetic progressions, each of period b.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic.Series
open Finset

def encode (Q n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * Q^i

def geom (Q n : ℕ) := (Q^n-1)/(Q-1)

theorem geom_eq {Q : ℕ} (hQ : 1 < Q) (n : ℕ) :
    geom Q n = ∑ i ∈ range n, Q^i := (Nat.geomSum_eq hQ _).symm

theorem enc_const {Q : ℕ} (hQ : 1 < Q) (n c : ℕ) :
    c * geom Q n = encode Q n (fun _ => c) := by
  rw [geom_eq hQ, Finset.mul_sum]
  rfl

theorem enc_add {Q n : ℕ} (f g : ℕ → ℕ) :
    encode Q n f + encode Q n g = encode Q n (fun i => f i + g i) := by
  simp only [encode, add_mul, sum_add_distrib]

theorem enc_mul {Q n : ℕ} (c : ℕ) (f : ℕ → ℕ) :
    c * encode Q n f = encode Q n (fun i => c * f i) := by
  simp only [encode, Finset.mul_sum, mul_assoc]

theorem enc_congr {Q n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    encode Q n f = encode Q n g :=
  Finset.sum_congr rfl fun i hi => congrArg (· * Q^i) (h i (mem_range.mp hi))

def pulse (Q n t : ℕ) := if t < n then Q^t else 0

theorem pulse_eq (Q n t : ℕ) :
    pulse Q n t ≡ Q^t [MOD Q^n] := by
  unfold pulse
  split
  · exact .rfl
  next h => exact (pow_dvd_pow Q (le_of_not_gt h)).zero_modEq_nat

theorem delay {Q : ℕ} (hQ : 1 < Q) (n t : ℕ) :
    Q^t * geom Q n ≡ encode Q n (fun i => if t ≤ i then 1 else 0) [MOD Q^n] := by
  rw [geom_eq hQ, Finset.mul_sum]
  simp only [← pow_add]
  by_cases ht : n ≤ t
  · have hz : encode Q n (fun i => if t ≤ i then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [not_le.mpr ((mem_range.mp hi).trans_le ht)]
    rw [hz, Nat.modEq_zero_iff_dvd]
    exact Finset.dvd_sum fun i _ => pow_dvd_pow Q (by omega)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge ht)
  rw [encode, sum_range_add (fun i => (if t ≤ i then 1 else 0) * Q^i)]
  have hz : (∑ i ∈ range t, (if t ≤ i then 1 else 0) * Q^i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [not_le.mpr (mem_range.mp hi)]
  rw [hz, zero_add]
  simp only [Nat.le_add_right, ite_true, one_mul]
  rw [Nat.add_comm t m, sum_range_add]
  exact Nat.add_modEq_left_iff.mpr <|
    Finset.dvd_sum fun i _ => pow_dvd_pow Q (by omega)

def cut (a b c j : ℕ) := ((j+1)*b - c + (a-1))/a

private theorem cut_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c i j : ℕ) :
    cut a b c j ≤ i ↔ j < (a*i+c)/b := by
  have ht : j < (a*i+c)/b ↔ (j+1)*b ≤ a*i+c := Nat.le_div_iff_mul_le hb
  rw [ht, cut, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul ha, Nat.succ_mul i, Nat.mul_comm i]
  omega

private theorem split_floor {Q n a b c M : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hM : ∀ i < n, (a*i+c)/b ≤ M) :
    encode Q n (fun i => (a*i+c)/b) =
      ∑ j ∈ range M, encode Q n (fun i => if cut a b c j ≤ i then 1 else 0) := by
  unfold encode
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_mul]
  refine congrArg (· * Q^i) ?_
  simp only [cut_le ha hb]
  have he : (range M).filter (fun j => j < (a*i+c)/b) = range ((a*i+c)/b) := by
    ext j
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp (fun hj => hj.trans_le (hM i (mem_range.mp hi)))
  rw [← sum_filter, he]
  simp

def initial (Q n a b c : ℕ) : ℕ :=
  ((List.range (min a ((a*n+c)/b))).map fun j => pulse Q n (cut a b c j)).sum

private theorem initial_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (Q n c : ℕ) :
    initial Q n a b c ≡ ∑ j ∈ range a, Q^(cut a b c j) [MOD Q^n] := by
  rw [initial, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  have he : (∑ j ∈ range (min a ((a*n+c)/b)), pulse Q n (cut a b c j)) =
      ∑ j ∈ range a, pulse Q n (cut a b c j) := by
    apply Finset.sum_subset (Finset.range_mono (min_le_left _ _))
    intro j hj hn
    simp only [mem_range, lt_min_iff] at hn
    have hc : ¬cut a b c j ≤ n := by
      rw [cut_le ha hb]
      exact fun h => hn ⟨mem_range.mp hj, h⟩
    exact ite_eq_right (not_lt.mpr (le_of_not_ge hc))
  rw [he]
  exact Nat.ModEq.sum fun j _ => pulse_eq _ _ _

private theorem cut_period {a b c : ℕ} (ha : 0 < a) (hc : c < b) (k j : ℕ) :
    cut a b c (k*a+j) = b*k + cut a b c j := by
  have hl : c ≤ (j+1)*b := hc.le.trans (Nat.le_mul_of_pos_left b (Nat.succ_pos j))
  unfold cut
  rw [show (k*a+j+1)*b = a*(b*k) + (j+1)*b by ring, Nat.add_sub_assoc hl,
    Nat.add_assoc, Nat.mul_add_div ha]

private theorem periods {Q a b c : ℕ} (hQ : 1 < Q) (ha : 0 < a) (hc : c < b) (k : ℕ) :
    geom (Q^b) k * (∑ j ∈ range a, Q^(cut a b c j)) =
      ∑ j ∈ range (k*a), Q^(cut a b c j) := by
  rw [geom_eq (Nat.one_lt_pow (Nat.zero_lt_of_lt hc).ne' hQ)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.succ_mul, sum_range_add, add_mul, ih, Finset.mul_sum]
    simp only [cut_period ha hc, pow_add, pow_mul]

def jumpsRaw (Q n a b c : ℕ) : ℕ :=
  let s := initial Q n a b c
  if n < b then s else (geom (Q^b) (n/b+1) * s) % Q^n

private theorem jumpsRaw_eq {Q a b c : ℕ} (hQ : 1 < Q) (ha : 0 < a) (hc : c < b) (n : ℕ) :
    jumpsRaw Q n a b c * geom Q n ≡ encode Q n (fun i => (a*i+c)/b) [MOD Q^n] := by
  have hb : 0 < b := Nat.zero_lt_of_lt hc
  let k := n/b+1
  have hm (i : ℕ) (hi : i < n) : (a*i+c)/b ≤ k*a := by
    have hnb : n < k*b := by
      rw [mul_comm]
      exact Nat.lt_mul_div_succ _ hb
    have hle := Nat.mul_lt_mul_of_pos_left (hi.trans hnb) ha
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hb, Nat.succ_mul, mul_comm k, mul_assoc]
    exact Nat.add_lt_add hle hc
  have he : jumpsRaw Q n a b c ≡ ∑ j ∈ range (k*a), Q^(cut a b c j) [MOD Q^n] := by
    rw [← periods hQ ha hc, jumpsRaw]
    split
    next hl =>
      rw [show k = 1 by simp [k, Nat.div_eq_of_lt hl],
        geom_eq (Nat.one_lt_pow hb.ne' hQ)]
      simpa only [sum_range_one, pow_zero, one_mul] using initial_eq ha hb Q n c
    next =>
      exact (Nat.mod_modEq _ _).trans ((initial_eq ha hb Q n c).mul_left _)
  rw [split_floor ha hb hm]
  apply (he.mul_right _).trans
  rw [Finset.sum_mul]
  exact Nat.ModEq.sum fun j _ => delay hQ n _

def jumpsFrom (Q n s a b : ℕ) : ℕ :=
  let g := Nat.gcd a b
  let A := a/g
  let B := b/g
  if A = 0 ∨ B = 0 then 0 else A*s/B + jumpsRaw Q n A B (A*s%B)

theorem jumpsFrom_eq {Q : ℕ} (hQ : 1 < Q) (n s a b : ℕ) :
    jumpsFrom Q n s a b * geom Q n ≡ encode Q n (fun i => a*(s+i)/b) [MOD Q^n] := by
  let g := a.gcd b
  let A := a/g
  let B := b/g
  have he (i : ℕ) : a*(s+i)/b = A*(s+i)/B := by
    by_cases ha : a = 0
    · simp [A, ha]
    have hg := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
    symm
    rw [← Nat.mul_div_mul_left (A*(s+i)) B hg, ← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  simp only [he]
  change (if A = 0 ∨ B = 0 then 0 else A*s/B + jumpsRaw Q n A B (A*s%B)) * _ ≡ _ [MOD _]
  split
  next h => rcases h with h | h <;> simp [h, encode, Nat.ModEq]
  next h =>
    have ha : 0 < A := Nat.pos_of_ne_zero (fun he => h (Or.inl he))
    have hb : 0 < B := Nat.pos_of_ne_zero (fun he => h (Or.inr he))
    rw [add_mul, enc_const hQ]
    apply ((jumpsRaw_eq hQ ha (Nat.mod_lt (A*s) hb) n).add_left _).trans
    rw [enc_add]
    unfold Nat.ModEq
    apply congrArg (· % Q^n)
    apply enc_congr
    intro i _
    rw [mul_add A, show A*s + A*i = B*(A*s/B) + (A*i+A*s%B) by
      have := Nat.mod_add_div (A*s) B
      omega, Nat.mul_add_div hb]

def jumps (Q n a b : ℕ) := jumpsFrom Q n 0 a b

theorem jumps_eq {Q : ℕ} (hQ : 1 < Q) (n a b : ℕ) :
    jumps Q n a b * geom Q n ≡ encode Q n (fun i => a*i/b) [MOD Q^n] := by
  simpa only [jumps, zero_add] using jumpsFrom_eq hQ n 0 a b

end Erdos699.Seven.Analytic.Series
