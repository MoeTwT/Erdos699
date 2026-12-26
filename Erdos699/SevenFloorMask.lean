module

public import Erdos699.SevenFloorSeries

/-!
# Parallel comparison of nonnegative integer sequences

The highest bit of each digit of (H + right - left), in base Q = 2H,
is set precisely when left ≤ right, provided both digits are less than H.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic.Series
open Finset

private theorem enc_succ (Q n : ℕ) (f : ℕ → ℕ) :
    encode Q (n+1) f = Q * encode Q n (fun i => f (i+1)) + f 0 := by
  rw [encode, sum_range_succ', encode, Finset.mul_sum]
  simp only [pow_zero, mul_one, pow_succ']
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_left_comm _ _ _

private theorem bit_at {w n : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j < 2^(w+1))
    {i : ℕ} (hi : i < n) :
    (encode (2^(w+1)) n f).testBit ((w+1)*i+w) = (f i).testBit w := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [enc_succ, Nat.testBit_two_pow_mul_add _ (hf 0 (by omega))]
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.mul_succ, ite_eq_right (by omega), show (w+1)*i+(w+1)+w-(w+1) = (w+1)*i+w by omega]
      exact ih (fun j hj => hf (j+1) (by omega)) (by omega)

theorem bit_mod {w n U : ℕ} {f : ℕ → ℕ}
    (he : U ≡ encode (2^(w+1)) n f [MOD (2^(w+1))^n])
    (hf : ∀ j < n, f j < 2^(w+1)) {i : ℕ} (hi : i < n) :
    U.testBit ((w+1)*i+w) = (f i).testBit w := by
  have hl : (w+1)*i+w < (w+1)*n := by
    have h := Nat.mul_le_mul_left (w+1) hi
    rw [Nat.mul_succ] at h
    omega
  rw [← bit_at hf hi]
  unfold Nat.ModEq at he
  rw [← pow_mul] at he
  have hh := congrArg (fun x : ℕ => x.testBit ((w+1)*i+w)) he
  simpa only [Nat.testBit_mod_two_pow, decide_eq_true hl, Bool.true_and] using hh

def cmp (Q n H L R : ℕ) := Q^n + (H * geom Q n + R) - (L % Q^n)

theorem cmp_bit {w n L R : ℕ} {f g : ℕ → ℕ}
    (hL : L ≡ encode (2^(w+1)) n f [MOD (2^(w+1))^n])
    (hR : R ≡ encode (2^(w+1)) n g [MOD (2^(w+1))^n])
    (hf : ∀ j < n, f j < 2^w) (hg : ∀ j < n, g j < 2^w)
    {i : ℕ} (hi : i < n) :
    (cmp (2^(w+1)) n (2^w) L R).testBit ((w+1)*i+w) = true ↔ f i ≤ g i := by
  let Q := 2^(w+1)
  have hQ : 1 < Q := Nat.one_lt_two_pow (by omega)
  let z := fun i => 2^w + g i - f i
  have hz (j : ℕ) (hj : j < n) : z j < Q := by
    have h := hg j hj
    unfold z Q
    rw [pow_succ]
    omega
  have he : cmp Q n (2^w) L R ≡ encode Q n z [MOD Q^n] := by
    apply Nat.ModEq.add_right_cancel ((Nat.mod_modEq _ _).trans hL)
    have hp := Nat.mod_lt L (show 0 < Q^n by positivity)
    rw [cmp, Nat.sub_add_cancel (by omega), Nat.modulus_add_modEq_iff,
      enc_add, enc_const hQ]
    apply (hR.add_left _).trans
    rw [enc_add]
    unfold Nat.ModEq
    apply congrArg (· % Q^n)
    apply enc_congr
    intro j hj
    exact (Nat.sub_add_cancel (show f j ≤ 2^w+g j from (hf j hj).le.trans (Nat.le_add_right _ _))).symm
  rw [bit_mod he hz hi]
  by_cases h : f i ≤ g i
  · exact iff_of_true (Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
      (by unfold z; omega) (hz i hi)) h
  · rw [Nat.testBit_lt_two_pow (show z i < 2^w by unfold z; have := hf i hi; omega)]
    simp [h]

def masks (w n L R d X Y : ℕ) : Bool :=
  let Q := 2^(w+1)
  let H := 2^w
  let m := H * geom Q n
  let a := cmp Q n H L (R + d * geom Q n)
  let b := cmp Q n H L R
  let c := cmp Q n H X Y
  (m &&& a &&& (b ||| c)) == m

theorem masks_le {w n L R d X Y : ℕ} {l r x y : ℕ → ℕ}
    (hL : L ≡ encode (2^(w+1)) n l [MOD (2^(w+1))^n])
    (hR : R ≡ encode (2^(w+1)) n r [MOD (2^(w+1))^n])
    (hX : X ≡ encode (2^(w+1)) n x [MOD (2^(w+1))^n])
    (hY : Y ≡ encode (2^(w+1)) n y [MOD (2^(w+1))^n])
    (hl : ∀ i < n, l i < 2^w) (hr : ∀ i < n, r i + d < 2^w)
    (hx : ∀ i < n, x i < 2^w) (hy : ∀ i < n, y i < 2^w)
    (hm : masks w n L R d X Y = true) {i : ℕ} (hi : i < n) :
    l i ≤ r i + if x i ≤ y i then d else 0 := by
  let Q := 2^(w+1)
  have hQ : 1 < Q := Nat.one_lt_two_pow (by omega)
  have hbit : (2^w * geom Q n).testBit ((w+1)*i+w) = true := by
    rw [enc_const hQ, bit_at (fun j _ => Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self w)) hi]
    exact Nat.testBit_two_pow_self
  have hRd : R + d * geom Q n ≡ encode Q n (fun i => r i + d) [MOD Q^n] := by
    rw [enc_const hQ, ← enc_add]
    exact hR.add_right _
  simp only [masks, beq_iff_eq] at hm
  have h := congrArg (fun t : ℕ => t.testBit ((w+1)*i+w)) hm
  simp only [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true,
    Bool.or_eq_true, show (2^w * geom (2^(w+1)) n).testBit ((w+1)*i+w) = true from hbit,
    true_and] at h
  have ha := (cmp_bit hL hRd hl hr hi).mp h.1
  rcases h.2 with hb | hc
  · exact ((cmp_bit hL hR hl (fun j hj => (Nat.le_add_right _ d).trans_lt (hr j hj)) hi).mp hb).trans
      (Nat.le_add_right _ _)
  · rw [ite_eq_left ((cmp_bit hX hY hx hy hi).mp hc)]
    exact ha

end Erdos699.Seven.Analytic.Series
