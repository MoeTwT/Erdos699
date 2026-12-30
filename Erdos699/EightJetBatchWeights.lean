module

public import Erdos699.EightJetBatchDigits
import Mathlib.Algebra.MvPolynomial.Coeff

/-! # Hasse derivatives of powers, encoded by a single binary exponentiation -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Batch
open Finset MvPolynomial Peaks.Eight.Quint Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 2500000

/-- The j-th coefficient of (X + a)^i, reduced modulo p.
    The digit width uses the sum of all nonnegative coefficients. -/
def power (p a j i : ℕ) : ℕ :=
  let h := (a+1).log2 * i + i + 1
  ((((2^h+a)^i) >>> (h*j)) &&& (2^h-1)) % p

theorem power_spec (p a j i : ℕ) :
    power p a j i = (a^(i-j) * i.choose j) % p := by
  let h := (a+1).log2 * i + i + 1
  have L : (1+a)^i < 2^h := by
    have ha : 1+a < 2^((a+1).log2+1) := by rw [add_comm]; exact Nat.lt_log2_self
    have hm := Nat.pow_le_pow_left ha.le i
    rw [← pow_mul, add_mul,one_mul] at hm
    exact hm.trans_lt (pow_lt_pow_right₀ (by decide : (1:ℕ) < 2) (Nat.lt_succ_self _))
  let c := fun v : ℕ => a^(i-v) * i.choose v
  have hc : ∑ v ∈ range (i+1), c v < 2^h := by
    simpa only [add_pow, one_pow, one_mul,c,Nat.cast_id] using L
  have H : (2^h+a)^i = ∑ v ∈ range (i+1), c v * (2^h)^v := by
    rw [add_pow]
    refine sum_congr rfl fun v _ => ?_
    dsimp [c]
    ring
  change (((((2^h+a)^i) >>> (h*j)) &&& (2^h-1))) % p = _
  rw [H,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul,
    read_sum _ c (fun v => v) j _ hc]
  by_cases hj : j ≤ i
  · rw [sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))]
    · simp [c]
    intro v _ hv
    exact ite_eq_right hv
  rw [sum_eq_zero (fun v hv => ite_eq_right (show v ≠ j from by have := mem_range.mp hv; omega)),
    Nat.choose_eq_zero_of_lt (by omega),mul_zero]

theorem power_cast (p a j i : ℕ) :
    (power p a j i : ZMod p) = (a : ZMod p)^(i-j) * i.choose j := by
  rw [power_spec,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow]

theorem power_lt (p a j i : ℕ) (hp : 0 < p) : power p a j i < p :=
  Nat.mod_lt _ hp

variable (p : ℕ) [Fact p.Prime]

private theorem expand (x : Fin 2) (a i : ℕ) :
    (X x + C (a : ZMod p))^i =
      ∑ u ∈ range (i+1), C (power p a u i : ZMod p) * X x ^ u := by
  rw [add_pow]
  refine sum_congr rfl fun u _ => ?_
  rw [power_cast,map_mul,map_pow,map_natCast,map_natCast]
  ring

private theorem single (e : Exponent) (x y : ℕ) (v : ZMod p) :
    (C v * X 0 ^ x * X 1 ^ y : Plane (ZMod p)).coeff e =
      if x = e 0 then if y = e 1 then v else 0 else 0 := by
  rw [show (C v * X 0 ^ x * X 1 ^ y : Plane (ZMod p)) =
        monomial (expPair x y) v by rw [monomial_fin_two, expPair_zero, expPair_one],
      coeff_monomial]
  have he : expPair x y = e ↔ x = e 0 ∧ y = e 1 := by
    constructor
    · rintro rfl
      simp [expPair_zero,expPair_one]
    rintro ⟨rfl,rfl⟩
    ext u
    rcases show u = 0 ∨ u = 1 by omega with rfl|rfl <;> simp [expPair_zero,expPair_one]
  simp only [show e = expPair x y ↔ x = e 0 ∧ y = e 1 from eq_comm.trans he]
  split_ifs <;> first | rfl | tauto

private theorem power_sum (a i j : ℕ) :
    (∑ k ∈ range (i+1), if k = j then (power p a k i : ZMod p) else 0) =
      (power p a j i : ZMod p) := by
  by_cases h : j ≤ i
  · simp [Finset.sum_ite_eq',h]
  have hz : j ∉ range (i+1) := by simp; omega
  simp [Finset.sum_ite_eq',hz,power_cast,Nat.choose_eq_zero_of_lt (show i < j by omega)]

theorem translated_power (a b i j : ℕ) (e : Exponent) :
    (translate ![(a:ZMod p),(b:ZMod p)] (X 0 ^ i * X 1 ^ j)).coeff e =
      (power p a (e 0) i : ZMod p) * (power p b (e 1) j : ZMod p) := by
  have hx (q : Fin 2) : translate ![(a:ZMod p),(b:ZMod p)] (X q) =
      X q + C (![(a:ZMod p),(b:ZMod p)] q) := aeval_X _ _
  rw [map_mul,map_pow,map_pow,hx,hx]
  change ((X (0:Fin 2) + C (a : ZMod p))^i * (X (1:Fin 2) + C (b : ZMod p))^j).coeff e = _
  rw [expand,expand,sum_mul,coeff_sum,← power_sum p a i (e 0),← power_sum p b j (e 1),
    sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum,coeff_sum,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have he (s t : ZMod p) :
      C s * X 0 ^ u * (C t * X 1 ^ v) = (C (s*t) * X 0 ^ u * X 1 ^ v : Plane (ZMod p)) := by
    rw [map_mul]
    ring
  rw [he,single]
  split_ifs <;> simp

theorem translated_table (a b : ℕ) (m : Table) (e : Exponent) :
    (translate ![(a:ZMod p),(b:ZMod p)] (polyTable p m)).coeff e =
    ∑ i ∈ range m.length, (∑ j ∈ range (m.getD i []).length,
      (((m.getD i []).getD j 0 : ℕ) : ZMod p) * power p b (e 1) j) * power p a (e 0) i := by
  rw [polyTable,map_sum,coeff_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum,coeff_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc,map_mul]
  have hc (v : ZMod p) : translate ![(a:ZMod p),(b:ZMod p)] (C v) = C v := aeval_C _ _
  rw [hc,coeff_C_mul,translated_power]
  ring

end Erdos699.JetCover.LineReduction.Batch
