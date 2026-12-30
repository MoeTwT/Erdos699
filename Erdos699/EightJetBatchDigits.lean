module

public import Erdos699.EightJetData
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.ModEq

/-! # Dot products by reading a digit of a product of nonnegative integers -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Batch
open Finset
set_option Elab.async false
set_option maxHeartbeats 2500000

theorem read_sum {α : Type} (S : Finset α) (c u : α → ℕ) (k B : ℕ)
    (hc : ∑ w ∈ S, c w < B) :
    (∑ w ∈ S, c w * B ^ u w) / B ^ k % B =
      ∑ w ∈ S, if u w = k then c w else 0 := by
  classical
  have hB : 0 < B := (Nat.zero_le _).trans_lt hc
  let U := S.filter fun w => u w < k
  let V := S.filter fun w => ¬u w < k
  have hlo : ∑ w ∈ U, c w * B ^ u w < B ^ k := by
    by_cases h : k = 0
    · simp [U,h]
    calc
      _ ≤ ∑ w ∈ U, c w * B ^ (k - 1) := by
        refine sum_le_sum fun w hmem => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB ?_)
        have := (mem_filter.mp hmem).2
        omega
      _ = (∑ w ∈ U, c w) * B ^ (k - 1) := by rw [sum_mul]
      _ < B * B ^ (k - 1) := by
        apply Nat.mul_lt_mul_of_pos_right _ (pow_pos hB _)
        exact (sum_le_sum_of_subset (filter_subset _ _)).trans_lt hc
      _ = _ := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hhi : ∑ w ∈ V, c w * B ^ u w =
      B ^ k * ∑ w ∈ V, c w * B ^ (u w - k) := by
    rw [mul_sum]
    refine sum_congr rfl fun w hmem => ?_
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (le_of_not_gt (mem_filter.mp hmem).2)]
  have hmod : (∑ w ∈ V, c w * B ^ (u w - k)) % B =
      (∑ w ∈ V, if u w = k then c w else 0) % B := by
    change (∑ w ∈ V, c w * B ^ (u w - k)) ≡ (∑ w ∈ V, if u w = k then c w else 0) [MOD B]
    apply Nat.ModEq.sum
    intro w hw
    by_cases h : u w = k
    · simp [h,Nat.ModEq.refl]
    have hn := (mem_filter.mp hw).2
    have hd : B ∣ c w * B ^ (u w - k) :=
      dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    rw [ite_eq_right h]
    exact Nat.modEq_zero_iff_dvd.mpr hd
  have hs : ∑ w ∈ V, (if u w = k then c w else 0) =
      ∑ w ∈ S, if u w = k then c w else 0 := by
    refine sum_subset (filter_subset _ _) ?_
    intro w hw hn
    exact ite_eq_right (fun he => hn (mem_filter.mpr ⟨hw,by omega⟩))
  have hb : ∑ w ∈ S, (if u w = k then c w else 0) < B := by
    refine lt_of_le_of_lt (sum_le_sum ?_) hc
    intro w _
    split <;> omega
  rw [← sum_filter_add_sum_filter_not S (fun w => u w < k) (fun w => c w * B ^ u w)]
  change ((∑ w ∈ U, c w * B ^ u w) + (∑ w ∈ V, c w * B ^ u w)) / B ^ k % B = _
  rw [hhi, Nat.add_mul_div_left _ _ (pow_pos hB _), Nat.div_eq_of_lt hlo, zero_add,
    hmod, hs, Nat.mod_eq_of_lt hb]

def block (l : List ℕ) : ℕ := l.foldr (fun c z => (z <<< 32) + c) 0

def backward (n : ℕ) (w : ℕ → ℕ) : ℕ :=
  (List.range n).foldl (fun z i => (z <<< 32) + w i) 0

def dot (p n a b : ℕ) := (((a * b) >>> (32 * (n-1))) &&& (2^32-1)) % p

theorem block_spec (l : List ℕ) : block l =
    ∑ i ∈ range l.length, l.getD i 0 * (2^32)^i := by
  induction l with
  | nil => simp [block]
  | cons a l ih =>
    change (block l <<< 32) + a = _
    rw [ih, List.length_cons, sum_range_succ', Nat.shiftLeft_eq, sum_mul]
    simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, pow_zero, mul_one, pow_succ, ← mul_assoc]

theorem backward_spec (n : ℕ) (w : ℕ → ℕ) : backward n w =
    ∑ j ∈ range n, w j * (2^32)^(n-1-j) := by
  induction n with
  | zero => simp [backward]
  | succ n ih =>
    unfold backward at *
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,
      Nat.shiftLeft_eq,sum_mul,sum_range_succ]
    simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
    refine congrArg (· + w n) (sum_congr rfl fun j hj => ?_)
    rw [mul_assoc, ← pow_succ, show n-1-j+1 = n-j by have := mem_range.mp hj; omega]

theorem dot_spec (p n : ℕ) (l : List ℕ) (w : ℕ → ℕ)
    (hl : l.length ≤ n) (ha : ∀ i < l.length, l.getD i 0 < p)
    (hw : ∀ j < n, w j < p) (hb : n*n*(p*p) < 2^32) :
    dot p n (block l) (backward n w) =
      (∑ i ∈ range l.length, l.getD i 0 * w i) % p := by
  let S := range l.length ×ˢ range n
  let c := fun v : ℕ × ℕ => l.getD v.1 0 * w v.2
  let u := fun v : ℕ × ℕ => v.1 + (n-1-v.2)
  have ht : ∑ z ∈ S, c z < 2^32 := by
    calc
      _ ≤ ∑ _z ∈ S, p*p := by
        refine sum_le_sum fun z hz => ?_
        have ⟨hx,hy⟩ := mem_product.mp hz
        exact Nat.mul_le_mul (ha _ (mem_range.mp hx)).le (hw _ (mem_range.mp hy)).le
      _ = l.length*n*(p*p) := by simp [S]
      _ ≤ n*n*(p*p) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl)
      _ < _ := hb
  have hp : block l * backward n w = ∑ z ∈ S, c z * (2^32)^u z := by
    rw [block_spec,backward_spec,sum_mul,sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [c,u,pow_add]
    ring
  unfold dot
  rw [hp,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul,
    read_sum _ _ _ _ _ ht,sum_product]
  refine congrArg (· % p) (sum_congr rfl fun i hi => ?_)
  have hi' := mem_range.mp hi
  rw [sum_eq_single_of_mem i (mem_range.mpr (hi'.trans_le hl))]
  · simp only [c,u,ite_eq_left_iff]
    intro h
    omega
  intro j hj hne
  have := mem_range.mp hj
  exact ite_eq_right (by simp only [u]; omega)

end Erdos699.JetCover.LineReduction.Batch
