module

public import Erdos699.EightJetBatchGrouped

/-! # Checked decoding of compact coefficient rows -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Batch
open Finset MvPolynomial Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 2600000

def part (A j : ℕ) : ℕ := (A >>> (32*j)) &&& (2^32-1)

def unpack (k A : ℕ) : List ℕ := (List.range k).map (part A)

def decode (d : ℕ) (M : List ℕ) : Table :=
  (List.range M.length).map fun i => unpack (d+1-i) (M.getD i 0)

def validRows (p n d : ℕ) (M : List ℕ) : Bool :=
  decide (n*n*(p*p) < 2^32 ∧ M.length ≤ n) &&
  (List.range M.length).all fun i =>
    let l := d+1-i
    let A := M.getD i 0
    decide (i ≤ d+1 ∧ l ≤ n ∧ A < 2^(32*l)) &&
    (List.range l).all fun j => decide (part A j < p)

private theorem get_range {α : Type} (f : ℕ → α) (k : ℕ) (d : α) (i : ℕ) (h : i < k) :
    ((List.range k).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using h),List.getElem_map,List.getElem_range]

theorem unpack_block (k A : ℕ) : block (unpack k A) = A % (2^32)^k := by
  have he : block (unpack k A) = ∑ i ∈ range k, part A i * (2^32)^i := by
    rw [block_spec]
    simp only [unpack,List.length_map,List.length_range]
    exact sum_congr rfl fun i hi => congrArg (· * (2^32)^i) (get_range _ _ _ _ (mem_range.mp hi))
  rw [he]
  clear he
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [sum_range_succ,ih,pow_succ,part,Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow,pow_mul,← Nat.mod_mul_right_div_self]
    have hk := Nat.mod_add_div' (A % ((2^32)^k * 2^32)) ((2^32)^k)
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)] at hk
    exact hk

theorem validRows_sound {p n d : ℕ} {M : List ℕ} (h : validRows p n d M = true) :
    (fits d (decode d M) && admissible p n (decode d M)) = true ∧
      (decode d M).map block = M := by
  simp only [validRows,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  have hl : (decode d M).length = M.length := by simp [decode]
  have hb (i : ℕ) (hi : i < M.length) :
      (decode d M).getD i [] = unpack (d+1-i) (M.getD i 0) := get_range _ _ _ _ hi
  constructor
  · simp only [fits,admissible,hl,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq]
    refine ⟨?_,h.1,?_⟩
    · intro i hi
      rw [hb i hi]
      simp only [unpack,List.length_map,List.length_range]
      have := (h.2 i hi).1.1
      omega
    intro row hrow
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hrow
    have hh := h.2 i (List.mem_range.mp hi)
    refine ⟨by simpa [unpack] using hh.1.2.1,?_⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact hh.2 j (List.mem_range.mp hj)
  apply List.ext_getElem
  · simp [hl]
  intro i h₁ h₂
  rw [List.getElem_map, ← List.getD_eq_getElem _ [] (by simpa [hl] using h₂),hb _ h₂,
    unpack_block, ← pow_mul, Nat.mod_eq_of_lt (h.2 i h₂).1.2.2,
    List.getD_eq_getElem _ _ h₂]

def encoded (p n r d i : ℕ) (W : Lookup) (S : Sites) (M : List ℕ) : Bool :=
  validRows p n d M &&
  (decide (n*p < 2^32 ∧ d+1 < n ∧ i ≤ d+1) &&
  ((S.all fun z => decide (z.1 < 8 ∧ z.2.1 < 8 ∧ z.2.2 ≤ r)) &&
  (List.range 8).all fun b =>
    let col := S.filter fun z => z.2.1 == b
    (List.range r).all fun v =>
      let B := W b v
      let t := stage p n M B
      col.all fun z =>
        (List.range (z.2.2-v)).all fun u =>
          let A := W z.1 u
          dot p n t A == entry n (d+1-i) A * entry n i B % p))

theorem encoded_witness {p n r d i : ℕ} [Fact p.Prime] {S : Sites} {W : Lookup}
    (hv : validate p n r W = true) (M : List ℕ)
    (h : encoded p n r d i W S M = true) :
    X 0 ^ (d+1-i) * X 1 ^ i ∈
      represented (fun j z => (coords S j z : ZMod p)) (orders S) d := by
  obtain ⟨hs,hh⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hd,hm⟩ := validRows_sound hs
  apply grouped_witness hv (decode d M)
  unfold grouped
  rw [hm]
  exact Bool.and_eq_true_iff.mpr ⟨hd,hh⟩

end Erdos699.JetCover.LineReduction.Batch
