module

public import Erdos699.EightHighCounts

/-! # Rows with a fixed number of positive entries and a bounded excess -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine

set_option Elab.async false
set_option maxHeartbeats 2400000

def used (m : ℕ) := if m = 0 then 0 else 1

def words (q : ℕ) : ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, m, _ => if n = 0 ∧ m = 0 then [[]] else []
  | t+1, n, m, e =>
    if n ≤ t+1 ∧ base q m n ≤ e then
      (List.range (min m ((e+2*q+1)/2)+1)).flatMap fun x =>
        if used x ≤ n ∧ extra q x ≤ e then
          (words q t (n-used x) (m-x) (e-extra q x)).map (x :: ·)
        else []
    else []

theorem word_est (q : ℕ) (xs : List ℕ) :
    (xs.map used).sum ≤ xs.length ∧
    xs.sum ≤ (xs.map (extra q)).sum + q*(xs.map used).sum ∧
    2*xs.sum ≤ (xs.map (extra q)).sum + (2*q+1)*(xs.map used).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add]
    have hx : used x ≤ 1 ∧ x ≤ extra q x + q*used x ∧
        2*x ≤ extra q x + (2*q+1)*used x := by
      unfold used extra
      split <;> simp only [mul_zero,mul_one] <;> omega
    omega

theorem word_mem (q : ℕ) (xs : List ℕ) {e : ℕ} (h : (xs.map (extra q)).sum ≤ e) :
    xs ∈ words q xs.length (xs.map used).sum xs.sum e := by
  induction xs generalizing e with
  | nil => simp [words]
  | cons x xs ih =>
    have he := word_est q (x :: xs)
    have hb : base q (x :: xs).sum ((x :: xs).map used).sum ≤ e :=
      max_le (Nat.sub_le_iff_le_add.mpr (he.2.1.trans (Nat.add_le_add_right h _)))
        (Nat.sub_le_iff_le_add.mpr (he.2.2.trans (Nat.add_le_add_right h _)))
    rw [List.length_cons,words,ite_eq_left ⟨he.1,hb⟩]
    simp only [List.map_cons,List.sum_cons] at h ⊢
    refine List.mem_flatMap.mpr ⟨x,List.mem_range.mpr ?_,?_⟩
    · have : 2*x-(2*q+1) ≤ e := (Nat.le_add_right _ _).trans h
      omega
    rw [ite_eq_left ⟨Nat.le_add_right _ _,(Nat.le_add_right _ _).trans h⟩,
      Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    exact List.mem_map.mpr ⟨xs,ih (by omega),rfl⟩

def decode (xs : List ℕ) : Row :=
  ⟨xs[0]?.getD 0,xs[1]?.getD 0,xs[2]?.getD 0,xs[3]?.getD 0,xs[4]?.getD 0,
    xs[5]?.getD 0,xs[6]?.getD 0,xs[7]?.getD 0⟩

def rowList (d t n s : ℕ) : List Row :=
  (words (threshold d) (t+1) n d (base (threshold d) d n + s)).map decode

def weight (d : ℕ) := overflow (threshold d) d

structure OnRow (d t n s : ℕ) (r : Row) : Prop where
  total : r.total = d
  shape : ∀ i, t < i → i < 8 → r.get i = 0
  count : r.count = n
  bound : weight d r ≤ s

private theorem encode_row {r : Row} {t : ℕ} (ht : t < 8)
    (h : ∀ i, t < i → i < 8 → r.get i = 0) (q : ℕ) :
    ∃ xs : List ℕ, xs.length = t+1 ∧ (xs.map used).sum = r.count ∧
      xs.sum = r.total ∧ (xs.map (extra q)).sum = load q r ∧ decode xs = r := by
  let xs := (List.range (t+1)).map r.get
  have eq (f : ℕ → ℕ) (hf : f 0 = 0) : (xs.map f).sum = foldRow f r := by
    have to_sum (n : ℕ) : ((List.range n).map (fun i => f (r.get i))).sum =
        ∑ i ∈ Finset.range n, f (r.get i) := by
      induction n with
      | zero => simp
      | succ n ih => simp [List.range_succ,ih,Finset.sum_range_succ]
    have hh : ((List.range (t+1)).map (fun i => f (r.get i))).sum =
        ((List.range 8).map (fun i => f (r.get i))).sum := by
      rw [to_sum,to_sum]
      apply Finset.sum_subset (Finset.range_mono (by omega : t+1 ≤ 8))
      intro i hi hn
      rw [h i (by simp at hn;omega) (Finset.mem_range.mp hi),hf]
    rw [show xs.map f = (List.range (t+1)).map (fun i => f (r.get i)) by simp [xs,Function.comp_def],hh,to_sum]
    simp [Finset.sum_range_succ,foldRow,Row.get,add_assoc]
  refine ⟨xs,by simp [xs],eq used rfl,?_,eq (extra q) (by simp [extra]),?_⟩
  · simpa [foldRow,Row.total] using eq id rfl
  have ex (i) (hi : i < 8) : xs[i]?.getD 0 = r.get i := by
    by_cases hi' : i < t+1
    · simp [xs,List.getElem?_range hi']
    rw [List.getElem?_eq_none (by simp [xs]; omega),h i (by omega) hi]; rfl
  unfold decode
  rw [ex 0 (by decide),ex 1 (by decide),ex 2 (by decide),ex 3 (by decide),
    ex 4 (by decide),ex 5 (by decide),ex 6 (by decide),ex 7 (by decide)]
  rfl

theorem mem_row {r : Row} {d t n s : ℕ} (ht : t < 8) (h : OnRow d t n s r) :
    r ∈ rowList d t n s := by
  obtain ⟨xs,hl,hc,hm,he,hx⟩ := encode_row ht h.shape (threshold d)
  refine List.mem_map.mpr ⟨xs,?_,hx⟩
  have hv := h.bound
  unfold weight overflow at hv
  rw [h.count] at hv
  have hw := word_mem (threshold d) xs (e:=base (threshold d) d n + s)
    (by rw [he];omega)
  rwa [hl,hc,hm,h.total,h.count] at hw

end Erdos699.Peaks.Eight.Quint.Geo.High
