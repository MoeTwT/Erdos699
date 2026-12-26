module

public import Erdos699.SevenSeparation

/-!
# At most two exceptional rows in any interval [N,N²] in column seven

No two rows in such an interval can have the same parity.
-/

@[expose] public section
namespace Erdos699.Seven
open Finset

set_option exponentiation.threshold 1000000

def tag (n : ℕ) := (n%8, n%9, n%25)

theorem tag_mem {n : ℕ} (h : Bad n) : tag n ∈ tags := by
  obtain ⟨_,hij,hj,hb⟩ := h
  exact (pattern hij hj hb).1

/-- The separation only requires equality of the three small residues. -/
theorem gap {n m : ℕ} (hn : Bad n) (hm : Bad m) (hnm : n < m) (he : tag n = tag m) :
    n^2 < m-n := by
  have hs (x : ℕ) (h : Bad x) : AtSlots x (x%8) (x%9) (x%25) := by
    obtain ⟨_,hij,hj,hb⟩ := h
    exact (pattern hij hj hb).2
  simp only [tag, Prod.mk.injEq] at he
  exact gap_of_slots hn hm hnm (Nat.mod_le _ _) (Nat.mod_le _ _) (Nat.mod_le _ _)
    (hs n hn) (by rw [he.1,he.2.1,he.2.2]; exact hs m hm)

theorem gap_mod {n m : ℕ} (hn : Bad n) (hm : Bad m) (hnm : n < m)
    (he : n % 1800 = m % 1800) : n^2 < m-n := by
  apply gap hn hm hnm
  simp only [tag, Prod.mk.injEq]
  omega

/-- At most one exceptional row in the interval from N to N^(5/4). -/
theorem short_interval (N : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, N ≤ n ∧ n^4 ≤ N^5 ∧ Bad n) : S.card ≤ 1 := by
  have hlt (n : ℕ) (hn : n ∈ S) (m : ℕ) (hm : m ∈ S) (hl : n < m) : False := by
    have hx := gap_all (hS n hn).2.2 (hS m hm).2.2 hl
    exact (not_le_of_gt hx) ((Nat.pow_le_pow_left (Nat.sub_le m n) _).trans
      ((hS m hm).2.1.trans (Nat.pow_le_pow_left (hS n hn).1 _)))
  exact card_le_one.mpr fun n hn m hm =>
    le_antisymm (le_of_not_gt (hlt m hm n hn)) (le_of_not_gt (hlt n hn m hm))

/-- Up to N^(21/10) at most one exceptional row of each parity can occur. -/
theorem long_interval (S : Finset ℕ) (hS : ∀ n ∈ S, Bad n)
    (hw : ∀ n ∈ S, ∀ m ∈ S, n < m → m^10 ≤ n^21) : S.card ≤ 2 := by
  have hlt (n : ℕ) (hn : n ∈ S) (m : ℕ) (hm : m ∈ S)
      (he : n%2 = m%2) (hl : n < m) : False :=
    (not_le_of_gt (gap_same_parity (hS n hn) (hS m hm) hl he))
      ((Nat.pow_le_pow_left (Nat.sub_le m n) _).trans (hw n hn m hm hl))
  suffices S.card ≤ (range 2).card by simpa using this
  apply card_le_card_of_injOn (fun n => n%2)
  · exact fun n _ => mem_range.mpr (Nat.mod_lt n (by decide))
  · intro n hn m hm he
    exact le_antisymm (le_of_not_gt (hlt m hm n hn he.symm))
      (le_of_not_gt (hlt n hn m hm he))

theorem interval (S : Finset ℕ) (hS : ∀ n ∈ S, Bad n)
    (hw : ∀ n ∈ S, ∀ m ∈ S, n < m → m ≤ n^2) :
    S.card ≤ 2 := by
  apply long_interval S hS
  intro n hn m hm hl
  have h := floor_of_bad (hS n hn)
  refine (Nat.pow_le_pow_left (hw n hn m hm hl) _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

/-- At most two distinct failing rows between N and its square, inclusive. -/
theorem square_interval (N : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, N ≤ n ∧ n ≤ N^2 ∧ Bad n) : S.card ≤ 2 :=
  interval S (fun n hn => (hS n hn).2.2) fun n hn m hm _ =>
    (hS m hm).2.1.trans (Nat.pow_le_pow_left (hS n hn).1 _)

/-- The finite proof supplies the base case with zero additive allowance. -/
theorem count (t : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n < 2^(524288*2^t) ∧ Bad n) : S.card ≤ 2*t := by
  classical
  induction t generalizing S with
  | zero =>
    have he : S = ∅ := eq_empty_of_forall_notMem fun n hn => by
      have h := (hS n hn).1
      rw [pow_zero, mul_one] at h
      exact (not_le_of_gt h) (floor_of_bad (hS n hn).2)
    simp [he]
  | succ t ih =>
    let N := 2^(524288*2^t)
    have he : 2^(524288*2^(t+1)) = N^2 := by
      unfold N
      rw [pow_succ 2 t, ← Nat.mul_assoc, pow_mul]
    have h₁ := ih (S.filter fun n => n < N) (by
      intro n hn
      obtain ⟨hs,hl⟩ := mem_filter.mp hn
      exact ⟨hl,(hS n hs).2⟩)
    have h₂ := square_interval N (S.filter fun n => ¬n < N) (by
      intro n hn
      obtain ⟨hs,hl⟩ := mem_filter.mp hn
      exact ⟨le_of_not_gt hl,(hS n hs).1.le.trans_eq he,(hS n hs).2⟩)
    have := card_filter_add_card_filter_not (s := S) (fun n => n < N)
    omega

end Erdos699.Seven
