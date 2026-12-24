module

public import Erdos699.SevenGap
public import Erdos699.SevenPatterns

/-!
# At most 24 exceptional rows in any interval [N,N²] in column seven

There are twelve residue triples. With a fixed triple the next row
exceeds the preceding row to the power 17/12. Two steps already more
than square the row because 17² > 2·12².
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
    n^17 < (m-n)^12 := by
  have hs (x : ℕ) (h : Bad x) : AtSlots x (x%8) (x%9) (x%25) := by
    obtain ⟨_,hij,hj,hb⟩ := h
    exact (pattern hij hj hb).2
  simp only [tag, Prod.mk.injEq] at he
  exact gap_of_slots hn hm hnm (Nat.mod_le _ _) (Nat.mod_le _ _) (Nat.mod_le _ _)
    (hs n hn) (by rw [he.1,he.2.1,he.2.2]; exact hs m hm)

theorem gap_mod {n m : ℕ} (hn : Bad n) (hm : Bad m) (hnm : n < m)
    (he : n % 1800 = m % 1800) : n^17 < (m-n)^12 := by
  apply gap hn hm hnm
  simp only [tag, Prod.mk.injEq]
  omega

/-- Any twelve-power interval narrow enough for the separation estimate. -/
theorem interval (S : Finset ℕ) (hS : ∀ n ∈ S, Bad n)
    (hw : ∀ n ∈ S, ∀ m ∈ S, n < m → m^12 ≤ n^17) :
    S.card ≤ 12 := by
  have hlt (n : ℕ) (hn : n ∈ S) (m : ℕ) (hm : m ∈ S)
      (he : tag n = tag m) (hl : n < m) : False :=
    (not_le_of_gt (gap (hS n hn) (hS m hm) hl he))
      ((Nat.pow_le_pow_left (Nat.sub_le m n) _).trans (hw n hn m hm hl))
  rw [← tags_card]
  apply card_le_card_of_injOn tag
  · exact fun n hn => tag_mem (hS n hn)
  · intro n hn m hm he
    exact le_antisymm (le_of_not_gt (hlt m hm n hn he.symm))
      (le_of_not_gt (hlt n hn m hm he))

/-- At most 24 distinct failing rows between N and its square, inclusive. -/
theorem square_interval (N : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, N ≤ n ∧ n ≤ N^2 ∧ Bad n) : S.card ≤ 24 := by
  classical
  have h₁ := interval (S.filter fun n => n^12 ≤ N^17)
    (fun n hn => (hS n (mem_filter.mp hn).1).2.2) (by
      intro n hn m hm _
      exact (mem_filter.mp hm).2.trans (Nat.pow_le_pow_left (hS n (mem_filter.mp hn).1).1 _))
  have h₂ := interval (S.filter fun n => ¬n^12 ≤ N^17)
    (fun n hn => (hS n (mem_filter.mp hn).1).2.2) (by
      intro n hn m hm _
      have hn' := lt_of_not_ge (mem_filter.mp hn).2
      have hm' := (hS m (mem_filter.mp hm).1).2.1
      have hN : 0 < N := Nat.pos_of_ne_zero fun he => by
        have hm0 := floor_of_bad (hS m (mem_filter.mp hm).1).2.2
        rw [he] at hm'
        omega
      apply (Nat.pow_le_pow_iff_left (by decide : 12 ≠ 0)).mp
      calc
        _ ≤ ((N^2)^12)^12 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hm' _) _
        _ = N^(2*12*12) := by rw [← pow_mul, ← pow_mul]
        _ ≤ N^(17*17) := Nat.pow_le_pow_right hN (by decide)
        _ = (N^17)^17 := pow_mul _ _ _
        _ ≤ (n^12)^17 := Nat.pow_le_pow_left hn'.le _
        _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 12 17])
  have := card_filter_add_card_filter_not (s := S) (fun n => n^12 ≤ N^17)
  omega

/-- The finite proof supplies the base case with zero additive allowance. -/
theorem count (t : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n < 2^(524288*2^t) ∧ Bad n) : S.card ≤ 24*t := by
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
