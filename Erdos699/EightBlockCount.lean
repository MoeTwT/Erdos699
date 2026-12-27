module

public import Erdos699.EightSpacing

/-!
# From power separation to a count of exceptional rows

Successive rows of the same type grow at least as fast as the
power (b+1)/b. Divide the interval [A,A²) at the exact comparisons
n^b < A^(b+t), for t from 0 to b. The argument only uses natural powers.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Finset Nine

private theorem count_slices {s : Finset ℕ} {A b : ℕ} (r : ℕ) (f : ℕ → Quad)
    (hbox : ∀ n ∈ s, A ≤ n ∧ n^b < A^(b+r))
    (hmem : ∀ n ∈ s, f n ∈ concentrated)
    (hgap : ∀ n ∈ s, ∀ m ∈ s, n < m → f n = f m → n^(b+1) ≤ m^b) :
    s.card ≤ r * concentrated.length := by
  induction r generalizing s with
  | zero =>
    have hem : s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      obtain ⟨h1,h2⟩ := hbox n hn
      exact (Nat.pow_le_pow_left h1 b).not_gt h2
    simp [hem]
  | succ r ih =>
    let P := fun n : ℕ => n^b < A^(b+r)
    have hsmall : (s.filter P).card ≤ r * concentrated.length :=
      ih (fun n h => ⟨(hbox n (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩)
        (fun n h => hmem n (mem_filter.mp h).1)
        (fun n h m h' => hgap n (mem_filter.mp h).1 m (mem_filter.mp h').1)
    let T := s.filter fun n => ¬ P n
    have hle (n m : ℕ) (hn : n ∈ T) (hm : m ∈ T) (he : f n = f m) : m ≤ n := by
      by_contra! hlt
      obtain ⟨hn',hp⟩ := mem_filter.mp hn
      have hm' := (mem_filter.mp hm).1
      have hlo : A^(b+r) ≤ n^b := le_of_not_gt hp
      apply (hbox m hm').2.not_ge
      calc
        A^(b+r.succ) = A^(b+r) * A := pow_succ _ _
        _ ≤ n^b * n := Nat.mul_le_mul hlo (hbox n hn').1
        _ = n^(b+1) := (pow_succ _ _).symm
        _ ≤ m^b := hgap n hn' m hm' hlt he
    have hbig : T.card ≤ concentrated.length := by
      refine le_trans ?_ concentrated.toFinset_card_le
      refine card_le_card_of_injOn f ?_ ?_
      · intro n hn
        exact List.mem_toFinset.mpr (hmem n (mem_filter.mp hn).1)
      · intro n hn m hm he
        exact le_antisymm (hle m n hm hn he.symm) (hle n m hn hm he)
    rw [Nat.succ_mul, ← card_filter_add_card_filter_not (s:=s) P]
    exact Nat.add_le_add hsmall hbig

theorem count_of_power_gap {s : Finset ℕ} {A b : ℕ} (t : ℕ) (f : ℕ → Quad)
    (hb : 0 < b) (hbox : ∀ n ∈ s, A ≤ n ∧ n < A^(2^t))
    (hmem : ∀ n ∈ s, f n ∈ concentrated)
    (hgap : ∀ n ∈ s, ∀ m ∈ s, n < m → f n = f m → n^(b+1) ≤ m^b) :
    s.card ≤ t * (b * concentrated.length) := by
  induction t generalizing s with
  | zero =>
    have hem : s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      obtain ⟨h1,h2⟩ := hbox n hn
      rw [pow_zero,pow_one] at h2
      exact h1.not_gt h2
    simp [hem]
  | succ t ih =>
    let X := A^(2^t)
    let P := fun n : ℕ => n < X
    have hsmall : (s.filter P).card ≤ t * (b * concentrated.length) :=
      ih (fun n h => ⟨(hbox n (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩)
        (fun n h => hmem n (mem_filter.mp h).1)
        (fun n h m h' => hgap n (mem_filter.mp h).1 m (mem_filter.mp h').1)
    have hbig : (s.filter fun n => ¬ P n).card ≤ b * concentrated.length := by
      refine count_slices (A:=X) b f ?_ (fun n h => hmem n (mem_filter.mp h).1)
        (fun n h m h' => hgap n (mem_filter.mp h).1 m (mem_filter.mp h').1)
      intro n hn
      obtain ⟨hn',hp⟩ := mem_filter.mp hn
      refine ⟨le_of_not_gt hp, ?_⟩
      have hu := (hbox n hn').2
      rw [pow_succ, pow_mul] at hu
      rw [← two_mul, pow_mul]
      exact Nat.pow_lt_pow_left hu hb.ne'
    rw [Nat.succ_mul, ← card_filter_add_card_filter_not (s:=s) P]
    exact Nat.add_le_add hsmall hbig

end Erdos699.Peaks.Eight
