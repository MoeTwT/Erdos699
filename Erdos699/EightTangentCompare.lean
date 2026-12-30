module

public import Erdos699.EightTangentValues
public import Erdos699.EightTangentLocal
public import Erdos699.EightTangentMissing
public import Erdos699.EightTangentPriceStrong

/-! # A simultaneous obstruction to two directions at every residue point -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil
open Finset Slots Residual
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 1000000000

def admissible (V : Field) : Prop :=
  ∀ t s u : ℕ, t < 8 → s ≤ t → u < 2 → small (V t s u)

theorem local_order {n j p t s e r : ℕ} {G : Biv} {V : Field}
    (hf : fitsBoth G V) (ht : t < 8) (hs : s ≤ t) (htn : t ≤ n) (hsj : s ≤ j)
    (hx : p^e ∣ n-t) (hy : p^e ∣ j-s) (hr : r ≤ e) (ha : hits V n j p t s e r) :
    (p^e)^orders t ∣ valAt G n j * (p^(e-r))^(orders t/3) := by
  rcases ha with h|⟨u,hu,hco,hd⟩
  · have h1 := Nat.mul_dvd_mul (low_order hf ht hs htn hsj hx hy)
      (dvd_refl ((p^e)^(orders t/3)))
    rw [← pow_add,Nat.sub_add_cancel (Nat.div_le_self _ _)] at h1
    rwa [h,Nat.sub_zero]
  exact eval_partial htn hsj hx hy hr hco hd ((hf t s ht hs).2 u hu) (hf t s ht hs).1

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem missing_bound (V : Field) (hv : admissible V) :
    n^89841 < missing n j V ^ 1000000 := by
  obtain ⟨G,hg,hb,hfit⟩ := witness hij hj hbad hr V hv
  have hf := Nat.mul_pos hg (missing_pos n j V)
  have hsize : valAt G n j * missing n j V ≤ 2^3900 * missing n j V * n^27 := by
    rw [Nat.mul_right_comm (2^3900)]
    exact Nat.mul_le_mul_right _ hb
  apply lt_of_not_ge
  intro hl
  apply price_strong hij hj hbad hr hf hsize hl
  intro p t hp hpi ht hd
  rcases Nat.eq_zero_or_pos (depth n 8 p) with he|he
  · simp only [he,Nat.mul_zero,Nat.zero_le]
  have h8 : 8 < p := lt_of_le_of_ne hpi (by rintro rfl; exact (by decide : ¬Nat.Prime 8) hp)
  have hs := (LiftDigit.label_of_top hij hj hbad hp h8 ht hd he).2.1
  obtain ⟨r,hr',ha,hz⟩ := missing_spec hij hj hbad V hp h8 ht hd he
  have hy : top n 8 p ∣ j - j % top n 8 p := Nat.dvd_sub_mod _
  apply (hp.pow_dvd_iff_le_factorization hf.ne').mp
  rw [Nat.mul_comm,pow_mul]
  exact (local_order hfit ht hs (by omega) (Nat.mod_le _ _) hd hy hr' ha).trans
    (Nat.mul_dvd_mul (dvd_refl _) hz)

omit hbad in
theorem exclusion (V : Field) (hv : admissible V) (h : missing n j V ^ 1000000 ≤ n^89841) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) :=
  Classical.byContradiction fun hf => (missing_bound hij hj hf hr V hv).not_ge h

omit hbad in
theorem covered_exclusion (V : Field) (hv : admissible V)
    (h : ∀ p ∈ (n.choose 8).primeFactors.filter (fun p => 8 < p),
      hits V n j p (slot n p) (j % top n 8 p) (depth n 8 p) (depth n 8 p)) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  apply exclusion hij hj hr V hv
  rw [missing_one h,one_pow]
  exact pow_pos (by clear * - hij hj; omega : 0 < n) _

end Erdos699.Peaks.Eight.Quint.Pencil
