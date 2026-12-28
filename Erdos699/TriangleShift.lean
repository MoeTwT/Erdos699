module

public import Erdos699.SlotPeak
public import Mathlib.Data.Nat.Dist

/-!
# Exact local costs for triangular witnesses

Fix a position of maximum valuation among the first `i` factors. At every
other position the valuation is the minimum of this maximum and the
valuation of the displacement. In addition, every residue row can force a
prime power into a triangular witness. Taking the maximum over the whole
triangle gives a single divisibility bound for arbitrary column widths.
-/

@[expose] public section
namespace Erdos699.Peaks.Triangle
open Slots Finset

set_option Elab.async false

def rowProd (n i : ℕ) (m : ℕ → ℕ) : ℕ := ∏ s ∈ range i, (n - s) ^ m s

def Covers (i x y F : ℕ) (m : ℕ → ℕ) : Prop :=
  ∀ s t q : ℕ, s + t < i → s ≡ x [MOD q] → t ≡ y [MOD q] → q ^ m (s + t) ∣ F

theorem rowProd_pos {n i : ℕ} (hn : i ≤ n) (m : ℕ → ℕ) : 0 < rowProd n i m :=
  prod_pos fun s hs ↦ pow_pos (by have := mem_range.mp hs; omega) _

private theorem shift_iff {n s t q : ℕ} (hs : s ≤ n) (ht : t ≤ n) (hd : q ∣ n - t) :
    q ∣ n - s ↔ q ∣ Nat.dist s t := by
  have he := (Nat.modEq_iff_dvd' ht).mpr hd
  rw [← Nat.modEq_iff_dvd' hs]
  rcases le_total s t with h | h
  · rw [Nat.dist_eq_sub_of_le h, ← Nat.modEq_iff_dvd' h]
    exact ⟨fun e ↦ e.trans he.symm, fun e ↦ e.trans he⟩
  · rw [Nat.dist_eq_sub_of_le_right h, ← Nat.modEq_iff_dvd' h]
    exact ⟨fun e ↦ he.trans e.symm, fun e ↦ e.symm.trans he⟩

/-- The full off-peak valuation is determined by the displacement. -/
theorem shifted_factorization {n i p s t : ℕ} (hp : p.Prime) (hn : i ≤ n)
    (hs : s < i) (ht : t < i) (hd : top n i p ∣ n - t) (hne : s ≠ t) :
    (n - s).factorization p = min (depth n i p) ((Nat.dist s t).factorization p) := by
  have hle : (n - s).factorization p ≤ depth n i p :=
    le_sup (f := fun r ↦ (n - r).factorization p) (mem_range.mpr hs)
  have iffD {d : ℕ} (h : d ≤ depth n i p) :
      d ≤ (n - s).factorization p ↔ d ≤ (Nat.dist s t).factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization (by omega : n - s ≠ 0),
      ← hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hne).ne']
    exact shift_iff (by omega) (by omega) ((pow_dvd_pow p h).trans hd)
  exact le_antisymm (le_min hle ((iffD hle).mp le_rfl))
    ((iffD (min_le_left _ _)).mpr (min_le_right _ _))

/-- All non-peak exponents, retaining the depth cap for small primes. -/
def offset (i p t d : ℕ) (m : ℕ → ℕ) : ℕ :=
  ∑ s ∈ range i, m s * min d ((Nat.dist s t).factorization p)

/-- Removing the cap gives a constant independent of the row number `n`. -/
def displacement (i p t : ℕ) (m : ℕ → ℕ) : ℕ :=
  ∑ s ∈ range i, m s * (Nat.dist s t).factorization p

theorem offset_le (i p t d : ℕ) (m : ℕ → ℕ) :
    offset i p t d m ≤ displacement i p t m :=
  sum_le_sum fun _ _ ↦ Nat.mul_le_mul_left _ (min_le_right _ _)

theorem rowProd_factorization {n i p t : ℕ} (hp : p.Prime) (hn : i ≤ n)
    (ht : t < i) (hd : top n i p ∣ n - t) (m : ℕ → ℕ) :
    (rowProd n i m).factorization p =
      m t * depth n i p + offset i p t (depth n i p) m := by
  have he : (n - t).factorization p = depth n i p :=
    le_antisymm (le_sup (f := fun r ↦ (n - r).factorization p) (mem_range.mpr ht))
      ((hp.pow_dvd_iff_le_factorization (by omega : n - t ≠ 0)).mp hd)
  unfold rowProd
  rw [Nat.factorization_prod_apply (fun s hs ↦
    pow_ne_zero _ (by have := mem_range.mp hs; omega : n - s ≠ 0))]
  simp only [Nat.factorization_pow, smul_apply, smul_eq_mul]
  calc
    _ = ∑ s ∈ range i, ((if s = t then m t * depth n i p else 0) +
        m s * min (depth n i p) ((Nat.dist s t).factorization p)) := by
      refine sum_congr rfl fun s hs ↦ ?_
      by_cases h : s = t
      · subst s
        simp [he, Nat.dist_self]
      · rw [ite_eq_right h, zero_add, shifted_factorization hp hn (mem_range.mp hs) ht hd h]
    _ = _ := by rw [sum_add_distrib]; simp [ht, offset]

/-- The largest forced payment, optimized over all rows and all splits. -/
def paid (n i j p : ℕ) (m : ℕ → ℕ) : ℕ :=
  (range i).sup fun s ↦ (range (s + 1)).sup fun u ↦
    m s * (Nat.gcd (n - s) (j - u)).factorization p

theorem paid_le {n i j p F : ℕ} {m : ℕ → ℕ} (hp : p.Prime) (hij : i ≤ j) (hj : j ≤ n)
    (hF : 0 < F) (hv : Covers i j (n - j) F m) :
    paid n i j p m ≤ F.factorization p := by
  refine Finset.sup_le fun s hs ↦ Finset.sup_le fun u hu ↦ ?_
  have hsi := mem_range.mp hs
  have hus : u ≤ s := Nat.le_of_lt_succ (mem_range.mp hu)
  let d := (Nat.gcd (n - s) (j - u)).factorization p
  have hd : p ^ d ∣ Nat.gcd (n - s) (j - u) := Nat.ordProj_dvd _ _
  have hx : u ≡ j [MOD p ^ d] :=
    (Nat.modEq_iff_dvd' (by omega : u ≤ j)).mpr (hd.trans (Nat.gcd_dvd_right _ _))
  have hy : s - u ≡ n - j [MOD p ^ d] := by
    apply Nat.ModEq.add_left_cancel hx
    rw [Nat.add_sub_of_le hus, Nat.add_sub_of_le hj]
    exact (Nat.modEq_iff_dvd' (by omega : s ≤ n)).mpr (hd.trans (Nat.gcd_dvd_left _ _))
  apply (hp.pow_dvd_iff_le_factorization hF.ne').mp
  rw [Nat.mul_comm, pow_mul]
  simpa only [Nat.add_sub_of_le hus, d] using hv u (s - u) (p ^ d) (by omega) hx hy

theorem le_paid {n i j p s d : ℕ} (hp : p.Prime) (hn : i ≤ n) (hs : s < i)
    (hd : p ^ d ∣ n - s) (hj : j % p ^ d ≤ s) (m : ℕ → ℕ) :
    m s * d ≤ paid n i j p m := by
  let u := j % p ^ d
  have hnz : 0 < Nat.gcd (n - s) (j - u) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg : p ^ d ∣ Nat.gcd (n - s) (j - u) := Nat.dvd_gcd hd (Nat.dvd_sub_mod j)
  apply le_trans _ (le_sup (f := fun t ↦ (range (t + 1)).sup fun v ↦
    m t * (Nat.gcd (n - t) (j - v)).factorization p) (mem_range.mpr hs))
  apply le_trans _ (le_sup (f := fun v ↦ m s * (Nat.gcd (n - s) (j - v)).factorization p)
    (mem_range.mpr (Nat.lt_succ_of_le hj)))
  exact Nat.mul_le_mul_left _ ((hp.pow_dvd_iff_le_factorization hnz.ne').mp hg)

/-- At primes strictly beyond the column, failure forces the entire local
row product into the witness. Equality of the prime and the column is left
in the finite product, so this works for prime widths as well. -/
theorem paid_large {n i j p : ℕ} (hi : 0 < i) (hij : i ≤ j) (hj : j ≤ n)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j))
    (hp : p.Prime) (hpi : i < p) (m : ℕ → ℕ) :
    (rowProd n i m).factorization p ≤ paid n i j p m := by
  obtain ⟨t, ht, hd⟩ := locate hi n p
  have hn := hij.trans hj
  have hz : offset i p t (depth n i p) m = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    have hsp : Nat.dist s t < p := by
      have := mem_range.mp hs
      unfold Nat.dist
      omega
    rw [Nat.factorization_eq_zero_of_lt hsp, Nat.min_zero, mul_zero]
  rw [rowProd_factorization hp hn ht hd, hz, add_zero]
  by_cases h0 : depth n i p = 0
  · simp [h0]
  have hq := hpi.trans_le (Nat.le_self_pow h0 p)
  have hr : n % p ^ depth n i p = t :=
    Eq.trans ((Nat.modEq_iff_dvd' (ht.le.trans hn)).mpr hd).symm
      (Nat.mod_eq_of_lt (ht.trans hq))
  have hdig := E699B3.dvd_choose_of_digit hp hn (Nat.pos_of_ne_zero h0)
    (by rw [hr, Nat.mod_eq_of_lt hq]; exact ht)
  apply le_paid hp hn ht hd
  by_contra! h
  exact hbad ⟨p, hp, hpi.le, Nat.dvd_gcd hdig
    (E699B3.dvd_choose_of_digit hp hj (Nat.pos_of_ne_zero h0) (hr.trans_lt h))⟩

/-- The prime-power cost after paying the best available triangle condition. -/
def cost (n i j p : ℕ) (m : ℕ → ℕ) : ℕ :=
  (rowProd n i m).factorization p - paid n i j p m

def correction (n i j : ℕ) (m : ℕ → ℕ) : ℕ :=
  ∏ p ∈ indices (i + 1), p ^ cost n i j p m

theorem correction_pos (n i j : ℕ) (m : ℕ → ℕ) : 0 < correction n i j m :=
  prod_pos fun _ hp ↦ pow_pos (mem_filter.mp hp).2.pos _

/-- The finite correction establishes divisibility, not only a size bound. -/
theorem triangle_dvd {n i j F : ℕ} {m : ℕ → ℕ} (hi : 0 < i) (hij : i ≤ j) (hj : j ≤ n)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j))
    (hv : Covers i j (n - j) F m) :
    rowProd n i m ∣ F * correction n i j m := by
  by_cases h0 : F = 0
  · simp [h0]
  apply (Nat.factorization_prime_le_iff_dvd (rowProd_pos (hij.trans hj) m).ne'
    (mul_ne_zero h0 (correction_pos n i j m).ne')).mp
  intro p hp
  rw [Nat.factorization_mul h0 (correction_pos n i j m).ne']
  simp only [add_apply, correction, E699Whole.prime_product_factorization (indices (i + 1))
    (fun _ h ↦ (mem_filter.mp h).2)]
  have hu := paid_le hp hij hj (Nat.pos_of_ne_zero h0) hv
  by_cases h : p ∈ indices (i + 1)
  · rw [ite_eq_left h, cost]
    omega
  · have hpi : i < p := by simpa [indices, hp] using h
    rw [ite_eq_right h, add_zero]
    exact (paid_large hi hij hj hbad hp hpi m).trans hu

/-- A witness of degree at most `D` gives a bound with no uniform lcm loss. -/
theorem triangle_bound {n i j F M D E C : ℕ} {m : ℕ → ℕ}
    (hi : 0 < i) (hij : i ≤ j) (hj : j ≤ n / 2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j))
    (hm : ∑ s ∈ range i, m s = M) (he : E + D = M)
    (hF : 0 < F) (hb : F ≤ C * n ^ D) (hv : Covers i j (n - j) F m) :
    n ^ E ≤ 2 ^ M * C * correction n i j m := by
  have hrow : n ^ M ≤ 2 ^ M * rowProd n i m := by
    rw [← hm, rowProd, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_le_prod fun s hs ↦ ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by have := mem_range.mp hs; omega) _
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < n) D)
  calc
    _ = n ^ M := by rw [← pow_add, he]
    _ ≤ 2 ^ M * (F * correction n i j m) :=
      hrow.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.mul_pos hF (correction_pos _ _ _ _))
        (triangle_dvd hi hij (by omega) hbad hv)))
    _ ≤ 2 ^ M * (C * n ^ D * correction n i j m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
    _ = _ := by rw [Nat.mul_right_comm C, ← Nat.mul_assoc, ← Nat.mul_assoc]

end Erdos699.Peaks.Triangle
