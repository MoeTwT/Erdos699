module

public import Erdos699.EightLiftGlobal
public import Erdos699.EightHeightLarge
import all Erdos699.EightLiftGlobal
import all Erdos699.EightRamp

/-! # A sharper allowance for an auxiliary factor in placement 5102

Off their peaks the four small primes cost at most the eight factors
1, 4, 1, 2, 3, 5, 1, 6 respectively.  Using 3n ≤ 4(n-s) leaves 8^M
in place of 840^M.  At the higher height this and the interpolation
constant together cost strictly less than 1820 millionth-power units.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.LiftDigit
open Finset Slots Nine Residual
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2000000000

private def ordinary (s : ℕ) := [1,4,1,2,3,5,1,6].getD s 1

private theorem price_range : ∀ s ∈ range 8, 0 < ordinary s ∧ ordinary s ≤ 6 := by
  decide +kernel

private theorem ordinary_order {n p t s : ℕ} (hn : 8 ≤ n) (hp : p.Prime)
    (ht : t < 8) (hd : top n 8 p ∣ n-t) (hs : s < 8) (hne : s ≠ t)
    (hc : p = 2 ∧ t = 5 ∨ p = 3 ∧ t = 1 ∨ p = 5 ∧ t = 0 ∨ p = 7 ∧ t = 2) :
    (n-s).factorization p ≤ (ordinary s).factorization p := by
  have htest : ∀ k ∈ range 8, ∀ e ∈ range 3, k ≠ t →
      p^e ∣ t-k+(k-t) → p^e ∣ ordinary k := by
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  let d := (n-s).factorization p
  have ha : p^d ∣ n-s := Nat.ordProj_dvd _ _
  have hb : p^d ∣ n-t := (pow_dvd_pow p (show d ≤ depth n 8 p from
    le_sup (f := fun u => (n-u).factorization p) (mem_range.mpr hs))).trans hd
  have hg : p^d ∣ t-s+(s-t) := by
    rw [show t-s = n-s-(n-t) by omega, show s-t = n-t-(n-s) by omega]
    exact dvd_add (Nat.dvd_sub ha hb) (Nat.dvd_sub hb ha)
  have hlt : d < 3 := by
    by_contra! h
    have hlow := (Nat.pow_le_pow_left hp.two_le 3).trans (Nat.pow_le_pow_right hp.pos h)
    have hu := Nat.le_of_dvd (by omega : 0 < t-s+(s-t)) hg
    omega
  exact (hp.pow_dvd_iff_le_factorization (price_range s (mem_range.mpr hs)).1.ne').mp
    (htest _ (mem_range.mpr hs) d (mem_range.mpr hlt) hne hg)

private def ordinaryProduct (m : ℕ → ℕ) := ∏ k ∈ range 8, ordinary k ^ m k

private theorem charge_peak {n p t : ℕ} (hn : 8 ≤ n) (hp : p.Prime)
    (ht : t < 8) (hd : top n 8 p ∣ n-t)
    (hc : p = 2 ∧ t = 5 ∨ p = 3 ∧ t = 1 ∨ p = 5 ∧ t = 0 ∨ p = 7 ∧ t = 2)
    (m : ℕ → ℕ) :
    (block n m).factorization p ≤ m t * depth n 8 p + (ordinaryProduct m).factorization p := by
  unfold block ordinaryProduct
  rw [Nat.factorization_prod_apply (fun s hs =>
    pow_ne_zero _ (by have := mem_range.mp hs; omega : n-s ≠ 0)),
    Nat.factorization_prod_apply (fun s hs => pow_ne_zero _ (price_range s hs).1.ne')]
  simp only [Nat.factorization_pow, smul_apply, smul_eq_mul]
  calc
    _ ≤ ∑ s ∈ range 8, ((if s = t then m t * depth n 8 p else 0) +
        m s * (ordinary s).factorization p) := by
      apply sum_le_sum
      intro s hs
      by_cases h : s = t
      · subst s
        rw [ite_eq_left rfl]
        exact (Nat.mul_le_mul_left _ (le_sup (f := fun u => (n-u).factorization p) hs)).trans
          (Nat.le_add_right _ _)
      rw [ite_eq_right h, zero_add]
      exact Nat.mul_le_mul_left _ (ordinary_order hn hp ht hd (mem_range.mp hs) h hc)
    _ = _ := by rw [sum_add_distrib]; simp [ht]

private theorem block_charge {n F M : ℕ} {m : ℕ → ℕ}
    (hn : 8 ≤ n) (hm : ∑ s ∈ range 8, m s = M) (hf : 0 < F)
    (hs : Quad.pack (slot n) = ⟨5,1,0,2⟩)
    (hv : ∀ p t : ℕ, p.Prime → 8 ≤ p → t < 8 → top n 8 p ∣ n-t →
      m t * depth n 8 p ≤ F.factorization p) :
    block n m ≤ F * (∏ p ∈ indices 8, top n 8 p ^ m (slot n p)) * 6^M := by
  have ho : ordinaryProduct m ≤ 6^M := by
    rw [← hm, ← prod_pow_eq_pow_sum]
    exact prod_le_prod fun s hs => Nat.pow_le_pow_left (price_range s hs).2 _
  have hop : 0 < ordinaryProduct m := prod_pos fun s hs => pow_pos (price_range s hs).1 _
  apply le_trans _ (Nat.mul_le_mul_left _ ho)
  have he : (∏ p ∈ indices 8, top n 8 p ^ m (slot n p)) =
      ∏ p ∈ indices 8, p^(m (slot n p) * depth n 8 p) := by
    apply prod_congr rfl
    intro p _
    rw [top, ← pow_mul, Nat.mul_comm]
  rw [he]
  have hw : 0 < ∏ p ∈ indices 8, p^(m (slot n p) * depth n 8 p) :=
    prod_pos fun _ hp => pow_pos (mem_filter.mp hp).2.pos _
  have hpos := Nat.mul_pos (Nat.mul_pos hf hw) hop
  apply Nat.le_of_dvd hpos
  apply (Nat.factorization_prime_le_iff_dvd (block_pos hn m).ne' hpos.ne').mp
  intro p hp
  rw [Nat.factorization_mul (Nat.mul_pos hf hw).ne' hop.ne',
    Nat.factorization_mul hf.ne' hw.ne']
  simp only [add_apply, E699Whole.prime_product_factorization (indices 8)
    (fun _ h => (mem_filter.mp h).2)]
  by_cases h : p ∈ indices 8
  · rw [ite_eq_left h]
    have hc : p = 2 ∧ slot n p = 5 ∨ p = 3 ∧ slot n p = 1 ∨
        p = 5 ∧ slot n p = 0 ∨ p = 7 ∧ slot n p = 2 := by
      rcases four_cases h with rfl|rfl|rfl|rfl
      · exact Or.inl ⟨rfl,congrArg Quad.a hs⟩
      · exact Or.inr (Or.inl ⟨rfl,congrArg Quad.b hs⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl,congrArg Quad.c hs⟩))
      exact Or.inr (Or.inr (Or.inr ⟨rfl,congrArg Quad.d hs⟩))
    exact (charge_peak hn hp (slot_lt n p) (slot_dvd n p) hc m).trans
      (Nat.add_le_add_right (Nat.le_add_left _ _) _)
  have hp8 : 8 ≤ p := by simpa [indices, hp] using h
  have hu := peak_cost hp hn (slot_lt n p) (slot_dvd n p) hm
  rw [Nat.log_of_lt (by omega : 7 < p), Nat.mul_zero, Nat.add_zero] at hu
  rw [ite_eq_right h, Nat.add_zero]
  exact (hu.trans (hv p _ hp hp8 (slot_lt n p) (slot_dvd n p))).trans (Nat.le_add_right _ _)

private theorem sharp_raw {n F D M C Z K : ℕ} {m : ℕ → ℕ}
    (hn : 28 ≤ n) (hm : ∑ s ∈ range 8, m s = M) (hD : D+186+K ≤ M)
    (hs : Quad.pack (slot n) = ⟨5,1,0,2⟩)
    (hf : 0 < F) (hb : F ≤ C * n^D * Z)
    (hv : ∀ p t : ℕ, p.Prime → 8 ≤ p → t < 8 → top n 8 p ∣ n-t →
      m t * depth n 8 p ≤ F.factorization p) :
    n^(186+K) ≤ 8^M * C * Z * ∏ p ∈ indices 8, top n 8 p ^ m (slot n p) := by
  have h1 : 3^M * n^M ≤ 4^M * block n m := by
    rw [← hm, block, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum,
      ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_le_prod
    intro s hs'
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (by have := mem_range.mp hs'; omega) _
  let P := ∏ p ∈ indices 8, top n 8 p ^ m (slot n p)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : 0 < 3) M)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < n) D)
  calc
    _ ≤ 3^M * n^M := by
      rw [Nat.mul_assoc, ← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ _ := h1
    _ ≤ 4^M * (F * P * 6^M) := Nat.mul_le_mul_left _ (block_charge (by omega) hm hf hs hv)
    _ ≤ 4^M * (C * n^D * Z * P * 6^M) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb))
    _ = 4^M * 6^M * (C * Z * P * n^D) := by ring
    _ = _ := by
      rw [show (4:ℕ)^M * 6^M = 3^M * 8^M by rw [← mul_pow, ← mul_pow, show (4:ℕ)*6 = 3*8 by decide]]
      change 3^M * 8^M * (C * Z * P * n^D) = 3^M * (8^M * C * Z * P) * n^D
      ring

private theorem sharp_scale {n x M P Z K : ℕ} (h0 : 0 < n) (hx : 1 < x)
    (hn : x^1100000000 ≤ n) (hc : 8 ≤ x^3) (hM : M ≤ 600)
    (hw : n^(186+K) ≤ 8^M * x^2000013 * Z * P)
    (hz : Z^1000000 ≤ n^(K*1000000+247921)) (hp : P^1000000 ≤ n^185750259) : False := by
  have ha : 8^M * x^2000013 ≤ x^2001813 := by
    rw [show 2001813 = 1800 + 2000013 by decide, pow_add]
    apply Nat.mul_le_mul_right
    apply (Nat.pow_le_pow_left hc M).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt hx) (by omega)
  have ht : (x^2001813)^1000000 < n^1820 := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_left hn 1820)
    rw [show 1100000000 = 1100 * 1000000 by decide, pow_mul x 1100,
      pow_right_comm (x^1100) 1000000 1820, ← pow_mul x 1100]
    exact Nat.pow_lt_pow_left (Nat.pow_lt_pow_right hx (by decide)) (by decide)
  have hu := Nat.pow_le_pow_left (hw.trans
    (Nat.mul_le_mul_right P (Nat.mul_le_mul_right Z ha))) 1000000
  rw [mul_pow, mul_pow, ← pow_mul n] at hu
  apply lt_irrefl (n^((186+K)*1000000))
  calc
    _ ≤ _ := hu
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hz) hp
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right ht
      (pow_pos h0 (K*1000000+247921))) (pow_pos h0 185750259)
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega

theorem sharp_obstruction_extra {n j F D M Z K : ℕ} {m : ℕ → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
    (hm : ∑ s ∈ range 8, m s = M) (hM : M ≤ 600) (hD : D+186+K ≤ M)
    (hw : m 0 = 91 ∧ m 1 = 77 ∧ m 2 = 58 ∧ m 5 = 33)
    (hf : 0 < F) (hb : F ≤ 2^2000013 * n^D * Z) (hz : Z^1000000 ≤ n^(K*1000000+247921))
    (hv : ∀ p t : ℕ, p.Prime → 8 ≤ p → t < 8 → top n 8 p ∣ n-t →
      m t * depth n 8 p ≤ F.factorization p) : False := by
  have h5 : n%125 = 0 := congrArg Quad.c hr
  have hn : 28 ≤ n := by clear * - h5 hij hj; omega
  exact sharp_scale (by clear * - hn; omega : 0 < n) (by decide : 1 < 2)
    (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))) (by decide) hM
    (sharp_raw hn hm hD ((slot_pack hij hj hbad).trans hr) hf hb hv)
    hz (peak_limit hij hj hbad hr hw)

theorem sharp_obstruction_with {n j F D M Z : ℕ} {m : ℕ → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
    (hm : ∑ s ∈ range 8, m s = M) (hM : M ≤ 600) (hD : D+186 ≤ M)
    (hw : m 0 = 91 ∧ m 1 = 77 ∧ m 2 = 58 ∧ m 5 = 33)
    (hf : 0 < F) (hb : F ≤ 2^2000013 * n^D * Z) (hz : Z^1000000 ≤ n^247921)
    (hv : ∀ p t : ℕ, p.Prime → 8 ≤ p → t < 8 → top n 8 p ∣ n-t →
      m t * depth n 8 p ≤ F.factorization p) : False :=
  sharp_obstruction_extra (K:=0) hij hj hbad hr hm hM hD hw hf hb hz hv

end Erdos699.Peaks.Eight.LiftDigit
