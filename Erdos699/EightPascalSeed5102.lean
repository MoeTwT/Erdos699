module

public import Erdos699.EightPascalTransfer
public import Erdos699.EightPascalLoss5102
public import Erdos699.Eight025JointBase
import Mathlib.Data.Nat.Factorial.BigOperators

/-! # Exact factorization of the apex and bottom content in placement 5102

The missing parts of the four peaks account for the accumulated row
losses, up to one binary carry. In the falling factorial the contributions
of these primes away from their highest powers multiply to 720. Thus
the remaining content, including the binary carry, is an explicit gcd.
-/

@[expose] public section
namespace Erdos699.PascalBlock
open Finset Peaks Peaks.Slots Peaks.Eight Peaks.Eight.Residual

set_option Elab.async false
set_option maxHeartbeats 2400000

def residualMass (n j : ℕ) := ∏ p ∈ indices 8, part n j p

theorem residualMass_pos (n j : ℕ) : 0 < residualMass n j :=
  prod_pos fun _ hp => pow_pos (mem_filter.mp hp).2.pos _

theorem residualMass_mul {n : ℕ} (hn : 8 ≤ n) (j : ℕ) :
    residualMass n j * sharedMass n j = mass n 8 := by
  rw [residualMass, sharedMass, ← prod_mul_distrib]
  exact prod_congr rfl fun p _ => shared_split hn j p

theorem row_product_seed {n i j k : ℕ} (hij : i ≤ j) (hj : j ≤ n/2) (hk : k ≤ i) :
    rowGcd n i j k * (∏ t ∈ range k, loss n i j t) = seed n i j := by
  induction k with
  | zero => simp [rowGcd, apex hij hj]
  | succ k ih =>
    rw [prod_range_succ, Nat.mul_comm _ (loss n i j k), ← Nat.mul_assoc,
      recover_loss hij hj hk]
    exact ih (by omega)

private def gap (t k : ℕ) := if k = t then 1 else t-k + (k-t)

private theorem gap_order {n p t k : ℕ} (hn : 8 ≤ n) (hp : p.Prime) (ht : t < 8)
    (h3 : p^3 ∣ n-t) (hd : top n 8 p ∣ n-t) (hk : k < 8) (hne : k ≠ t) :
    (n-k).factorization p = (gap t k).factorization p := by
  have hg : 0 < gap t k := by rw [gap, ite_eq_right hne]; omega
  have hu : gap t k < 8 := by rw [gap, ite_eq_right hne]; omega
  apply le_antisymm
  · let q := p^((n-k).factorization p)
    have ha : q ∣ n-k := Nat.ordProj_dvd _ _
    have hb : q ∣ n-t := (pow_dvd_pow p (show (n-k).factorization p ≤ depth n 8 p from
      le_sup (f := fun s => (n-s).factorization p) (mem_range.mpr hk))).trans hd
    apply (hp.pow_dvd_iff_le_factorization hg.ne').mp
    rw [gap, ite_eq_right hne, show t-k = n-k-(n-t) by omega, show k-t = n-t-(n-k) by omega]
    exact dvd_add (Nat.dvd_sub ha hb) (Nat.dvd_sub hb ha)
  let e := (gap t k).factorization p
  have ha : p^e ∣ gap t k := Nat.ordProj_dvd _ _
  have he : e ≤ 3 := (Nat.pow_le_pow_iff_right hp.one_lt).mp
    ((Nat.le_of_dvd hg ha).trans (hu.le.trans (Nat.pow_le_pow_left hp.two_le 3)))
  have hb := (pow_dvd_pow p he).trans h3
  apply (hp.pow_dvd_iff_le_factorization (by omega : n-k ≠ 0)).mp
  rcases lt_or_gt_of_ne hne with h|h
  · rw [show n-k = n-t + gap t k by rw [gap, ite_eq_right hne]; omega]
    exact dvd_add hb ha
  rw [show n-k = n-t - gap t k by rw [gap, ite_eq_right hne]; omega]
  exact Nat.dvd_sub hb ha

private theorem peak_support {n p t : ℕ} (hn : 8 ≤ n) (hp : p.Prime) (ht : t < 8)
    (h3 : p^3 ∣ n-t) (hd : top n 8 p ∣ n-t) :
    (n.descFactorial 8).factorization p =
      (∏ k ∈ range 8, gap t k).factorization p + depth n 8 p := by
  have hg : ∀ k ∈ range 8, gap t k ≠ 0 := by
    intro k _
    unfold gap
    split <;> omega
  have hf : ∀ k ∈ range 8, n-k ≠ 0 := by
    intro k hk
    have := mem_range.mp hk
    omega
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply hf,
    Nat.factorization_prod_apply hg]
  calc
    _ = ∑ k ∈ range 8, ((gap t k).factorization p + if k = t then depth n 8 p else 0) := by
      apply sum_congr rfl
      intro k hk
      by_cases he : k = t
      · subst k
        have hh : (n-t).factorization p = depth n 8 p := le_antisymm
          (le_sup (f := fun s => (n-s).factorization p) hk)
          ((hp.pow_dvd_iff_le_factorization (by omega : n-t ≠ 0)).mp hd)
        simp [gap, hh]
      rw [ite_eq_right he, Nat.add_zero]
      exact gap_order hn hp ht h3 hd (mem_range.mp hk) he
    _ = _ := by rw [sum_add_distrib]; simp [ht]

private theorem support_constant {p t : ℕ}
    (h : p = 2 ∧ t = 5 ∨ p = 3 ∧ t = 1 ∨ p = 5 ∧ t = 0 ∨ p = 7 ∧ t = 2) :
    (∏ k ∈ range 8, gap t k).factorization p = (720:ℕ).factorization p := by
  have a (q : ℕ) (hq : ¬q ∣ 3) :
      (240:ℕ).factorization q = (720:ℕ).factorization q := by
    rw [show (720:ℕ) = 240*3 by decide, Nat.factorization_mul (by decide) (by decide),
      add_apply, Nat.factorization_eq_zero_of_not_dvd hq, Nat.add_zero]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show (∏ k ∈ range 8, gap 5 k) = 240 by decide +kernel]
    exact a _ (by decide)
  · rw [show (∏ k ∈ range 8, gap 1 k) = 720 by decide +kernel]
  · rw [show (∏ k ∈ range 8, gap 0 k) = 720 * 7 by decide +kernel,
      Nat.factorization_mul (by decide) (by decide), add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5 ∣ 7), Nat.add_zero]
  rw [show (∏ k ∈ range 8, gap 2 k) = 240 by decide +kernel]
  exact a _ (by decide)

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)

include hij hj hbad hr

theorem seed_split5102 :
    seed n 8 j = rowGcd n 8 j 8 * binaryLoss j * residualMass n j := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := exact_losses hij hj hbad hr
  have ht (k : ℕ) (hk : k < 8) := loss_formula hij.le hj hk
  rw [← row_product_seed hij.le hj (le_refl 8), residualMass,
    show indices 8 = {2,3,5,7} by decide +kernel]
  simp only [prod_range_succ, prod_range_zero]
  rw [ht 0 (by decide), ht 1 (by decide), ht 2 (by decide), ht 3 (by decide),
    ht 4 (by decide), ht 5 (by decide), ht 6 (by decide), ht 7 (by decide),
    h0,h1,h2,h3,h4,h5,h6,h7]
  simp
  ring

theorem small_desc_order5102 {p : ℕ} (hp : p ∈ indices 8) :
    (n.descFactorial 8).factorization p =
      (720:ℕ).factorization p + depth n 8 p := by
  have hs := (slot_pack hij hj hbad).trans hr
  have h : p = 2 ∧ slot n p = 5 ∨ p = 3 ∧ slot n p = 1 ∨
      p = 5 ∧ slot n p = 0 ∨ p = 7 ∧ slot n p = 2 := by
    have hall : ∀ q ∈ indices 8, q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by decide +kernel
    rcases hall p hp with rfl|rfl|rfl|rfl
    · exact Or.inl ⟨rfl,congrArg (fun q => q.a) hs⟩
    · exact Or.inr (Or.inl ⟨rfl,congrArg (fun q => q.b) hs⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,congrArg (fun q => q.c) hs⟩))
    exact Or.inr (Or.inr (Or.inr ⟨rfl,congrArg (fun q => q.d) hs⟩))
  have h3 : p^3 ∣ n-slot n p := by
    have he : n % p^3 = slot n p := by
      rcases h with ⟨rfl,h2⟩|⟨rfl,h3⟩|⟨rfl,h5⟩|⟨rfl,h7⟩
      · exact (show n % 2^3 = 5 from congrArg (fun q => q.a) hr).trans h2.symm
      · exact (show n % 3^3 = 1 from congrArg (fun q => q.b) hr).trans h3.symm
      · exact (show n % 5^3 = 0 from congrArg (fun q => q.c) hr).trans h5.symm
      exact (show n % 7^3 = 2 from congrArg (fun q => q.d) hr).trans h7.symm
    rw [← he]
    exact Nat.dvd_sub_mod n
  rw [peak_support (by omega : 8 ≤ n) (mem_filter.mp hp).2 (slot_lt n p) h3
    (slot_dvd n p), support_constant h]

theorem scaled_seed_gcd5102 {a : ℕ} (ha : a ∣ Nat.factorial 8) :
    Nat.gcd (a * n.choose j) (n.descFactorial 8) =
      Nat.gcd (a * n.choose j) (720 * mass n 8) := by
  have hc := mul_ne_zero (Nat.pos_of_dvd_of_pos ha (Nat.factorial_pos 8)).ne'
    (Nat.choose_pos (by omega : j ≤ n)).ne'
  have hd := (Nat.descFactorial_pos.mpr (by omega : 8 ≤ n)).ne'
  have hm := (mass_pos n 8).ne'
  have hw : 720 * mass n 8 ≠ 0 := mul_ne_zero (by decide) hm
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc)).ne'
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc)).ne'
  intro p
  have he : (720 * mass n 8).factorization p =
      (720:ℕ).factorization p + (if p ∈ indices 8 then depth n 8 p else 0) := by
    rw [Nat.factorization_mul (by decide) hm, add_apply]
    unfold mass top
    rw [E699Whole.prime_product_factorization (indices 8) (fun _ h => (mem_filter.mp h).2)]
  by_cases hp : p ∈ indices 8
  · rw [Nat.factorization_gcd hc hd, Nat.factorization_gcd hc hw,
      Finsupp.inf_apply, Finsupp.inf_apply, he, ite_eq_left hp,
      small_desc_order5102 hij hj hbad hr hp]
  by_cases hpr : p.Prime
  · have h8 : 8 ≤ p := by simpa [indices,hpr] using hp
    have hnf : ¬p ∣ Nat.factorial 8 := by
      intro hf
      have := hpr.dvd_factorial.mp hf
      have hne : p ≠ 8 := by rintro rfl; exact absurd hpr (by decide)
      omega
    have hn : ¬p ∣ Nat.gcd (a * n.choose j) (n.descFactorial 8) := by
      intro hh
      have hl := hh.trans (Nat.gcd_dvd_left _ _)
      have hu := hh.trans (Nat.gcd_dvd_right _ _)
      rw [Nat.descFactorial_eq_factorial_mul_choose] at hu
      exact hbad ⟨p,hpr,h8,Nat.dvd_gcd ((hpr.dvd_mul.mp hu).resolve_left hnf)
        ((hpr.dvd_mul.mp hl).resolve_left (fun h => hnf (h.trans ha)))⟩
    have h720 : ¬p ∣ 720 := fun hu =>
      (show ¬p ≤ 6 by omega) (hpr.dvd_factorial.mp (show p ∣ Nat.factorial 6 from hu))
    rw [Nat.factorization_eq_zero_of_not_dvd hn, Nat.factorization_gcd hc hw,
      Finsupp.inf_apply, he, ite_eq_right hp, Nat.factorization_eq_zero_of_not_dvd h720]
    simp
  rw [Nat.factorization_eq_zero_of_not_prime _ hpr, Nat.factorization_eq_zero_of_not_prime _ hpr]

theorem seed_gcd5102 :
    seed n 8 j = Nat.gcd (n.choose j) (720 * mass n 8) := by
  simpa only [seed, one_mul] using scaled_seed_gcd5102 hij hj hbad hr (one_dvd _)

theorem binomial_gcd5102 :
    56 * Nat.gcd (n.choose 8) (n.choose j) = Nat.gcd (56 * n.choose j) (mass n 8) := by
  have he := scaled_seed_gcd5102 hij hj hbad hr (dvd_refl _)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.gcd_mul_left,
    Nat.gcd_comm (n.choose j), show Nat.factorial 8 = 720 * 56 by decide,
    Nat.mul_assoc, Nat.mul_assoc, Nat.gcd_mul_left] at he
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 720) he

theorem last_content_gcd5102 :
    rowGcd n 8 j 8 * binaryLoss j =
      Nat.gcd (n.choose j / residualMass n j) (720 * sharedMass n j) := by
  have ht := seed_split5102 hij hj hbad hr
  have hd : residualMass n j ∣ n.choose j := by
    apply dvd_trans _ (Nat.gcd_dvd_left _ (n.descFactorial 8))
    change residualMass n j ∣ seed n 8 j
    rw [ht]
    exact dvd_mul_left _ _
  apply Nat.eq_of_mul_eq_mul_right (residualMass_pos n j)
  rw [← ht, ← Nat.gcd_mul_right, Nat.div_mul_cancel hd, Nat.mul_assoc,
    Nat.mul_comm (sharedMass n j), residualMass_mul (by omega : 8 ≤ n),
    seed_gcd5102 hij hj hbad hr]

theorem last_content5102 :
    rowGcd n 8 j 8 * binaryLoss j ∣ 720 * sharedMass n j := by
  rw [last_content_gcd5102 hij hj hbad hr]
  exact Nat.gcd_dvd_right _ _

end Erdos699.PascalBlock
