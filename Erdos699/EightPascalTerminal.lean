module

public import Erdos699.EightPascalCover

/-! # Exact common factor of the nine products of axis remainders

At each cut the product, after the binary correction, is divisible
by 720 times the shared mass. The quotient divides the corresponding
primitive Pascal entry. Primitivity makes the common factor exact.
-/

@[expose] public section
namespace Erdos699.PascalBlock
open Finset Peaks Peaks.Slots Peaks.Eight Peaks.Eight.Residual
set_option Elab.async false
set_option maxHeartbeats 2400000

private theorem extract {N M F U X G : ℕ} (hM : 0 < M) (hF : 0 < F)
    (h : N * X = F * M * U) (hd : M * G ∣ N) (hf : N ∣ F * (M * G))
    (hc : G.Coprime F) : G ∣ U ∧ U ∣ G * X := by
  constructor
  · apply hc.dvd_of_dvd_mul_left
    apply (Nat.mul_dvd_mul_iff_left hM).mp
    rw [← Nat.mul_assoc, Nat.mul_comm M F, ← h]
    exact hd.trans (dvd_mul_right _ _)
  obtain ⟨q,hq⟩ := hf
  refine ⟨q,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hF hM)
  calc
    _ = (F * (M * G)) * X := by ring
    _ = (N * X) * q := by rw [hq]; ring
    _ = _ := by rw [h]; ring

variable {n j a : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)

include hij hj

theorem front8_coprime (ha : a ≤ 8) :
    Nat.Coprime (720 * sharedMass n j) (front8 n j a) := by
  apply Nat.coprime_of_dvd
  intro p hp hd hf
  have hp8 := front8_large hij hj ha hp hf
  rcases hp.dvd_mul.mp hd with h|h
  · have := hp.dvd_factorial.mp (show p ∣ Nat.factorial 6 from h)
    omega
  obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  have hpq' := hp.dvd_of_dvd_pow hpq
  have ht := mem_range.mp (mem_filter.mp hq).1
  have := Nat.le_of_dvd (mem_filter.mp hq).2.pos hpq'
  omega

include hbad hr

theorem row_product5102 :
    rowProduct n j 8 * (binaryLoss j * residualMass n j) = n.descFactorial 8 := by
  have hl : binaryLoss j * residualMass n j = ∏ t ∈ range 8, loss n 8 j t := by
    apply Nat.eq_of_mul_eq_mul_left (rowGcd_pos hij.le hj (le_refl 8))
    rw [← Nat.mul_assoc, ← seed_split5102 hij hj hbad hr, row_product_seed hij.le hj (le_refl 8)]
  rw [hl, rowProduct, ← prod_mul_distrib, Nat.descFactorial_eq_prod_range]
  exact prod_congr rfl fun _ ht => common_times_loss hij.le hj (mem_range.mp ht)

theorem terminal_sandwich (ha : a ≤ 8) :
    720 * sharedMass n j ∣ binaryLoss j * rest8 n j a ∧
    binaryLoss j * rest8 n j a ∣ 720 * sharedMass n j * prim n 8 j 8 a := by
  have hs : residualMass n j * (720 * sharedMass n j) = 720 * mass n 8 := by
    rw [Nat.mul_left_comm, residualMass_mul (by omega : 8 ≤ n)]
  apply extract (residualMass_pos n j) (front8_pos hij hj ha)
    (N := n.descFactorial 8) _ _ _ (front8_coprime hij hj ha)
  · rw [← row_product5102 hij hj hbad hr]
    have hf : front8 n j a * rest8 n j a = rowProduct n j 8 * prim n 8 j 8 a := by
      rw [front8, rest8, Nat.mul_mul_mul_comm (axisFront n j a), axis_split, axis_split,
        primitive_formula hij.le hj (le_refl 8) ha]
    calc
      _ = rowProduct n j 8 * prim n 8 j 8 a * (binaryLoss j * residualMass n j) := by ring
      _ = _ := by rw [← hf]; ring
  · rw [hs]
    exact stock_dvd_desc hij hj hbad hr
  rw [hs]
  exact desc_dvd_front hij hj hbad hr a

theorem terminal_gcd :
    binaryLoss j * (range 9).gcd (rest8 n j) = 720 * sharedMass n j := by
  have he : (range 9).gcd (fun a => binaryLoss j * rest8 n j a) =
      binaryLoss j * (range 9).gcd (rest8 n j) := by rw [Finset.gcd_mul_left]; simp
  rw [← he]
  apply Nat.dvd_antisymm
  · have h : (range 9).gcd (fun a => 720 * sharedMass n j * prim n 8 j 8 a) =
        720 * sharedMass n j := by
      rw [Finset.gcd_mul_left, prim_gcd hij.le hj (le_refl 8), Nat.mul_one]
      simp
    conv => rhs; rw [← h]
    apply Finset.dvd_gcd
    intro a ha
    exact (Finset.gcd_dvd ha).trans
      (terminal_sandwich hij hj hbad hr (Nat.le_of_lt_succ (mem_range.mp ha))).2
  apply Finset.dvd_gcd
  exact fun _ ha => (terminal_sandwich hij hj hbad hr (Nat.le_of_lt_succ (mem_range.mp ha))).1

end Erdos699.PascalBlock
