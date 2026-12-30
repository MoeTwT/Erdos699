module

public import Mathlib

/-! # The Nekocafe theorem on second digits of a common product

Bases may be composite. The image of the digit map counts repeated values once.
-/

@[expose] public section
namespace Erdos699.Nekocafe
open Finset
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {S : Finset ℕ} {q d : ℕ → ℕ} {M A Q H D : ℕ}

/-- Exact weights from any positive common multiple of the digits. -/
theorem weighted (hr : 2 ≤ S.card) (hm : M = ∏ i ∈ S, q i)
    (hp : Set.Pairwise (↑S) (fun i j => Nat.Coprime (q i) (q j)))
    (ha : Nat.Coprime A M) (hpos : 0 < Q) (hQ : ∀ i ∈ S, Q ≤ q i)
    (hd : ∀ i ∈ S, d i = (A * (M / q i)) % q i)
    (hD : 0 < D) (w : ℕ → ℕ) (hw : ∀ i ∈ S, w i * d i = D) :
    Nat.gcd A D * Q < A * ∑ i ∈ S, w i := by
  let f := fun i => w i * (A * (M / q i))
  let T := ∑ i ∈ S, f i
  have hdiv (i : ℕ) (hi : i ∈ S) : q i ∣ M := by rw [hm]; exact dvd_prod_of_mem q hi
  have he : T ≡ D [MOD M] := by
    have hcast : (M : ℤ) = ∏ i ∈ S, (q i : ℤ) := by rw [← Nat.cast_prod, hm]
    rw [Nat.modEq_iff_dvd, hcast]
    refine prod_dvd_of_coprime (fun i hi j hj hij => (hp hi hj hij).isCoprime) ?_
    intro i hi
    apply Nat.modEq_iff_dvd.mp
    have ht : f i ≡ D [MOD q i] := by
      rw [← hw i hi, hd i hi]
      exact (Nat.mod_modEq _ _).symm.mul_left (w i)
    have hrest : (∑ j ∈ S.erase i, f j) ≡ 0 [MOD q i] := by
      apply Nat.modEq_zero_iff_dvd.mpr
      refine dvd_sum fun j hj => ?_
      obtain ⟨hne,hjs⟩ := mem_erase.mp hj
      have hjd : q i ∣ M / q j := by
        apply (hp hi hjs hne.symm).dvd_of_dvd_mul_left
        rw [Nat.mul_div_cancel' (hdiv j hjs)]
        exact hdiv i hi
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hjd _) _
    rw [show T = f i + ∑ j ∈ S.erase i, f j from (add_sum_erase _ _ hi).symm]
    simpa only [Nat.add_zero] using ht.add hrest
  have hlt : D < T := by
    calc
      D < 2 * D := by omega
      _ ≤ S.card * D := Nat.mul_le_mul_right D hr
      _ = ∑ _i ∈ S, D := by rw [sum_const, smul_eq_mul]
      _ ≤ T := by
        apply sum_le_sum
        intro i hi
        rw [← hw i hi, hd i hi]
        exact Nat.mul_le_mul_left _ (Nat.mod_le _ _)
  let g := Nat.gcd A D
  have hg : g ∣ T := dvd_sum fun i _ =>
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left A D) _) _
  have hgm : g * M ∣ T - D :=
    (ha.of_dvd_left (Nat.gcd_dvd_left A D)).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_sub hg (Nat.gcd_dvd_right A D)) ((Nat.modEq_iff_dvd' hlt.le).mp he.symm)
  have hl := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hgm
  have hbig : g * M < T := by omega
  apply Nat.lt_of_mul_lt_mul_right (a := M)
  calc
    g * Q * M = Q * (g * M) := by ac_rfl
    _ < Q * T := Nat.mul_lt_mul_of_pos_left hbig hpos
    _ ≤ _ := by
      unfold T
      rw [mul_sum, mul_sum, sum_mul]
      apply sum_le_sum
      intro i hi
      calc
        Q * f i = A * w i * (Q * (M / q i)) := by unfold f; ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (hQ i hi)).trans
          (Nat.mul_div_le M (q i)))

/-- Bound a product of distinct positive integers by a falling factorial. -/
theorem product_bound (U : Finset ℕ) (h : ∀ x ∈ U, 0 < x ∧ x ≤ H) :
    (∏ x ∈ U, x) ≤ H.descFactorial U.card := by
  induction H generalizing U with
  | zero =>
    have he : U = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      have := h x hx
      omega
    simp [he]
  | succ H ih =>
    rcases U.eq_empty_or_nonempty with he|hne
    · simp [he]
    let a := U.max' hne
    have ha : a ∈ U := max'_mem U hne
    have hr : ∀ x ∈ U.erase a, 0 < x ∧ x ≤ H := by
      intro x hx
      obtain ⟨hne',hx'⟩ := mem_erase.mp hx
      have hxa : x ≤ a := le_max' U x hx'
      have := (h a ha).2
      exact ⟨(h x hx').1, by omega⟩
    have hc : U.card = (U.erase a).card + 1 := (card_erase_add_one ha).symm
    rw [hc, Nat.succ_descFactorial_succ, ← mul_prod_erase U _ ha]
    exact Nat.mul_le_mul (h a ha).2 (ih _ hr)

/-- Nekocafe's second-digit bound, with the product over distinct values. -/
theorem nekocafe (hr : 2 ≤ S.card) (hm : M = ∏ i ∈ S, q i)
    (hp : Set.Pairwise (↑S) (fun i j => Nat.Coprime (q i) (q j)))
    (ha : Nat.Coprime A M) (hQ : 1 < Q) (hmin : ∀ i ∈ S, Q ≤ q i)
    (hd : ∀ i ∈ S, d i = (A * (M / q i)) % q i) (hh : ∀ i ∈ S, d i ≤ H) :
    Nat.gcd A (∏ x ∈ S.image d, x) * Q <
      A * S.card * H.descFactorial ((S.image d).card - 1) := by
  let U := S.image d
  have hU : ∀ x ∈ U, 0 < x ∧ x ≤ H := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    refine ⟨?_, hh i hi⟩
    have hqi := hQ.trans_le (hmin i hi)
    have hmul : q i * ∏ j ∈ S.erase i, q j = M := (mul_prod_erase S q hi).trans hm.symm
    have hco : Nat.Coprime (q i) (M / q i) := by
      rw [← Nat.eq_div_of_mul_eq_right (by omega : q i ≠ 0) hmul]
      exact Nat.Coprime.prod_right fun j hj =>
        hp hi (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
    have hca := ha.symm.of_dvd_left (show q i ∣ M from ⟨_,hmul.symm⟩)
    rw [hd i hi]
    exact Nat.pos_of_ne_zero fun hz =>
      hqi.ne' ((hca.mul_right hco).eq_one_of_dvd (Nat.dvd_of_mod_eq_zero hz))
  let w := fun i => ∏ x ∈ U.erase (d i), x
  have hw (i : ℕ) (hi : i ∈ S) : w i * d i = ∏ x ∈ U, x :=
    prod_erase_mul U id (mem_image_of_mem d hi)
  have hD : 0 < ∏ x ∈ U, x := prod_pos fun x hx => (hU x hx).1
  refine (weighted hr hm hp ha (by omega : 0 < Q) hmin hd hD w hw).trans_le ?_
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i hi
  have hb := product_bound (U.erase (d i)) (fun x hx => hU x (mem_of_mem_erase hx))
  rw [card_erase_of_mem (show d i ∈ U from mem_image_of_mem d hi)] at hb
  exact hb

end Erdos699.Nekocafe
