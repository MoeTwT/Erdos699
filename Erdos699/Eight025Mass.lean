module

public import Erdos699.Eight025Residual
public import Erdos699.EightResidualSlots

/-!
# A simultaneous lower bound on the four remaining prime powers

The product still divides the second binomial coefficient. In the eighth
column the first three binary levels and the first level at seven need
not carry. This costs only the factor 56.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Residual
open Slots Nine ShortSpan ShortSpan.Three

set_option Elab.async false
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1000000000

def four (n j : ℕ) := part n j 2 * part n j 3 * part n j 5 * part n j 7

def score (n j : ℕ) := vector n j (slot n)

def total025 (w : Quad) : ℕ :=
  if w = ⟨2,0,1,5⟩ then 2754000 else if w = ⟨5,1,0,2⟩ then 2744000 else 2726000

theorem score_profile {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    ThreeBounds (score n j) ∧ Profile (table (residues n 3)) (score n j) := by
  rw [← slot_pack hij hj hbad] at hr ⊢
  exact profile025 hij hj hbad (slot_lt n) (slot_dvd n) hr

theorem score_sum {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    total025 (residues n 3) ≤ (score n j).sum := by
  have h := (score_profile hij hj hbad hr).2 ⟨true,true,true,true⟩
  simp only [Mark.part, Bool.toNat_true, one_mul] at h
  rcases hr with r|r|r <;> rw [r] at h ⊢ <;> exact h

theorem part_lower {n j p : ℕ} (h : 0 < effective n j (slot n p) p) :
    n^effective n j (slot n p) p < part n j p ^ 1000000 := by
  apply Nat.pow_lt_of_lt_clog
  unfold part
  unfold effective at *
  omega

theorem four_lower_score {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    n^(score n j).sum < four n j ^ 1000000 := by
  obtain ⟨ha,hb,hc,hd,-⟩ := (score_profile hij hj hbad hr).1
  unfold four
  rw [mul_pow,mul_pow,mul_pow]
  simp only [Quad.sum, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (part_lower (p:=2) ((by decide : 0 < 590000).trans_le ha))
      (part_lower (p:=3) ((by decide : 0 < 599000).trans_le hb)))
    (part_lower (p:=5) ((by decide : 0 < 553000).trans_le hc)))
    (part_lower (p:=7) ((by decide : 0 < 522000).trans_le hd))

theorem four_dvd {n j z : ℕ} (h2 : part n j 2 ∣ z) (h3 : part n j 3 ∣ z)
    (h5 : part n j 5 ∣ z) (h7 : part n j 7 ∣ z) : four n j ∣ z := by
  have hc {p q : ℕ} (h : p.Coprime q) : (part n j p).Coprime (part n j q) := h.pow _ _
  have h23 := (hc (by decide : Nat.Coprime 2 3)).mul_dvd_of_dvd_of_dvd h2 h3
  have h235 := (Nat.coprime_mul_iff_left.mpr
    ⟨hc (by decide : Nat.Coprime 2 5),hc (by decide : Nat.Coprime 3 5)⟩).mul_dvd_of_dvd_of_dvd h23 h5
  exact (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
    ⟨hc (by decide : Nat.Coprime 2 7),hc (by decide : Nat.Coprime 3 7)⟩,
    hc (by decide : Nat.Coprime 5 7)⟩).mul_dvd_of_dvd_of_dvd h235 h7

theorem four_dvd_choose {n j : ℕ} (hn : 8 ≤ n) (hj : j ≤ n) : four n j ∣ n.choose j := by
  have step (p : ℕ) (hp : p.Prime) : part n j p ∣ n.choose j :=
    residual_dvd_choose hp hj ((slot_lt _ _).trans_le hn) (slot_dvd n p)
  exact four_dvd (step 2 (by decide)) (step 3 (by decide)) (step 5 (by decide)) (step 7 (by decide))

theorem four_dvd_gcd8 {n j : ℕ} (hn : 8 ≤ n) (hj : j ≤ n)
    (hr : Three.placement (Quad.pack (slot n))) :
    four n j ∣ 56 * Nat.gcd (n.choose 8) (n.choose j) := by
  have h3 : slot n 3 < 2 := by
    rcases hr with h|h|h <;> rw [show slot n 3 = _ from congrArg Quad.b h] <;> decide
  have h5 : slot n 5 < 3 := by
    rcases hr with h|h|h <;> rw [show slot n 5 = _ from congrArg Quad.c h] <;> decide
  apply four_dvd
  · exact (residual_dvd_gcd_above (by decide : Nat.Prime 2) hj (slot_lt n 2) hn
      (slot_dvd n 2) (by decide : 8 < 2^(3+1))).trans (Nat.mul_dvd_mul (by decide) (dvd_refl _))
  · refine (residual_dvd_gcd (b:=0) (by decide : Nat.Prime 3) hj (slot_lt n 3) hn
      (slot_dvd n 3) ?_).trans (Nat.mul_dvd_mul (by decide) (dvd_refl _))
    intro r hr hq
    have hr2 : r < 2 := lt_of_not_ge fun h =>
      (show 8 < 3^2 by decide).not_ge ((Nat.pow_le_pow_right (by decide) h).trans hq)
    rw [show r = 1 by omega]
    omega
  · refine (residual_dvd_gcd (b:=0) (by decide : Nat.Prime 5) hj (slot_lt n 5) hn
      (slot_dvd n 5) ?_).trans (Nat.mul_dvd_mul (by decide) (dvd_refl _))
    intro r hr hq
    have hr2 : r < 2 := lt_of_not_ge fun h =>
      (show 8 < 5^2 by decide).not_ge ((Nat.pow_le_pow_right (by decide) h).trans hq)
    rw [show r = 1 by omega]
    omega
  exact (residual_dvd_gcd_above (by decide : Nat.Prime 7) hj (slot_lt n 7) hn
    (slot_dvd n 7) (by decide : 8 < 7^(1+1))).trans (Nat.mul_dvd_mul (by decide) (dvd_refl _))

theorem gcd8_score {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    n^(score n j).sum < (56 * Nat.gcd (n.choose 8) (n.choose j))^1000000 := by
  have hl := four_lower_score hij hj hbad hr
  rw [← slot_pack hij hj hbad] at hr
  have hn : 8 ≤ n := by omega
  have hg := Nat.gcd_pos_of_pos_left (n.choose j) (Nat.choose_pos hn)
  exact hl.trans_le (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.mul_pos (by decide) hg)
    (four_dvd_gcd8 hn (by omega) hr)) _)

theorem gcd8_lower {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    n^total025 (residues n 3) < (56 * Nat.gcd (n.choose 8) (n.choose j))^1000000 :=
  (Nat.pow_le_pow_right (by omega : 0 < n) (score_sum hij hj hbad hr)).trans_lt
    (gcd8_score hij hj hbad hr)

end Erdos699.Peaks.Eight.Residual
