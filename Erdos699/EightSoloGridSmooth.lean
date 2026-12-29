module

public import Erdos699.EightSoloGridJetApply
public import Erdos699.EightSoloCurveTall
public import Erdos699.EightSoloFour
public import Erdos699.EightSoloInput

/-!
# Quantitative bounds at smooth and double quartic points

On the three placements a fourth large mark on some row rules out
the zero value of the auxiliary quartic. Thus the full thirteenth
power of the gcd at a smooth point, or the seventh power at a double
point, is paid by a degree-four value.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm.SoloGrid.Contact
open Finset Quartic025 ShortSpan

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

variable {n j t s : ℕ}

private theorem height_constant {a : ℕ} (ha : 0 < a) (he : 8 ≤ a^3) :
    a^19570 * 8^4 ≤ a^50000 := by
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 4)).trans ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right ha (by decide)

theorem contact_bound {l k r : ℕ} (room : Room l k) (hr' : r < 5)
    (hk' : l+r ≤ k) (hk5 : 5 ≤ k) (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hl : ∀ t : ℕ, t < 12 → ∀ s : ℕ, s < 12 → (P.val t s).natAbs ≤ 2^145)
    (hp : P.val n j = 0) (ht : t < 8) (hs : s ≤ t)
    (ho : ExactOrder (coeff (translate P t s)) r) :
    (Nat.gcd (n-t) (j-s))^k ≤ 2^19570 * n^4 := by
  have hv : ∀ i, ((translate P t s).vector i).natAbs ≤ 2^200 := by
    apply Poly.vector_bound
    intro x hx y hy
    rw [translate_val,← Nat.cast_add,← Nat.cast_add]
    exact hl _ (by omega) _ (by omega)
  obtain ⟨Q,hk,hne,hb,hd⟩ := auxiliary_order room hr' hk' hk5 P t s hv ho
  have hnz : Q.val n j ≠ 0 := by
    apply Q.no_tall_zero hij hj hbad hr (Solo.four_large hij hj hbad hr) hne hk
    intro u hu v hv'
    exact (hb u v 8 (by decide) (by omega) (by omega)).trans
      (height_constant (by decide : 0 < 2) (by decide))
  let q := Nat.gcd (n-t) (j-s)
  have hq : (q:ℤ)^k ∣ Q.val n j := by
    apply hd _ _ _ _ _ hp
    · rw [← Nat.cast_sub (by omega : t ≤ n)]
      exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    rw [← Nat.cast_sub (by omega : s ≤ j)]
    exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hq' := Int.natAbs_dvd_natAbs.mpr hq
  rw [Int.natAbs_pow,Int.natAbs_natCast] at hq'
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) hq').trans (hb n j n (by omega) (by omega) (by omega))

theorem smooth_bound (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hl : ∀ t : ℕ, t < 12 → ∀ s : ℕ, s < 12 → (P.val t s).natAbs ≤ 2^145)
    (hp : P.val n j = 0) (ht : t < 8) (hs : s ≤ t)
    (h0 : P.val t s = 0) (hg : (translate P t s).d ≠ 0 ∨ (translate P t s).y ≠ 0) :
    (Nat.gcd (n-t) (j-s))^13 ≤ 2^19570 * n^4 :=
  contact_bound smooth_room (by decide) (by decide) (by decide) P hij hj hbad hr hl hp ht hs
    (smooth_order P t s h0 hg)

theorem double_bound (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hl : ∀ t : ℕ, t < 12 → ∀ s : ℕ, s < 12 → (P.val t s).natAbs ≤ 2^145)
    (hp : P.val n j = 0) (ht : t < 8) (hs : s ≤ t)
    (h0 : P.val t s = 0) (hd : (translate P t s).d = 0) (hy : (translate P t s).y = 0)
    (hg : (translate P t s).c ≠ 0 ∨ (translate P t s).x ≠ 0 ∨ (translate P t s).u ≠ 0) :
    (Nat.gcd (n-t) (j-s))^7 ≤ 2^19570 * n^4 :=
  contact_bound double_room (by decide) (by decide) (by decide) P hij hj hbad hr hl hp ht hs
    (double_order P t s h0 hd hy hg)

private theorem arithmetic {a d k e : ℕ} (hk : k ≠ 0) (he : 4000200 ≤ e*k) (ha : 1 < a) (hn : a^100000000 ≤ n)
    (hd : d^k ≤ a^19570*n^4) : d^1000000 < n^e := by
  have hn' : 0 < n := (pow_pos (by omega : 0 < a) _).trans_le hn
  have hs : (a^19570)^5000 < n := by
    rw [← pow_mul]
    exact (Nat.pow_lt_pow_right ha (by decide : 19570*5000 < 100000000)).trans_le hn
  have hc : (a^19570)^1000000 < n^200 := by
    rw [show 1000000 = 5000*200 by decide,pow_mul]
    exact Nat.pow_lt_pow_left hs (by decide : 200 ≠ 0)
  apply (Nat.pow_lt_pow_iff_left hk).mp
  rw [← pow_mul, Nat.mul_comm 1000000, pow_mul]
  apply (Nat.pow_le_pow_left hd 1000000).trans_lt
  rw [mul_pow]
  refine (Nat.mul_lt_mul_of_pos_right hc (pow_pos (pow_pos hn' 4) 1000000)).trans_le ?_
  rw [← pow_mul, ← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right hn' he

theorem smooth_power (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hl : ∀ t : ℕ, t < 12 → ∀ s : ℕ, s < 12 → (P.val t s).natAbs ≤ 2^145)
    (hp : P.val n j = 0) (ht : t < 8) (hs : s ≤ t)
    (h0 : P.val t s = 0) (hg : (translate P t s).d ≠ 0 ∨ (translate P t s).y ≠ 0) :
    (Nat.gcd (n-t) (j-s))^1000000 < n^307708 :=
  arithmetic (k:=13) (by decide) (by decide) (by decide : 1 < 2) (large hij hj hbad)
    (smooth_bound P hij hj hbad hr hl hp ht hs h0 hg)

theorem double_power (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hl : ∀ t : ℕ, t < 12 → ∀ s : ℕ, s < 12 → (P.val t s).natAbs ≤ 2^145)
    (hp : P.val n j = 0) (ht : t < 8) (hs : s ≤ t)
    (h0 : P.val t s = 0) (hd : (translate P t s).d = 0) (hy : (translate P t s).y = 0)
    (hg : (translate P t s).c ≠ 0 ∨ (translate P t s).x ≠ 0 ∨ (translate P t s).u ≠ 0) :
    (Nat.gcd (n-t) (j-s))^1000000 < n^571458 :=
  arithmetic (k:=7) (by decide) (by decide) (by decide : 1 < 2) (large hij hj hbad)
    (double_bound P hij hj hbad hr hl hp ht hs h0 hd hy hg)

end Erdos699.Peaks.Eight.JointForm.SoloGrid.Contact
