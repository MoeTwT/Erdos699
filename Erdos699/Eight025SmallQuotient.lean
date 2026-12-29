module

public import Erdos699.Eight025NoCubic
import Mathlib.Tactic.Ring

/-!
# Bounding the restriction of a cubic quotient on the missing line

Away from a line factor, division only reduces the absolute value at
integer points. On the line a fourth finite difference recovers the
missing value from its next four neighbours.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025.SmallPoly
set_option Elab.async false
set_option maxHeartbeats 1200000

private theorem difference (P : SmallPoly) (x y : ℤ) :
    P.val x y = 4*P.val x (y+1) - 6*P.val x (y+2) +
      4*P.val x (y+3) - P.val x (y+4) := by
  unfold val
  ring

theorem quotient_bound (P : SmallPoly) (c d : ℤ)
    (h : ∀ t : ℕ, t < 8 → ∀ s : ℕ, s < 12 →
      (((s:ℤ)-(c*t+d))*P.val t s).natAbs ≤ 2^145) :
    ∀ t : ℕ, t < 8 → ∀ s : ℕ, s < 8 → (P.val t s).natAbs ≤ 2^150 := by
  intro t ht s hs
  have off (u : ℕ) (hu : u < 12) (hne : (u:ℤ) ≠ c*t+d) : (P.val t u).natAbs ≤ 2^145 := by
    have h1 := h t ht u hu
    rw [Int.natAbs_mul] at h1
    exact (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne))).trans h1
  by_cases he : (s:ℤ) = c*t+d
  · have next (i : ℕ) (hi : 0 < i) (hi' : i ≤ 4) :
        (P.val t ((s:ℤ)+i)).natAbs ≤ 2^145 := by
      rw [← Nat.cast_add]
      exact off _ (by omega) (by omega)
    have h1 := next 1 (by decide) (by decide)
    have h2 := next 2 (by decide) (by decide)
    have h3 := next 3 (by decide) (by decide)
    have h4 := next 4 (by decide) (by decide)
    simp only [Nat.cast_one,Nat.cast_ofNat] at h1 h2 h3 h4
    rw [difference P (t:ℤ) (s:ℤ)]
    omega
  exact (off s (by omega) he).trans (by decide)

private def transpose (P : SmallPoly) : SmallPoly :=
  ⟨P.v,P.r,P.w,P.p,P.s,P.x,P.k,P.q,P.u,P.y⟩

private theorem transpose_val (P : SmallPoly) (x y : ℤ) :
    P.transpose.val x y = P.val y x := by
  unfold transpose val
  dsimp only
  ring

theorem row_quotient_bound (P : SmallPoly) (d : ℤ)
    (h : ∀ t : ℕ, t < 12 → ∀ s : ℕ, s < 8 →
      (((t:ℤ)-d)*P.val t s).natAbs ≤ 2^145) :
    ∀ t : ℕ, t < 8 → ∀ s : ℕ, s ≤ t → (P.val t s).natAbs ≤ 2^150 := by
  intro t ht s hs
  rw [← transpose_val]
  apply P.transpose.quotient_bound 0 d _ s (by omega) t ht
  intro a ha b hb
  rw [transpose_val,zero_mul,zero_add]
  exact h b hb a ha

end Erdos699.Peaks.Eight.Cubic025.SmallPoly
