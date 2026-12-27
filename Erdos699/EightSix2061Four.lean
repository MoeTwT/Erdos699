module

public import Erdos699.EightProductTree
import Mathlib.Tactic.Ring

/-!
# The 22 four-pole inequalities used at 2061

The three coordinates are in millionths. The integer expression for the
quadratic maximum uses scale 10^13 and rounds upward. This module verifies
the numerical implications of a lower bound on that expression.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Six2061
open Nine Nine.Combine

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- The ceiling of the maximum of x s − t s² for 0 ≤ s ≤ 1. -/
def peak (x t : ℕ) : ℕ :=
  if 2*t ≤ x then x-t else (x*x + 4*t - 1) / (4*t)

theorem peak_mono {x y t : ℕ} (ht : 0 < t) (h : x ≤ y) : peak x t ≤ peak y t := by
  unfold peak
  split
  next hx =>
    rw [ite_eq_left (hx.trans h)]
    exact Nat.sub_le_sub_right h _
  next hx =>
    split
    next hy =>
      apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 4*t)).2
      have hsq := Nat.mul_self_le_mul_self (show x ≤ 2*t by omega)
      have hmul := Nat.mul_le_mul_right (4*t) (show t+1 ≤ y-t+1 by omega)
      rw [show (2*t)*(2*t) = 4*t*t by ring] at hsq
      rw [show (t+1)*(4*t) = 4*t*t + 4*t by ring] at hmul
      exact lt_of_lt_of_le (by omega) hmul
    next =>
      exact Nat.div_le_div_right (Nat.sub_le_sub_right
        (Nat.add_le_add_right (Nat.mul_self_le_mul_self h) _) _)

def price (a b d : ℕ) : ℕ :=
  let V := 4845 * 693147181
  let T := 432 * 693147180
  V - T + peak (5155 * 2079441543 + 2*T - V - 12185000*a) (4*T) +
    peak (4969 * 2197224578 - 12185000*b) (432 * 2197224577) +
    peak (4908 * 1945910150 - 12185000*d) (432 * 1945910149)

theorem price_anti {a b d a' b' d' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hd : d ≤ d') :
    price a' b' d' ≤ price a b d := by
  unfold price
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
    (peak_mono (by decide) (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ ha) _)))
    (peak_mono (by decide) (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hb) _)))
    (peak_mono (by decide) (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hd) _))

def corners : List Quad := [
  ⟨577311,867000,0,735000⟩,
  ⟨579511,846000,0,750000⟩,
  ⟨592570,866500,0,722000⟩,
  ⟨600936,847500,0,727500⟩,
  ⟨608108,908000,0,708000⟩,
  ⟨615111,855000,0,715500⟩,
  ⟨619315,924000,0,704000⟩,
  ⟨623832,868500,0,707000⟩,
  ⟨638117,852000,0,711000⟩,
  ⟨641725,848500,0,712500⟩,
  ⟨642625,847500,0,713000⟩,
  ⟨642725,853900,0,709450⟩,
  ⟨643731,849000,0,712000⟩,
  ⟨643777,846500,0,713500⟩,
  ⟨648150,854000,0,709000⟩,
  ⟨648259,853000,0,709500⟩,
  ⟨648364,855000,0,708500⟩,
  ⟨648602,855500,0,708250⟩,
  ⟨648711,852000,0,710000⟩,
  ⟨648946,856000,0,708000⟩,
  ⟨649635,851000,0,710500⟩,
  ⟨651717,850000,0,711000⟩]

private theorem corners_checked :
    corners.all (fun v => decide (price v.a v.b v.d < 3375740000000)) = true := by
  decide +kernel

def cornerRow (v : Quad) : Row := ⟨⟨1,1,0,1⟩,v,v.a+v.b+v.d⟩

def fourRows : List Row := corners.map cornerRow

theorem four_valid {x : Quad} (h : 3375740000000 ≤ price x.a x.b x.d) :
    ProductTree.Valid fourRows x := by
  intro r hr
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
  have hl : price v.a v.b v.d < 3375740000000 :=
    of_decide_eq_true (List.all_eq_true.mp corners_checked v hv)
  simp only [cornerRow, Row.holds, Row.value, one_mul, zero_mul, Nat.zero_min, Nat.add_zero]
  by_contra! h'
  have ha : v.a ≤ x.a := by omega
  have hb : v.b ≤ x.b := by omega
  have hd : v.d ≤ x.d := by omega
  exact (not_lt_of_ge (h.trans (price_anti ha hb hd))) hl

end Erdos699.Peaks.Eight.Six2061
