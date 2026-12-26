module

public import Erdos699.CubicEdgeHeight
import all Erdos699.CubicEdgeHeight

/-!
# A sharper estimate at large rows

A monomial below the maximum weight saves at least one factor of n
after taking seventeenth powers. The terms at equality are multiples
of j^17 and use their own, smaller coefficient sum.
-/

@[expose] public section
namespace Erdos699I3.EdgePower

set_option exponentiation.threshold 3000

def boundary (d : ℕ) (u : Term) : ℕ :=
  if 17*u.2.1 + 14*u.2.2 = 17*d then u.1.natAbs else 0

def validSharp (L : List Term) (s t : ℕ) : Bool :=
  valid L s t &&
  (L.all fun u => decide (17*u.2.1 + 14*u.2.2 = 17*(s+t) → u.2.2 = 17)) &&
  decide ((L.map (boundary (s+t))).sum ≤ 2^23)

private lemma interior {n j i k d : ℕ} (hn : 2^2048 ≤ n) (hj : j^17 ≤ n^14)
    (hw : 17*i + 14*k < 17*d) :
    2^120 * (n^i * j^k) ≤ n^d := by
  apply (Nat.pow_le_pow_iff_left (by decide : (17 : ℕ) ≠ 0)).mp
  have hc : (2:ℕ)^(120*17) ≤ n := (by decide : (2:ℕ)^(120*17) ≤ 2^2048).trans hn
  calc
    _ = n^(17*i) * (j^17)^k * 2^(120*17) := by ring
    _ ≤ n^(17*i) * (n^14)^k * n :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj k)) hc
    _ = n^(17*i+14*k+1) := by rw [← pow_mul n 14 k, ← pow_add, ← pow_succ]
    _ ≤ n^(17*d) := Nat.pow_le_pow_right (by omega) hw
    _ = _ := by rw [Nat.mul_comm 17, pow_mul]

private lemma rated {n j d : ℕ} (hn : 2^2048 ≤ n) (h : 2^65 * j^17 ≤ n^14)
    {u : Term} (hw : 17*u.2.1 + 14*u.2.2 ≤ 17*d)
    (he : 17*u.2.1 + 14*u.2.2 = 17*d → u.2.2 = 17) :
    2^120 * (u.1 * (n:ℤ)^u.2.1 * (j:ℤ)^u.2.2).natAbs ≤
      (u.1.natAbs + 2^55 * boundary d u) * n^d := by
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  rw [Nat.mul_assoc u.1.natAbs, Nat.mul_left_comm]
  rcases hw.eq_or_lt with hw | hw
  · have hk := he hw
    have hd : u.2.1 + 14 = d := by omega
    have hb : boundary d u = u.1.natAbs := by simp only [boundary, hw, ↓reduceIte]
    have hm : 2^120 * (n^u.2.1 * j^u.2.2) ≤ 2^55 * n^d := by
      calc
        _ = 2^55 * (n^u.2.1 * (2^65 * j^17)) := by rw [hk]; ring
        _ ≤ 2^55 * (n^u.2.1 * n^14) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
        _ = _ := by rw [← pow_add, hd]
    apply (Nat.mul_le_mul_left u.1.natAbs hm).trans
    rw [hb, ← Nat.mul_assoc, Nat.mul_comm u.1.natAbs]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  · have hj : j^17 ≤ n^14 := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^65)).trans h
    exact (Nat.mul_le_mul_left _ (interior hn hj hw)).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

private lemma weightedSharp {n j d : ℕ} (hn : 2^2048 ≤ n) (h : 2^65 * j^17 ≤ n^14)
    (L : List Term) (hv : ∀ u ∈ L, 17*u.2.1 + 14*u.2.2 ≤ 17*d ∧ 1 ≤ u.2.2)
    (he : ∀ u ∈ L, 17*u.2.1 + 14*u.2.2 = 17*d → u.2.2 = 17) :
    2^120 * (eval L n j).natAbs ≤
      ((L.map fun u => u.1.natAbs).sum + 2^55 * (L.map (boundary d)).sum) * n^d := by
  induction L with
  | nil => simp [eval]
  | cons u L ih =>
    have hu := rated hn h (u := u) (hv u (List.mem_cons_self ..)).1 (he u (List.mem_cons_self ..))
    have ht := ih (fun v hv' => hv v (List.mem_cons_of_mem _ hv'))
      (fun v hv' => he v (List.mem_cons_of_mem _ hv'))
    rw [show eval (u::L) n j = u.1 * (n:ℤ)^u.2.1 * (j:ℤ)^u.2.2 + eval L n j by
          simp only [eval, List.map_cons, List.sum_cons]]
    apply (Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _)).trans
    rw [Nat.mul_add]
    apply (Nat.add_le_add hu ht).trans
    simp only [List.map_cons, List.sum_cons]
    exact le_of_eq (by ring)

theorem heightSharp {n j s t : ℕ} {L : List Term}
    (hn : 2^2048 ≤ n) (hj : 3 < j) (hv : validSharp L s t = true)
    (hd : ((n:ℤ)-1)^s * ((n:ℤ)-2)^t ∣ 3^s * eval L n j)
    (hne : eval L n j ≠ 0) :
    n^14 < 2^66 * j^17 := by
  simp only [validSharp, valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
  obtain ⟨⟨⟨⟨hs,ht,hc⟩,hdeg⟩,he⟩,hb⟩ := hv
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right
    (by decide : (2:ℕ)^65 < 2^66) (pow_pos (lt_trans (by decide) hj) 17))
  by_contra! h
  have hl := lower (by omega : 4 ≤ n) hs ht hd hne
  have hu := (weightedSharp hn h.le L hdeg he).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add hc (Nat.mul_le_mul_left _ hb)))
  have hp := Int.natAbs_pos.mpr hne
  omega

end Erdos699I3.EdgePower
