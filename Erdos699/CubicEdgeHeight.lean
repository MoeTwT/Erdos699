module

public import Erdos699.CubicEdge

/-!
# A weighted height estimate for a polynomial at a single column

If 2^1600 j^17 ≤ n^14, every allowed monomial is at most
n^(s+t) / 2^91. Even after summing absolute coefficients the value
is too small to be a nonzero multiple of the prescribed divisor.
-/

@[expose] public section
namespace Erdos699I3.EdgePower

abbrev Term := ℤ × ℕ × ℕ

def eval (L : List Term) (n j : ℤ) : ℤ :=
  (L.map fun t => t.1 * n^t.2.1 * j^t.2.2).sum

def valid (L : List Term) (s t : ℕ) : Bool :=
  decide (s ≤ 12 ∧ t ≤ 8 ∧ (L.map fun u => u.1.natAbs).sum ≤ 2^50) &&
  L.all fun u => decide (17*u.2.1 + 14*u.2.2 ≤ 17*(s+t) ∧ 1 ≤ u.2.2)

set_option exponentiation.threshold 2000

private lemma mono {n j i k d : ℕ} (hn : 0 < n) (h : 2^(91*17) * j^17 ≤ n^14)
    (hw : 17*i + 14*k ≤ 17*d) (hk : 1 ≤ k) :
    2^91 * (n^i * j^k) ≤ n^d := by
  apply (Nat.pow_le_pow_iff_left (by decide : (17 : ℕ) ≠ 0)).mp
  calc
    _ = n^(17*i) * (2^(91*17) * (j^17)^k) := by ring
    _ ≤ n^(17*i) * ((2^(91*17))^k * (j^17)^k) := by
      rw [← pow_mul (2:ℕ)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
    _ = n^(17*i) * (2^(91*17) * j^17)^k := by rw [mul_pow (2^(91*17))]
    _ ≤ n^(17*i) * (n^14)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = n^(17*i+14*k) := by rw [pow_add, pow_mul n 14]
    _ ≤ n^(17*d) := Nat.pow_le_pow_right hn hw
    _ = _ := by rw [Nat.mul_comm 17, pow_mul]

private lemma weighted {n j d : ℕ} (hn : 0 < n) (h : 2^(91*17) * j^17 ≤ n^14)
    (L : List Term) (hv : ∀ u ∈ L, 17*u.2.1 + 14*u.2.2 ≤ 17*d ∧ 1 ≤ u.2.2) :
    2^91 * (eval L n j).natAbs ≤ (L.map fun u => u.1.natAbs).sum * n^d := by
  induction L with
  | nil => simp [eval]
  | cons u L ih =>
    have hu := hv u (List.mem_cons_self ..)
    have ht := ih (fun v hv' => hv v (List.mem_cons_of_mem _ hv'))
    have he : 2^91 * (u.1 * (n:ℤ)^u.2.1 * (j:ℤ)^u.2.2).natAbs ≤ u.1.natAbs * n^d := by
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      rw [Nat.mul_assoc u.1.natAbs, Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (mono hn h hu.1 hu.2)
    rw [show eval (u::L) n j = u.1 * (n:ℤ)^u.2.1 * (j:ℤ)^u.2.2 + eval L n j by
          simp only [eval, List.map_cons, List.sum_cons],
        List.map_cons, List.sum_cons, Nat.add_mul]
    exact (Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _)).trans
      ((Nat.mul_add _ _ _).trans_le (Nat.add_le_add he ht))

private lemma lower {n s t : ℕ} {v : ℤ} (hn : 4 ≤ n) (hs : s ≤ 12) (ht : t ≤ 8)
    (hd : ((n:ℤ)-1)^s * ((n:ℤ)-2)^t ∣ 3^s * v) (hne : v ≠ 0) :
    n^(s+t) ≤ 2^40 * v.natAbs := by
  have hd' : (n-1)^s * (n-2)^t ∣ 3^s * v.natAbs := by
    have ha : ((n:ℤ)-1).natAbs = n-1 := by omega
    have hb : ((n:ℤ)-2).natAbs = n-2 := by omega
    simpa only [Int.natAbs_mul, Int.natAbs_pow, ha, hb, show (3:ℤ).natAbs = 3 by rfl] using
      Int.natAbs_dvd_natAbs.mpr hd
  have hl := Nat.le_of_dvd (Nat.mul_pos (by positivity) (Int.natAbs_pos.mpr hne)) hd'
  calc
    _ = n^s * n^t := pow_add _ _ _
    _ ≤ (2*(n-1))^s * (2*(n-2))^t :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
    _ = 2^(s+t) * ((n-1)^s * (n-2)^t) := by rw [pow_add, mul_pow, mul_pow]; ac_rfl
    _ ≤ 2^(s+t) * (3^s * v.natAbs) := Nat.mul_le_mul_left _ hl
    _ = 2^(s+t) * 3^s * v.natAbs := (Nat.mul_assoc _ _ _).symm
    _ ≤ 2^20 * 3^12 * v.natAbs := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_right (by decide) hs))
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem height {n j s t : ℕ} {L : List Term}
    (hn : 10^20 < n) (hj : 3 < j) (hv : valid L s t = true)
    (hd : ((n:ℤ)-1)^s * ((n:ℤ)-2)^t ∣ 3^s * eval L n j)
    (hne : eval L n j ≠ 0) :
    n^14 < 2^1600 * j^17 := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
  obtain ⟨⟨hs,ht,hc⟩,hdeg⟩ := hv
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right
    (by decide : (2:ℕ)^(91*17) < 2^1600) (pow_pos (lt_trans (by decide) hj) 17))
  by_contra! h
  have hl := lower (by omega : 4 ≤ n) hs ht hd hne
  have hu := (weighted (by omega : 0 < n) h.le L hdeg).trans (Nat.mul_le_mul_right _ hc)
  have hp := Int.natAbs_pos.mpr hne
  omega

end Erdos699I3.EdgePower
