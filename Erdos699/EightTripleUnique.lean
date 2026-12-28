module

public import Erdos699.EightTripleProfile
public import Erdos699.EightTripleEval
public import Erdos699.EightTripleWindows2015
public import Erdos699.EightTripleWindows5102
public import Erdos699.EightTripleWindows1025
public import Erdos699.EightThreeSpan

/-!
# Joint uniqueness for 2015, 5102 and 1025

The two column indices witnessing failure may be chosen independently.
The nine ordered pairs exhaust the equal and unequal placement cases.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine Slots

set_option Elab.async false
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 1000000000


private theorem windows {x y : Quad} {t : ℕ} (hx : placement x) (hy : placement y)
    (hl : 1900 ≤ t) (hs : x = y → 2719 ≤ t) (hr : t ≤ 10000) :
    Blocked x y (table x) (table y) t := by
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
  · exact cover2015_2015 (hs rfl) hr
  · exact cover2015_5102 hl hr
  · exact cover2015_1025 hl hr
  · exact cover5102_2015 hl hr
  · exact cover5102_5102 (hs rfl) hr
  · exact cover5102_1025 hl hr
  · exact cover1025_2015 hl hr
  · exact cover1025_5102 hl hr
  · exact cover1025_1025 (hs rfl) hr

theorem no_increasing_pair {n m j k : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hr : placement (residues n 3)) (hs : placement (residues m 3))
    (hlt : n < m) : False := by
  obtain ⟨hx,px⟩ := profile_of_failure hij hj hbad hr
  obtain ⟨hy,py⟩ := profile_of_failure hik hk hbad' hs
  have hn : 1 < n := by omega
  refine exclude_block hij hj hbad hik hk hbad' px py (windows hr hs ?_ ?_ ?_)
  · exact Nat.le_log_of_pow_le hn (growth hij hj hbad hik hk hbad' hr hs hx hy hlt)
  · intro he
    have dense {x : Quad} (hw : ThreeBounds x) : Dense x := by
      unfold ThreeBounds at hw
      unfold Dense
      omega
    have ha := separation hij hj hbad hik hk hbad' hlt he (dense hx) (dense hy)
    exact Nat.le_log_of_pow_le hn (ha.trans (Nat.pow_le_pow_left (Nat.sub_le m n) _))
  · have hm := span_lt_of_envelope hij hj hbad hik hk hbad' hx hy
    have hup : m^1000 < n^10000 := by
      rw [show 10000 = 10 * 1000 by decide, pow_mul]
      exact Nat.pow_lt_pow_left hm (by decide)
    exact (Nat.log_lt_of_lt_pow (pow_ne_zero _ (by omega : m ≠ 0)) hup).le

theorem unique {n m j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hr : placement (residues n 3)) (hs : placement (residues m 3)) : n = m :=
  le_antisymm
    (le_of_not_gt (no_increasing_pair hik hk hbad' hij hj hbad hs hr))
    (le_of_not_gt (no_increasing_pair hij hj hbad hik hk hbad' hr hs))

end Erdos699.Peaks.Eight.ShortSpan.Three
