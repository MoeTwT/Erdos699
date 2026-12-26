module

public import Erdos699.EightAPRows9
public import Erdos699.EightAPRows49tight
public import Erdos699.EightRefined

/-!
# Progression constraints in the common coordinates for column eight

At a counterexample, passing from eight to nine consecutive integers
preserves the four prime powers. Thus the two kinds of estimates can
be used on the very same exponents.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Nine Slots Finset

set_option exponentiation.threshold 1000000000

theorem ninth_eq {n j p t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p ∈ indices 8) (ht : t < 8) (hd : top n 8 p ∣ n-t) :
    depth n 9 p = depth n 8 p := by
  have h9 := ninth_dvd hij hj hbad hp ht hd
  have hpr := (mem_filter.mp hp).2
  apply le_antisymm
  · exact ((hpr.pow_dvd_iff_le_factorization (by omega : n-t ≠ 0)).mp h9).trans
      (le_sup (f:=fun s => (n-s).factorization p) (mem_range.mpr ht))
  exact Finset.sup_le (fun s hs => le_sup
    (f:=fun u => (n-u).factorization p) (range_mono (by decide : 8 ≤ 9) hs))

theorem ap_limits {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    let v := levels n
    (pos 5 + pos 2 = 2*pos 3 → pos 5 ≠ pos 2 →
      min v.b 659028 + min v.c 661339 + min v.a 569646 < 1887469) ∧
    (pos 5 + pos 2 = 2*pos 7 → pos 5 ≠ pos 2 →
      min v.d 626604 + min v.c 627363 + min v.a 405286 < 1658849) := by
  have he (p : ℕ) (hp : p ∈ indices 8) : low 9 1000000 n p = low 8 1000000 n p := by
    unfold low levelAt top
    rw [ninth_eq hij hj hbad hp (ht p) (hd p)]
  simp only [levels, Quad.pack, he 2 (by decide), he 3 (by decide),
    he 5 (by decide), he 7 (by decide)]
  exact ⟨AP.row9_0_bound (large hij hj hbad) (ht 3) (ht 5) (ht 2) (hd 3) (hd 5) (hd 2),
    AP.row49tight_0_bound (large hij hj hbad) (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2)⟩

end Erdos699.Peaks.Eight
