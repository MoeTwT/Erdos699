module

public import Erdos699.SevenConsecutive
public import Erdos699.SevenFourSharpRows
public import Erdos699.SevenJet210

/-!
# Excluding the reversed consecutive offsets in column seven

The degree-260 product first restricts the levels for the order (2,1,0).
The four-point estimate and pair bounds then give a weighted sum of at
most 160730. The degree-108 product forces it to be at least 160776.
-/

@[expose] public section
namespace Erdos699.Seven
open Peaks Peaks.Slots

set_option exponentiation.threshold 1000000

theorem exclude210 {n j : ℕ} (hn : 2^524288 ≤ n) (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 7) (hd : ∀ p, top n 7 p ∣ n-pos p)
    (e2 : n % 8 = pos 2) (e3 : n % 9 = pos 3) (e5 : n % 25 = pos 5) :
    (pos 2,pos 3,pos 5) ≠ (2,1,0) := by
  simp only [Ne, Prod.mk.injEq]
  rintro ⟨h2,h3,h5⟩
  have hjoint := joint hn hij hj hbad (by rw [e2,e3,e5,h2,h3,h5]; decide)
    (by rw [e2]; exact hd 2) (by rw [e3]; exact hd 3) (by rw [e5]; exact hd 5)
  have hw : 405568 ≤ 59 * Ten.level n 7 2 + 78 * Ten.level n 7 3 + 95 * Ten.level n 7 5 := by
    obtain ⟨F,hF,hb,hv⟩ := poly012 hij hj hbad
    have hl := weight_bound_budget (m := m012) (M := 429) (C := 6800) (T := 32)
      hn (by decide +kernel) (by decide) hF hb (by decide) (by decide) hv ht hd
    rw [three_terms, h2, h3, h5, show m012 2 = 59 by rfl, show m012 1 = 78 by rfl,
      show m012 0 = 95 by rfl] at hl
    omega
  have hu := Four.sharp210 hn (by simpa only [h2] using hd 2)
    (by simpa only [h3] using hd 3) (by simpa only [h5, Nat.sub_zero] using hd 5)
    hjoint (e3.trans h3) hw
  obtain ⟨G,hG,hb,hv⟩ := poly210 hij hj hbad
  have hl := weight_bound_wide (m := m210) (M := 175) hn (by decide +kernel)
    (by decide) hG hb (by decide) hv ht hd
  rw [three_terms, h2, h3, h5, show m210 2 = 28 by rfl, show m210 1 = 34 by rfl,
    show m210 0 = 32 by rfl] at hl
  omega

end Erdos699.Seven
