module

public import Erdos699.SevenFourBound
public import Erdos699.SevenLevels210
public import Erdos699.SevenRatio012
public import Erdos699.SevenCaps

/-!
# Weighted upper bound for the reversed consecutive offsets

One four-point comparison on the blocks (41,1,13,29) forces either
the level at 2 to be at most 1460 or the level at 3 to be at most 1323.
The existing pair bounds then put the weighted sum below 160776.
-/

@[expose] public section
namespace Erdos699.Seven.Four
open Peaks Peaks.Slots Peaks.CapTree

set_option exponentiation.threshold 7000000
set_option maxHeartbeats 3000000

private def row210 : Row :=
  ⟨41, 1, 13, 29, 401179444321453564290768572772627072094020,
   ⟨84, 1459, 1⟩, ⟨48, 1322, 1⟩, ⟨42, 1694, 1⟩⟩

private theorem row210_ok : row210.sharpOK := by decide +kernel

private theorem low_two {a b c : ℕ} (ha : a ≤ 1460) (hb : b ≤ 1761) (hc : c ≤ 2400)
    (h0 : c ≤ 1873 ∨ b ≤ 1678) (h1 : c ≤ 1946 ∨ b ≤ 1573)
    (h2 : c ≤ 2074 ∨ b ≤ 1508) (h3 : c ≤ 2143 ∨ b ≤ 1455)
    (h4 : c ≤ 2193 ∨ b ≤ 1408) (h5 : c ≤ 2241 ∨ b ≤ 1363)
    (h6 : c ≤ 2322 ∨ b ≤ 1286) (h7 : a ≤ 1427 ∨ c ≤ 2286) :
    28*a + 34*b + 32*c ≤ 160730 := by
  by_cases h : c ≤ 2074
  · omega
  by_cases h' : c ≤ 2241
  · omega
  omega

private theorem low_three {a b c : ℕ} (ha : a ≤ 1789) (hb : b ≤ 1323) (hl : 1460 < a)
    (h0 : a ≤ 1427 ∨ c ≤ 2286) (h1 : a ≤ 1513 ∨ c ≤ 2208)
    (h2 : a ≤ 1563 ∨ c ≤ 2165) (h3 : a ≤ 1648 ∨ c ≤ 2087)
    (h4 : a ≤ 1713 ∨ c ≤ 2026) :
    28*a + 34*b + 32*c ≤ 160730 := by omega

theorem sharp210 {n : ℕ} (hn : 2^524288 ≤ n)
    (h2 : top n 7 2 ∣ n-2) (h3 : top n 7 3 ∣ n-1) (h5 : top n 7 5 ∣ n)
    (hjoint : Joint n) (hmid : n % 9 = 1)
    (hw : 405568 ≤ 59 * Ten.level n 7 2 + 78 * Ten.level n 7 3 + 95 * Ten.level n 7 5) :
    28 * Ten.level n 7 2 + 34 * Ten.level n 7 3 + 32 * Ten.level n 7 5 ≤ 160730 := by
  obtain ⟨ha,hb,hc,_⟩ := levels210 hn h2 h3 h5 hjoint hmid hw
  have he (k : ℕ) (hk : k < jetRows58.length) :
      holds (Ten.level n 7) (Ten.edge jetRows58[k]) :=
    Ten.edge_sound (by decide) hn _ (List.all_eq_true.mp jet_rows58_ok _ (List.getElem_mem hk))
  by_cases h : Ten.level n 7 2 ≤ 1460
  · exact low_two h hb (Ten.level_max (by decide : 1 ≤ 7) (by omega) 5)
      (cap20 hn) (ratio012a hn) (he 32 (by decide)) (he 33 (by decide))
      (he 34 (by decide)) (he 35 (by decide)) (he 36 (by decide)) (he 1 (by decide))
  have hf : ∀ r : ℕ, 0 < r → SharpForms row210.a row210.b row210.x row210.y n r := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := row210_ok
    exact sharp_forms h₁ h₂ h₃ h₄ h₅ n
  have hs := row210.sharpbound hn h2 h3 h5 row210_ok hf
  change Ten.level n 7 2 ≤ 1460 ∨ Ten.level n 7 3 ≤ 1323 ∨ Ten.level n 7 5 ≤ 1695 at hs
  exact low_three ha ((hs.resolve_left h).resolve_right (by omega)) (by omega)
    (he 1 (by decide)) (he 3 (by decide)) (he 4 (by decide))
    (he 7 (by decide)) (he 9 (by decide))

end Erdos699.Seven.Four
