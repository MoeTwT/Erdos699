module

public import Erdos699.EightLate
public import Erdos699.EightPoly54

/-!
# The last position in the absence of position two
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Late
open Slots Finset Nine

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 2000000

theorem last_cost {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (h2 : ∀ p ∈ indices 8, pos p ≠ 2) (hl : ∃ p ∈ indices 8, pos p = 7) :
    25333291 ≤ (Quad.mk 9 10 5 10).dot (levels n) ∨
    25333291 ≤ (Quad.mk 5 10 9 10).dot (levels n) := by
  obtain ⟨r,hr,h7⟩ := hl
  obtain ⟨h37,h25⟩ := arranged hij hj hbad ht hd h2 ⟨r,hr,by omega⟩
  have he : pos 2 = 7 ∨ pos 5 = 7 := by
    rcases four_cases hr with rfl|rfl|rfl|rfl <;> omega
  obtain ⟨F,hF,hb,hv⟩ := P54.witness hij hj
  have hn := numerical (M:=212) (E:=76) (C:=2616) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have h3 : P54.m (pos 3) = 30 := by
    rcases h37 with ⟨a,b⟩|⟨a,b⟩ <;> rw [a] <;> decide
  have h7' : P54.m (pos 7) = 30 := by
    rcases h37 with ⟨a,b⟩|⟨a,b⟩ <;> rw [b] <;> decide
  simp only [Quad.pack, Quad.map, h3, h7', Quad.dot, Quad.sum] at hn
  simp only [Quad.dot, levels, Quad.pack]
  have h73 : P54.m 7 = 15 := by decide
  have h33 : P54.m 3 = 27 := by decide
  rcases h25 with ⟨a,b⟩|⟨a,b⟩
  · have h : pos 5 = 7 := by omega
    rw [a,h,h73,h33] at hn
    omega
  · have h : pos 2 = 7 := by omega
    rw [a,h,h73,h33] at hn
    omega

end Erdos699.Peaks.Eight.Late
