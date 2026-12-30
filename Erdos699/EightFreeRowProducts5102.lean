module

public import Erdos699.EightExactRowProduct

/-! # Exact free-row products in placement 5102

All four free rows have fixed small-prime parts. The only common
correction to the four products depends on j modulo three.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.RowProduct
open Finset

set_option Elab.async false
set_option maxHeartbeats 3200000

def adjust (j : ℕ) : ℕ := if j % 3 < 2 then 3 else 1

private theorem small_prime {p : ℕ} (hp : p.Prime) (hl : p < 8) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  have h : ∀ k ∈ range 8, k.Prime → k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 7 := by decide +kernel
  exact h p (mem_range.mpr hl) hp

private theorem small_mass (j : ℕ) (hij : 8 < j) :
    mass 2 j 3 = 4 ∧ mass 3 j 4 = 3 * adjust j ∧ mass 1 j 6 = 1 ∧
    mass 6 j 7 = 144 * adjust j := by
  have h : ∀ r ∈ range 6, mass 2 (r+12) 3 = 4 ∧ mass 3 (r+12) 4 = 3 * adjust r ∧
      mass 1 (r+12) 6 = 1 ∧ mass 6 (r+12) 7 = 144 * adjust r := by decide +kernel
  have tr (d t : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6) (ht : t < 8) :
      mass d j t = mass d (j%6+12) t := by
    apply prod_congr rfl
    intro s hs
    have := mem_range.mp hs
    rw [Nat.gcd_rec d (j-s), Nat.gcd_rec d (j%6+12-s)]
    congr 1
    rcases hd with rfl|rfl|rfl|rfl <;> omega
  have ha : adjust j = adjust (j%6) := by
    unfold adjust
    rw [show j%6%3 = j%3 by omega]
  rw [tr 2 3 (by decide) (by decide), tr 3 4 (by decide) (by decide),
    tr 1 6 (by decide) (by decide), tr 6 7 (by decide) (by decide), ha]
  exact h _ (mem_range.mpr (Nat.mod_lt _ (by decide)))

private theorem remove {n j t a d : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hd : 0 < d ∧ d < 8) (ha : n-t = a*d)
    (hu : ¬2 ∣ a ∧ ¬3 ∣ a ∧ ¬5 ∣ a ∧ ¬7 ∣ a) :
    full n j t = a * mass d j t := by
  have hs : ∀ p : ℕ, p.Prime → p ∣ a → 8 ≤ p := by
    intro p hp hpa
    by_contra! h
    rcases small_prime hp h with rfl|rfl|rfl|rfl <;> omega
  apply exact_row hij hj hbad ht ha hs
  apply Nat.coprime_of_dvd
  intro p hp hpa hpd
  exact (Nat.le_of_dvd hd.1 hpd).not_gt (hd.2.trans_le (hs p hp hpa))

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)

include hij hj hbad hr

theorem free_products :
    full n j 3 = 2*(n-3) ∧ full n j 4 = adjust j * (n-4) ∧
    full n j 6 = n-6 ∧ full n j 7 = 24 * adjust j * (n-7) := by
  have h2 : n%8 = 5 := congrArg (fun q => q.a) hr
  have h3 : n%27 = 1 := congrArg (fun q => q.b) hr
  have h5 : n%125 = 0 := congrArg (fun q => q.c) hr
  have h7 : n%343 = 2 := congrArg (fun q => q.d) hr
  have hn : n ≡ 1045 [MOD 1260] := by
    change n ≡ 1045 [MOD (4*9)*(5*7)]
    rw [← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (4*9) (5*7)),
      ← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 4 9),
      ← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 5 7)]
    exact ⟨⟨by unfold Nat.ModEq; clear * - h2; omega,
      by unfold Nat.ModEq; clear * - h3; omega⟩,
      by unfold Nat.ModEq; clear * - h5; omega,
      by unfold Nat.ModEq; clear * - h7; omega⟩
  let m := n / 1260
  have he : n = 1045 + 1260*m := by
    have hh : n%1260 = 1045 := hn
    exact (Nat.mod_add_div n 1260).symm.trans (by rw [hh])
  clear hn h2 h3 h5 h7
  have ha : n-3 = (521+630*m)*2 := by omega
  have hb : n-4 = (347+420*m)*3 := by omega
  have hu : n-6 = (1039+1260*m)*1 := by omega
  have hc : n-7 = (173+210*m)*6 := by omega
  obtain ⟨p,q,r,s⟩ := small_mass j hij
  rw [remove hij hj hbad (by decide : 3 < 8) (by decide) ha (by clear * - m; omega),
    remove hij hj hbad (by decide : 4 < 8) (by decide) hb (by clear * - m; omega),
    remove hij hj hbad (by decide : 6 < 8) (by decide) hu (by clear * - m; omega),
    remove hij hj hbad (by decide : 7 < 8) (by decide) hc (by clear * - m; omega),
    p,q,r,s,ha,hb,hu,hc]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem cross_row :
    full n j 7 * (n-4) = 24 * full n j 4 * (n-7) := by
  obtain ⟨_,h4,_,h7⟩ := free_products hij hj hbad hr
  rw [h4,h7]
  ring

end Erdos699.Peaks.Eight.RowProduct
