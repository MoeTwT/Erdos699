module

public import Erdos699.NineCase0231

/-!
# The remaining locations in column nine

The reduction works for every choice of maximizing positions. Their
fixed sum then forces a unique position for each small prime.
-/

@[expose] public section
namespace Erdos699
open Peaks Peaks.Nine Peaks.Slots

def NineLocations (n : ℕ) : Prop :=
  ∀ pos : ℕ → ℕ, (∀ p, pos p < 9) → (∀ p, top n 9 p ∣ n-pos p) →
    Quad.pack pos ∈ Portfolio.remaining2

theorem nine_locations {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j)) :
    NineLocations n := by
  intro pos ht hd
  exact Portfolio.mem_remaining2 hij hj ht hd hbad (nine_restrictions hij hj hbad)

private theorem remaining2_perm {q : Quad} (hq : q ∈ Portfolio.remaining2) :
    q.a < 4 ∧ q.b < 4 ∧ q.c < 4 ∧ q.d < 4 ∧ [q.a,q.b,q.c,q.d].Nodup ∧
      (∀ k ∈ [0,1,2,3], k ∈ [q.a,q.b,q.c,q.d]) :=
  Portfolio.remaining15_perm
    ((show ∀ p ∈ Portfolio.remaining2, p ∈ Portfolio.remaining15 from by decide +kernel) _ hq)

/-- Every peak occurs in the first four slots, with no two in the same slot. -/
theorem nine_location_bounds {n : ℕ} (h : NineLocations n) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p) :
    pos 2 < 4 ∧ pos 3 < 4 ∧ pos 5 < 4 ∧ pos 7 < 4 ∧
      [pos 2, pos 3, pos 5, pos 7].Nodup := by
  obtain ⟨ha,hb,hc,hd',hnd,_⟩ := remaining2_perm (h pos ht hd)
  exact ⟨ha,hb,hc,hd',hnd⟩

/-- In particular the slot at n−3 is forced, in addition to the first three. -/
theorem nine_location_cover {n : ℕ} (h : NineLocations n) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p) :
    ∀ k ∈ [0,1,2,3], k ∈ [pos 2, pos 3, pos 5, pos 7] :=
  (remaining2_perm (h pos ht hd)).2.2.2.2.2

theorem nine_location_sum {n : ℕ} (h : NineLocations n) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p) :
    pos 2 + pos 3 + pos 5 + pos 7 = 6 := by
  have hu : ∀ q ∈ Portfolio.remaining2, q.sum = 6 := by decide +kernel
  exact hu _ (h pos ht hd)

/-- Changing just one maximizing slot preserves the sum, so the slot cannot change. -/
theorem nine_location_unique {n : ℕ} (h : NineLocations n) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    {p s : ℕ} (hp : p ∈ [2,3,5,7]) (hs : s < 9) (hd' : top n 9 p ∣ n-s) :
    s = pos p := by
  let alt := fun q : ℕ => if q = p then s else pos q
  have ha : ∀ q, alt q < 9 := by
    intro q
    unfold alt
    split
    · exact hs
    · exact ht q
  have hb : ∀ q, top n 9 q ∣ n - alt q := by
    intro q
    by_cases hq : q = p
    · subst q
      simpa [alt] using hd'
    · simpa only [alt, ite_eq_right hq] using hd q
  have hsum := nine_location_sum h ht hd
  have hsum' := nine_location_sum h ha hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp [alt] at hsum' <;> omega

set_option exponentiation.threshold 1000000000 in
/-- The same permutation controls all four divisibilities. -/
theorem nine_large_divisors {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j)) :
    ∃ q ∈ Portfolio.remaining2, 2^300000000 ∣ n ∧ 3^180000000 ∣ n-q.b ∧
      5^100000000 ∣ n-q.c ∧ 7^100000000 ∣ n-q.d := by
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 9) n p
  exact ⟨Quad.pack pos, nine_locations hij hj hbad pos ht hd,
    nine_large_divisors_at hij hj hbad ht hd⟩

set_option exponentiation.threshold 1000000000 in
theorem nine_two_seven {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j)) :
    2^300000000 ∣ n ∧ 7^100000000 ∣ n - 2 := by
  obtain ⟨q,hq,h2,_,_,h7⟩ := nine_large_divisors hij hj hbad
  have hs : q.d = 2 :=
    (show ∀ p ∈ Portfolio.remaining2, p.d = 2 from by decide +kernel) _ hq
  rw [hs] at h7
  exact ⟨h2,h7⟩

end Erdos699
