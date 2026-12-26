module

public import Erdos699.NineCase0132

/-!
# The only remaining placement in column nine

The reduction works for every choice of maximizing positions. The last
placement fixes all four positions, including the order of 3 and 5.
-/

@[expose] public section
namespace Erdos699
open Peaks Peaks.Nine Peaks.Slots

def NineLocations (n : ℕ) : Prop :=
  ∀ pos : ℕ → ℕ, (∀ p, pos p < 9) → (∀ p, top n 9 p ∣ n-pos p) →
    Quad.pack pos ∈ Portfolio.remaining1

theorem nine_locations {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j)) :
    NineLocations n := by
  intro pos ht hd
  exact Portfolio.mem_remaining1 hij hj ht hd hbad (nine_restrictions hij hj hbad)

theorem nine_location_exact {n : ℕ} (h : NineLocations n) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p) :
    Quad.pack pos = ⟨0,3,1,2⟩ :=
  List.mem_singleton.mp (h pos ht hd)

private theorem remaining1_perm {q : Quad} (hq : q ∈ Portfolio.remaining1) :
    q.a < 4 ∧ q.b < 4 ∧ q.c < 4 ∧ q.d < 4 ∧ [q.a,q.b,q.c,q.d].Nodup ∧
      (∀ k ∈ [0,1,2,3], k ∈ [q.a,q.b,q.c,q.d]) :=
  Portfolio.remaining15_perm
    ((show ∀ p ∈ Portfolio.remaining1, p ∈ Portfolio.remaining15 from by decide +kernel) _ hq)

/-- Every peak occurs in the first four slots, with no two in the same slot. -/
theorem nine_location_bounds {n : ℕ} (h : NineLocations n) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p) :
    pos 2 < 4 ∧ pos 3 < 4 ∧ pos 5 < 4 ∧ pos 7 < 4 ∧
      [pos 2, pos 3, pos 5, pos 7].Nodup := by
  obtain ⟨ha,hb,hc,hd',hnd,_⟩ := remaining1_perm (h pos ht hd)
  exact ⟨ha,hb,hc,hd',hnd⟩

/-- In particular the slot at n−3 is forced, in addition to the first three. -/
theorem nine_location_cover {n : ℕ} (h : NineLocations n) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p) :
    ∀ k ∈ [0,1,2,3], k ∈ [pos 2, pos 3, pos 5, pos 7] :=
  (remaining1_perm (h pos ht hd)).2.2.2.2.2

theorem nine_location_sum {n : ℕ} (h : NineLocations n) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p) :
    pos 2 + pos 3 + pos 5 + pos 7 = 6 := by
  have hu : ∀ q ∈ Portfolio.remaining1, q.sum = 6 := by decide +kernel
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
    ∃ q ∈ Portfolio.remaining1, 2^300000000 ∣ n ∧ 3^180000000 ∣ n-q.b ∧
      5^100000000 ∣ n-q.c ∧ 7^100000000 ∣ n-q.d := by
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 9) n p
  exact ⟨Quad.pack pos, nine_locations hij hj hbad pos ht hd,
    nine_large_divisors_at hij hj hbad ht hd⟩

set_option exponentiation.threshold 1000000000 in
/-- The powers of 2, 5, 7 and 3 occur in this order from n through n−3. -/
theorem nine_forced_divisors {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j)) :
    2^300000000 ∣ n ∧ 5^100000000 ∣ n-1 ∧ 7^100000000 ∣ n-2 ∧ 3^180000000 ∣ n-3 := by
  obtain ⟨q,hq,h2,h3,h5,h7⟩ := nine_large_divisors hij hj hbad
  have hq' : q = ⟨0,3,1,2⟩ := List.mem_singleton.mp hq
  subst q
  exact ⟨h2,h5,h7,h3⟩

set_option exponentiation.threshold 1000000000 in
theorem nine_two_seven {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j)) :
    2^300000000 ∣ n ∧ 7^100000000 ∣ n - 2 := by
  obtain ⟨h2,_,h7,_⟩ := nine_forced_divisors hij hj hbad
  exact ⟨h2,h7⟩

end Erdos699
