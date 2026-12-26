module

public import Erdos699.EightPrefix

/-!
# A list covering every possible assignment of the four positions

The coordinates refer to the primes 2, 3, 5 and 7 in this order.
Membership is necessary. No assertion of existence is made for
individual entries.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def orders : List Quad :=
  (List.range 8).flatMap fun a =>
  (List.range 8).flatMap fun b =>
  (List.range 8).flatMap fun c =>
  ((List.range 7).filter fun d =>
    let l := [a,b,c,d]
    decide (0 ∈ l ∧ 1 ∈ l ∧ (2 ∈ l ∨ 3 ∈ l))).map fun d => ⟨a,b,c,d⟩

theorem orders_length : orders.length = 276 := by decide +kernel

theorem orders_cover {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    Quad.pack pos ∈ orders := by
  have mem {p : ℕ} (hp : p ∈ indices 8) : pos p ∈ [pos 2,pos 3,pos 5,pos 7] := by
    rcases four_cases hp with rfl|rfl|rfl|rfl <;> simp
  obtain ⟨p,hp,h0⟩ := zero_occupied hij hj hbad ht hd
  obtain ⟨q,hq,h1⟩ := one_occupied hij hj hbad ht hd
  obtain ⟨r,hr,he⟩ := two_or_three hij hj hbad ht hd
  have h23 : 2 ∈ [pos 2,pos 3,pos 5,pos 7] ∨ 3 ∈ [pos 2,pos 3,pos 5,pos 7] :=
    by
      rcases he with h|h
      · exact Or.inl (h ▸ mem hr)
      · exact Or.inr (h ▸ mem hr)
  simp only [orders, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  exact ⟨pos 2,ht 2,pos 3,ht 3,pos 5,ht 5,pos 7,
    ⟨seven_position hij hj hbad ht hd,h0 ▸ mem hp,h1 ▸ mem hq,h23⟩,rfl⟩

end Erdos699.Peaks.Eight
