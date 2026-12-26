module

public import Erdos699.EightLateBound
public import Erdos699.EightPoly76
public import Erdos699.EightPrefix

/-!
# A necessary order for a peak at 6 or 7 when position 2 is missing
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Late
open Slots Finset Nine

set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1000000000

private def weights : List Quad := [
  ⟨53,53,33,22⟩, ⟨53,53,22,33⟩,
  ⟨53,33,53,22⟩, ⟨53,22,53,33⟩,
  ⟨53,33,22,53⟩, ⟨53,22,33,53⟩,
  ⟨33,53,53,22⟩, ⟨22,53,53,33⟩,
  ⟨33,22,53,53⟩, ⟨22,33,53,53⟩]

private theorem cost {w : Quad} (hw : w ∈ weights) (x : Quad) :
    w.dot x ≤ charge x ∧ w.sum ≤ 161 := by
  have h1 : x.a+x.b ≤ pair x := by unfold pair; omega
  have h2 : x.a+x.c ≤ pair x := by unfold pair; omega
  have h3 : x.a+x.d ≤ pair x := by unfold pair; omega
  have h4 : x.b+x.c ≤ pair x := by unfold pair; omega
  have h5 : x.c+x.d ≤ pair x := by unfold pair; omega
  have t1 : x.a+x.b+x.c ≤ triple x := by unfold triple; omega
  have t2 : x.a+x.b+x.d ≤ triple x := by unfold triple; omega
  have t3 : x.a+x.c+x.d ≤ triple x := by unfold triple; omega
  have t4 : x.b+x.c+x.d ≤ triple x := by unfold triple; omega
  simp only [weights, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [charge, Quad.sum, Quad.dot] <;> omega

set_option synthInstance.maxSize 8192 in
private theorem orders : ∀ a b c d : Fin 8,
    0 ∈ [a.val,b.val,c.val,d.val] → 1 ∈ [a.val,b.val,c.val,d.val] →
    3 ∈ [a.val,b.val,c.val,d.val] →
    (6 ≤ a.val ∨ 6 ≤ b.val ∨ 6 ≤ c.val ∨ 6 ≤ d.val) →
    (((b.val = 0 ∧ d.val = 1) ∨ (b.val = 1 ∧ d.val = 0)) ∧
      ((a.val = 3 ∧ 6 ≤ c.val) ∨ (c.val = 3 ∧ 6 ≤ a.val))) ∨
      (Quad.mk a b c d).map P76.m ∈ weights := by decide +kernel

theorem arranged {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (h2 : ∀ p ∈ indices 8, pos p ≠ 2) (hl : ∃ p ∈ indices 8, 6 ≤ pos p) :
    ((pos 3 = 0 ∧ pos 7 = 1) ∨ (pos 3 = 1 ∧ pos 7 = 0)) ∧
      ((pos 2 = 3 ∧ 6 ≤ pos 5) ∨ (pos 5 = 3 ∧ 6 ≤ pos 2)) := by
  have mem {p : ℕ} (hp : p ∈ indices 8) : pos p ∈ [pos 2,pos 3,pos 5,pos 7] := by
    rcases four_cases hp with rfl|rfl|rfl|rfl <;> simp
  obtain ⟨p,hp,h0⟩ := zero_occupied hij hj hbad ht hd
  obtain ⟨q,hq,h1⟩ := one_occupied hij hj hbad ht hd
  obtain ⟨r,hr,he⟩ := two_or_three hij hj hbad ht hd
  have h3 := he.resolve_left (h2 r hr)
  have h6 : 6 ≤ pos 2 ∨ 6 ≤ pos 3 ∨ 6 ≤ pos 5 ∨ 6 ≤ pos 7 := by
    obtain ⟨s,hs,h⟩ := hl
    rcases four_cases hs with rfl|rfl|rfl|rfl <;> tauto
  rcases orders ⟨pos 2,ht 2⟩ ⟨pos 3,ht 3⟩ ⟨pos 5,ht 5⟩ ⟨pos 7,ht 7⟩
      (h0 ▸ mem hp) (h1 ▸ mem hq) (h3 ▸ mem hr) h6 with h|hw
  · exact h
  exfalso
  have hu := upper (large hij hj hbad) (by omega)
  obtain ⟨h₁,h₂⟩ := cost (w:=(Quad.pack pos).map P76.m) hw (levels n)
  obtain ⟨F,hF,hb,hv⟩ := P76.witness hij hj
  have hn := numerical (M:=314) (E:=122) (C:=3648) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  omega

end Erdos699.Peaks.Eight.Late
